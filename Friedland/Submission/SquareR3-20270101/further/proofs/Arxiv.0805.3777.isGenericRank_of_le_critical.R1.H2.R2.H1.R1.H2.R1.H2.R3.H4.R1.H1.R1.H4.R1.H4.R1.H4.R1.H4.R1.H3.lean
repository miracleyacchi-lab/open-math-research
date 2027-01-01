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
namespace Friedland.Binary.Ex14872
def P : Array Point := #[(3541762,18189050,59315858),(1615836,7860750,2611219),(3179092,47334105,33190882),(3733954,14794857,21873726),(1764006,24968537,20941875),(169804,53323561,56219568),(1085976,11440839,31332608),(4049454,22316124,3345847),(2144442,28597177,54294149),(2038129,54755002,55211800),(1698417,4173666,58721352),(3851354,6751657,65375904),(3287490,52554194,54520244),(3480656,9821952,27859401),(1272186,57399730,12616554),(4059248,46819885,36813377),(1998993,14681646,67069965),(1501768,3035607,64628371),(2446882,54836016,42485868),(3739896,38511498,65670839),(3808902,42560872,5601379),(916216,61070141,56200211),(2116811,62848775,48691129),(584157,35849419,8759167),(1182114,40410978,66224469),(586137,45673564,988466),(3170073,4965848,26965471),(397750,1791592,63723057),(2593628,8351277,45534372),(3352938,42614123,28016950),(1050700,12651405,21218289),(4140866,40690683,227688),(3815753,55706138,14329398),(2233734,38651549,959074),(4122102,8032628,48138809),(2957707,26253620,50650672),(3398298,6142599,158214),(2524561,24839671,65783105),(3783959,55958353,55212571),(616401,65801359,45349614),(1300854,7787725,35456699),(414244,2442229,41074784),(3061137,40634698,6562197),(309299,1452002,12781550),(3770002,13058778,7979506),(3567146,64493718,40826325),(2868837,65142032,43571466),(1384948,12413257,13322209),(1980311,48191770,58629916),(2348029,8314464,20294798),(422372,32160827,18789324),(1483909,14131551,46207138),(1821049,48798562,65667043),(1326226,53737195,12228655),(2562246,4099338,6723013),(2686131,62878936,31917344),(3829446,45590219,57306817),(857642,1528913,61926029),(4054241,36523021,26621830),(2317453,28562797,42120148),(2000725,41647760,5458999),(1856791,6811565,1466027),(3629373,56096478,18435734),(2186716,17442929,61329524),(1092584,4697910,30398852),(261220,14819602,53675318),(3376532,4829939,53173141),(3852321,43414451,7769824),(2301412,20203898,57804885),(3841960,23507831,17212671),(58896,29264072,8953702),(391211,12100930,43860139),(3018661,4096489,34954694),(3523598,33798474,54846278),(1672788,31348647,43673324),(2979019,2642661,43281236),(3459651,40029426,23290334),(3292729,6772710,7724858),(2802438,46930781,58509792),(2622555,66319339,10364303),(4794,26258102,18683767),(2566483,13378541,57125733),(2070216,17457248,1246503),(3473150,24062239,2838545),(3638990,60693165,2728867),(1397271,49096732,13806692),(1023037,31555673,45700920),(3063011,56259144,17426118),(1364006,60552612,37470620),(2951291,61638288,21120048),(3651021,38236520,63518712),(264176,11369893,24621826),(801394,46821658,62977562),(3846257,45140145,38082119),(2380313,13650929,61059079),(929894,64863999,57004806),(1000828,51495876,2818877),(3369474,3895733,56798253),(4058158,52925291,50273587),(597665,45379134,64505236),(3368779,10617202,47065112),(2277465,56735485,40775111),(1878921,10868554,43980591),(382588,22972206,33184372),(337415,35532414,47805513),(4165874,16823343,43227736),(1342407,7866021,60579853),(3670383,40049993,30780445),(2130458,61835342,42959149),(4185797,29683193,29221926),(3912589,44668051,24994647),(2052218,11731938,58479385),(457422,886090,36099790),(1264360,31650246,11964727),(2312183,45719973,13948182),(1220923,27508286,25204675),(2963534,60404558,39401326),(523495,38192510,19531062),(2296134,58707150,597074),(1395657,34131577,9291689),(3416122,61573130,10134994),(3868196,20900788,18211563),(2266114,43549190,22374659),(852291,23968044,22649985),(4042632,26081340,52990714),(3353041,56214490,24642474),(2529944,44131877,48217681),(2295250,16839807,6288605),(2464645,10295357,22699974),(1206523,37621244,52305784),(1866420,46360331,41643608),(384333,834588,2393470),(2501009,30732787,2765084),(3346783,49766215,18094036),(1614393,5306553,10996496),(1329791,22542979,10027141),(2414456,49594533,65895138),(1015472,3066640,39154746),(1217731,36528664,19430087),(771202,18849751,24220033),(794365,9048799,26494042),(3445484,16114879,66391003),(783201,51148139,36808159),(138297,63963428,8700057),(2570157,32334869,19690211),(4115870,23637458,7710568),(2754230,40945511,32082377),(1090755,19319160,49024484),(1998716,45191342,16086403),(289765,24105585,62663176),(376751,39612865,3238430),(2846775,63545775,20661462),(3177622,59857318,12051870),(546201,42530099,57514752),(3677442,57295829,35101307),(627260,41679762,48899596),(3872941,8881475,4755528),(162075,48024402,20311885),(3533535,20823719,27056224),(336586,26039396,56073465),(3767212,50230038,22046652),(2933173,27811121,20080684),(3871689,55626724,27831497),(3478592,43676655,7291474),(2267441,5417237,6670644),(2866801,102289,37636664),(1641215,39901383,60978977),(3514262,12905675,32290927),(2958173,46881091,31809914),(2200223,22441318,22621093),(1156094,10742773,56428377),(2188547,16066934,53544442),(3404218,14971842,65513650),(987766,42775150,54514454),(3563003,30073853,23062069),(902620,25410642,8343297),(3754066,47670780,32150953),(2849923,58748670,7785170),(2473806,45216289,46949046),(3461406,38127997,33402399),(3983603,58689229,28624302),(1759189,27810343,2538352),(2431418,2116982,20260376),(1154318,26995687,22486967),(1889799,58498005,49308305),(2066347,47098989,46111205),(2769270,38082425,60022154),(2689375,28066709,10446441),(4178609,51820507,61719274),(2936959,44439214,11177396),(3845931,47580590,42059947),(4120738,3139332,37882108),(3327447,11118260,25204167),(1498909,29887080,54097697),(345498,4287338,65401650),(1360317,17396425,66538422),(2570199,47077954,42874412),(483812,10582167,5833222),(2040295,29955029,4418091),(2462370,35404834,54208700),(2643030,59387688,5682079),(1406227,32699841,13290259),(3544513,60937524,50322896),(798507,37675247,14835000),(1019366,40532237,4104121),(67986,50699725,25824290),(3068089,4642,526873)]
def ops : ℕ := 0x1000000200100080027fff000c0060014007002c00a003000d0038010003c011004c014004801500580170064018006801f007801b008401c00900220074020009802900a0025008ffff00a802d009c02f00ac02e00c002c00c803100cc03400d403e00dc03800e803900f403b00d803f00f0042fffc0430114040012c0460104048011c044012404e013c04d014004c0144057012805401540520158053016c058016805d016405c017805f0180061018806301900650198068019c06901b406c01ac07001a807201b806f01cc075fffc07101d807401dc07801e407b01e807d01f807f01f0080020c08102180870210082022c088fffc08c0224085023c08a024008d02380910250092024c0970264095027809802680a3027009b0274096028009f02840a202900a502980ab02b00a702a00a902a80ad02bc0b302b80b202c00b502d00b602dc0b102e00b9fffc0ba02f00be02ec0bf03000c1030c0bd03080c403140c703200cb03300ca03240ce03340d003480c6fffc0cf03440d5034c0d403600d703580da03640dd03780db03700df03900e003980e203940e303840e703a40ec03a00f003a80ef03c80ed03d00eb03b80f303d80f103dc0f803f00f503e40fb03e810103f40fefffc0ff0400102042010304301050410109041810a042c107044410f0440114044810e044c10d04641150458117fffc118046811b047011d048011f048411e048c1240488125049812704a012904b012a04ac12f04b812d04c013104c813304d413404d813704e013904e813b04f013d04f8142050013f05041430518144051c1450528148fffc14e05301490540151054814f052c14d054c1540558155055c158056c15a056415c057415e057c1610583fff0588163059816505a016405a416705a816e05b016b05b416f05c017305c817405c417505d817705f017805e8179060417d05ec17e05fc180060c184060818a061c186062c185062018c063418e0624190063c191064bfff064c196065c195065019d066419a066019b067819c06881a5067c1a406801a606841a306a01a9fffc1a706b01aa06ac1af06b81ad06c01b406c41b306dc1b506d81bd06c81ba06e01bc06ec1c106f81c007201c206fc1c407281c307141c6072c1c907301cd07381c707401d307441cf07541d407581d707481d9fffc1d807681db0a901dc0a942a70aa02a60ab02a90ab82ab0aa82ad0ac02af0ac42b20ad42b40acc2b70ad82b8fffc2bc0ae42c00aec2be0ae82bd0afc2c10b0c2c40b082c50b182c70b242c80b282cb0b342d40b402ce0b3c2cc0b482d50b582d10b602d70b4c2da0b702d90b782db0b7c2e10b802dd0b942e20b8c2e40b9c1dd0b982e90ba3fff0ba82ee0bb42ec0bbc2f10bac2f00bd82f70bc82f30bd42f80be42fb0be82f40bf03020bf83000bfffff0c042fd0c143030c243040c183070c2830d0c3030b0c3c3080c403120c383140c443130c5c3160c6c3150c6031a0c6431c0c883230c7431e0c803210c903260c9431f0c9c3280ca83290cac32f0cb41df0cb03320cc7fff0cb83300ccc3350cd03380cdc3360ce433c0ce833d0cfc3410cec33e0d083400d103430d1c3450d20346fffc3490d3034a0d383500d3c3530d4434b0d4834d0d503590d5c3560d683580d5435b0d7435f0d7035e0d803620d8c3640d843660d943670da036a0da436b0db036d0dbc3730dc83700db83740de41e2fffc3750dd83770dc437a0de037c0dec37d0df837f0e083810e003830e1038b0e243850e1838a0e383880e30387fffc38d0e403910e4c38f0e543920e503960e5c3990e683980e7c3a10e6c39d0e703a20e783a00e8c3a40e983a50ea43ab0e9c3a80ea83ad0eb03af0ec83b00eb83b10ed03b50ecc3b60ee43ba0ee03bb0edc1e0fffc3bc0efc3be0ef43c00f083c30f143c40f1c3c10f183c90f283cc0f343cf0f203ce0f403d70f2c3d20f4c3d40f57fff0f443d60f603d90f683db0f743dc0f7c3e00f783e50f883e60f8c3e40f843e70fa43ea0fa03ed0fc03eb0fb83ec0fbc3f10fe03f20fcc3f60fdc3f40fe43f50fec3fd0fe83fc0ffc3fe100040410041e3fffc4031014402101c408102840b101840d1038409104440c1040413105040f1048416105c415106041e106441a106c41c1077fff107c4201084422108c4241094426109c42c10a042a10a442e10ac42d10bc43010c443310d043710d443b10f443210d843810e443e10e843c110044110fc443111044b1108445111c44611201defffc449113444c1128454114844f11404511138456114c455115c4581168459116c45c118045e1184462119845f11a3fff118c464119447011a446a119c46b11b046e11bc47211b447411cc47511dc47111d847c11e047b11e448011f447e120c48611e8484120847f1520481121c54a1530549152c54d153854f154055312141e1154bfff15505561544557155455a1560559157055e156c560157455f158456415885631598568159456715a456d15b856afffc56b15b056f15d857115c857315d057715c057515ec57915f457f160457c15e057a160057e160c586160858a1624585162c587163c584164c58d163858c164059516485881660591165059612201e4fffc597166859d166459c166c5a1167859f16805a2168c5a416945a6169c5a816a85ab16a45ad16b85af16c45ac16c05b516c85b3fffc5b616d05b916dc5bb16e85bc16e05bf16f85c0170c5bd17045c217105c617305ca17145cb17205c917385c717345cf17445d017485d317545d4175c5da17645db17585d817705e112281e6fffc5de177c5e017905e217745e5178c5e6179c5e817ac5e917bc5ec17a85ed17c05ee17d45f317c45f217dc5f4fffc5f617e05f917e85fc17f85fb17fc5fd18046001808604180c6071818608181460a183c60b183060d1844609184860e1840616185061318546181864617187061b186861d187861f1890620188c62112301e81894622fffc62818a4626189c62e18a862c18b463218c062f18ac63118d063618dc63318e063518e463b18f463cfffc63a18f863f19086411900643191864719206441924645192864b193864c194064f1934651194865319586571950658196c65a195465c196465d197865f198066119886631990665199c66619a466a122c1e7fffc66819b466c19b867019c466f19ac67319c867419d867519e867919dc67819ec67d19f067f1a006831a04684fffc67e1a086871a2c6881a1868d1a2468e1a3068a1a146901a446921a4c68f1a546941a5c6961a686981a7469c1a6469e1a7c69b1a8c6a01a886a11a906aa1a986a51aac6a71aa06a91ab06ad1ab86b112241e51ac06affffc6b41acc6b21ad86b51ae06b91ae86b71af06bf1aec6be1af46c11b086c01b246c31b146c71b186c41b23fff1b286cd1b2c6cc1b446ce1b406cf1b606d31b586d21b5c6d41b646da1b546db1b806dd1b706e11b786df1b9c6e21b8c6e41b946e61ba86e81bac6ec1ba46ee1bb46f31bbc6f21bc06f41bd86f5123c1ebfffc6f11be06f91bdc6fc1bf46fb1be86ff1bf87001c0c7021c107051c1870f1c2070b1c307071c2470a1c34711fffc7121c407131c387151c507171c647161c6071a1c6c71f1c7071d1c8071e1c887231c987251cac7211ca072a1c907271cb07331ca47301cbc72e1fb47ef1cb47ec1fc07ee1fc87f51fc47f31fdc73412401ecfffc7f41fd87f81fec7fe1fe47fc1ffc7fa1ff4802200480320008042020805201880b201c80d203880c202480ffffc80a20408122044814204c815205c816206081a2070819207c81b207481e2080823209082220a4821209482720a8828209882b20b482e20bc82c20c083120c883320d083520dc83820e883620f873612481eefffc83920f483b20fc842210483c2110840211c84321148482118849212c84c212884d213884f2140851214c852fffc854216485621548582168857217085b217485e218085f218c867219486121a886221a086621ac86421b086e21a486d21bc87021c487221cc87421dc87921d487b21f087621e887821f487e21fc73212381ea2203fff221088222048832230885222488a2220886221c88e223c88b224488d224089222508932254896226489a225ffff226089b22708a2227489e227c8a0228c8a722848a522a08a622a88a422a48ac22ac8ad22b88af22c48b322c88b022d08b722d48b622e48ba22e08bb22f08c222fc8be22f48c623008c4230473512441ed230ffff23148c9231c8c823288cb23308cf23348d623408d2234c8d123388d423548d723688d8236c8d923708dd237c8de23808e7fffc8e123888e823908e623a48e523a88f1238c8ed23b88eb23b08ef23c08f223d08f323d88fa23dc8f523e08fc23e48fb23f48ff23f890224009032404904241490624289072420737124c1ef243090b2434909fffc90e243c9112440912245091324549162478919246c918245c91c247491f248091a2490921249bfff248892324b0925249c92824a892924bc92b24b493124b893024d093224cc93524d893724e093a24e493b24f093f250493e24f49452500944250c942251c946252094a252494e252c952253473912541f12543fff253094f254c954255895125609572564955256c960256895c2574962257c963257896125949642598968fffc96b259c96a25a496f25b096d25b897125c097325c897425d497625e097725e497a25ec97c25f497f260098125f898226189832610985261c98a262098f26249902630991262c98e2634992265073112341e9265bfff264c9952660997266899b26709a2266499e268c99f26749a126809a426989a726a09a926a89ab26b89acfffc9af26b49b026c49b226d09b326d89b526e89bf26dc9b826e49bc26ec9c126f89c0270c9bd27089c427149c727189ca27309c827249ce272c9d0273c9d127549d227349d327589d9275c9d4276073d12641f5fffc9da276ca912a409dd2784a962a48a932a50a952a60a972a64a9d2a68a9b2a94a9e2a7caa02a88a9c2a84aa4fffcaa62aa4aa72a8caa82aa8aae2aacaac2abcab02ac4ab52ab4ab22ad8ab32adcab82aecaba2af0abd2ad0ac32af8ab92b00abf2b08ac52b04ac42b30ac72b28ac82b18acb2b24acd2b38ad0277073812501f02b3cad12b4ffff2b48ad42b5cad52b58adb2b60ad92b68ade2b70add2b80adf2b84ae22b8cae42b94ae62b9cae8fffcaeb2ba4aec2bb4aea2bb8aef2bc8af02bccaf42bc4af52bdcaf82bd8afa2becaf92bf0b002bf4aff2bf8b012c08b042c20b032c18b052c1cb092c2cb0a2c38b0d2c30b102c44b0f2c48b13278c73f126c1f72c53fff2c54b172c58b182c6cb192c68b1c2c74b1e2c88b1f2c80b212c9cb252c90b282c8cb262cb0b292cbcb2afffcb2b2cc0b2d2cb8b352cccb362cdcb312cc8b342ce0b3a2ce4b3b2cf4b3c2cfcb3e2d00b422d04b462d14b432d10b472d20b492d28b4b2d30b522d4cb512d34b4e2d3cb502d50b552d60b56277873a12581f22d64b5b2d6bfff2d5cb5c2d78b5d2d80b5f2d84b622d98b632d90b672da0b652dacb6d2da4b6c2da8b6f2db8b752dc7fff2dc0b732dc8b742ddcb762de4b7a2de0b7b2e00b7e2df4b7f2e04b822e10b862e1cb7c2e14b8a2e0cb8c2e2cb8e2e20b8f2e34b922e40b892e44b942e4cb952e60b992e58b972e68b9d277c73b125c1f32e8bfff2e7cb9b2e78b9c2e8cba02e84ba52e98ba42ea8ba92ea0ba72eb0bb32ec4bab2ebcbae2eb4bb02ed0bb22ed7fff2ed8bb72ee0bb92eecbba2ef0bbf2ef8bbd2f00bc12f10bc32f08bc52f28bc62f2cbc72f30bd22f20bce2f24bd52f34bd02f4cbcf2f44bd82f5cbd42f58bda2f64bdd2f70bde2f7cbe2278073c12601f4fffcbdb2f84be02f90be32f94be62f9cbe82fa8beb2fa4bec2fb4bef2fc0bf32fc8bee2fc4bf42fd4bf82fd8bf7fffcbfb2fe4bfa2ff0bfd2ff8bff3004c003014c033008c04301cc063024c0a3020c0d3038c0c302cc10303cc133044c143048c15305cc183058c193068c1c3074c1b3078c1f3084c203090c23279074012701f8fffcc273088c293094c2630a0c2b30b4c2a30b0c2e30bcc3130c0c3230ccc3430d8c3530dcc3d30e4c3a30e0c3b30f0c3efffcc4130fcc40310cc423110c46311cc453120c4e3134c4a312cc503130c4f3144c543148c533154c5d3160c573164c563168c5c316cc5f3178c613180c633198c623194c6a31a0c6427a074412801fcfffcc6b31b4c6731b0c6f31a4c6e31ccc7131c8c7431c0c7531d8c7731e4c7831e8c7c31f4c7e31ecc833208c8031fcc81fffcc8434d8d393214c8c321cd3434dcd353220d3d34e0d3a3500d4134ecd4234f8d3f34f0d473538d433510d483518d453534d49352cd4a3550d4c353cd51354cd503548d553558c86278873e12681f6fffcd583564d5b355cd5a3570d5d3578d613588d603590d67358cd5f3594d6635a4d6835b4d6a35acd6e35b0d6f35c0d71fffcd7235d0d7335d4d7735f8d7835ecd7635e4d7d35f0d8135fcd8035e8d82360cd853610d86361cd88362cd8d3624d8c3640d8a363cd923638d933644d993660d94365cd953670c89279474112741f9366bfff366cd963678d9d3680d9f3684da23694da636a0da736b0da336a4daa36acdad36bcdb036b8da436d4db236cffff36d0db736c4db636e0dbd36e4dba36ecdbc36fcdbe3700dc13708dc73710dc53738dc6370cdca3720dcf3724dcc3740dd4372cdcd3748dd63754dd3375cddc3744dda3774dd83764c8e27a874612881fe377ffff3780dde376cde13798de33794de2379cde437a8de837a4deb37b0dee37b4def37c0df237c4df337d4df6fffcdf437e8dfb37e0df737f0dfe37f4dff37e4e003804e033808e063824e05381ce083828e0b3810e0e3830e0f3840e113858e14384ce0d3860e12385ce153864e1b3868e1e3870e1d387cc8a279874212781fa3883fff3884e24389ce263888e2538a0e2338a4e2a38ace2c38bce2d38b8e3238c4e3038cce3638d4e3438dce3838e4e3afffce3c38f4e3f38ece4238f8e433910e403914e41391ce463928e493920e4b3930e4e393ce4d3944e503954e52394ce59395ce583950e5c3968e5e3958e5d396ce5f3980e613988c8d27a474512841fdfffce633990e6639a0e65399ce6a39a4e6b39b4e6e39b0e7039d0e7139c8e7539bce7339dce7639e4e7839e8e7cfffce7e39f4e7b39fce803a08e813a0ce853a1ce843a24e863a20e8a3a34e8c3a2ce8e3a44e8f3a40e923a50e9c3a4ce963a5ce953a60e993a68e9b3a78e9f3a74ea13a88ea03a8cea43a94c8f27ac747128c1fffffcea73a98eac3aa0eaa3ac0ea93aaceb33ab4eb23ab8eb13ad0eb53adceb93abceba3ae0ec13ad8ebb3af0ebd3af8ebf3b00ec23b1cec63b10ec83b27fff3b2cec33b14ecf3b28ecc3b38ecd3b40ed13b48ed43b54ed33b60ed73b68ed93b58edb3b78edc3b74edf3b84ee23b8cee43b94ee03ba8ee73b98c49269470111741b93ba0ee93baffff3bb0eed3bc0eee3bc8ef13bccef43bd4efa3bd8eef3becef83be4f003bf0ef73bf4f013c08efe3c0cf053c13fff3c20f073bfcf063c2cf093c30f0a3c34f0f3c44f103c48f0e3c4cf143c58f173c54f183c64f1a3c70f1b3c7cf223c78f1d3c84f233c90f253ca0f203cacf263c9cf293cb0c8b279c743127c1fb3ca8f2f3cb7fff3cb8f303cccfd83cc8f313f68fdc3f6cfd93f74fde3f80fdf3f84fe53f88fe33f9cfe43fa4fe6fffcfe83fb8feb3fa8fec3fbcff13fc8fed3fd0ff33fc0ff53fd8ff83fe4ff73ffcffa3ff4ffe3ff10003fed002400d0014015006401d009402100c403500e40290044041011402d00f3cd0c9027b07481290200404bfff405101340590194055017406901d406101b408501c407901f40810234099024409d028408902540b5029fffd02c40c102b40a902f40b903140c903440cd03640d503740e103940f503a40f103b40f904040fd0414109044410d048411504d411904b412505341310474129050413d04e41490543ce4c9527c474d12a4205415bfff4145055416105a4165057417105d416d061417905f4189063419506041a1064419906741a506c41a906e41affff41bd06d41c107141c907441cd07541d907841e907741ed07941f507c41fd07e420508042090834215084421908a421d089423108d422108e422d090424d08f424909542590913cd8c9227b874a12982024253fff425d098426509a426d09c427509e427d0a042850a242a10a342910a6429d0a542a90a942ad0ac42b50aefffd0b142bd0b342c10b542c90b942d10b742d90bc42e90b842ed0bf42f90bd43050c443010c2430d0c643150c8432d0c743250ca43310cd433d0d243390d143410d643510d3435d0d53ce0c9427c074c12a0204fffd0d843650da436d0df43750dc43790e1439d0e243950e443810e343a10e643ad0f143a50ea43b10f243b50ee43c3fff43cd0ef43d10f743d50f843e90fd43f10f643fd10043e50fb44090fe441510344051044419109442110f4429107442d10d443110e44591104449118446d1114451115445d1193cd4c9127b47491294201444ffff4469122447911c447d11d4481121449112344a1126449512944a912f449d12b44b512c44c513044d112e44cffff44d913244dd13c44e113b44d513944f513f4501142450513a451113e450d14645151484525147452914b453114e453514f45491514541155454d1564551158455d15a456515c3ce8c9627c874e12a8206456ffff457515e457d16045851664589165458d16445a1169459d16a45ad16d45b116f45c117245b917145cd178fffd17645e517745d117545e917b45f518045fd18145f118245f9184460d1854629189461d186463118e462118d463d18b464119246451984651193465d199466919b465519c46751963cf0c9827d075012b0208468519e4683fff468d19f46991a446891a546a51a746a91ae46a11ac46bd1ab46b51b146cd1b046c91b546e11b646d11b7fffd1ba46e51c146ed1bd46f91bc46fd1c547091c347011c447211c6472d1c747251ca47311cd47391cf47451d347411d247551d4475d1d647751d847651da47711de47811e13cf4c9927d475112b4209fffd27f49f927c49f52804a092814a0d2844a252854a1928c4a212874a2928b4a3928d4a3d2904a452924a51295fffd2934a592974a692984a6529b4a752a14a7129f4a8129e4a892a34a992a44a952a74aa12a94aa92ad4aad2b04ab92ac4abd2b14ac92b44add2b64ad52b94acd2ba4ae12bb4afd1e33cfcc9b27dc75312bc20bfffd2bd4af12be4b012c14b0d2c24b152c64b212c44b252cc4b292cd4b1d2cb4b3d2ce4b4d2d04b452d54b512d2fffd2d74b592db4b612d94b712da4b792dd4b7d2e04b892e14b8d2e64b952ea4ba12e74ba52e44bb12eb4bbd2ed4bb92f14bd12f04bdd2f54bc92fa4c012f84bd92f34bf12fb4bfd1e43d00c9c27e075412c020cfffd2f94c052fd4c193034bf93024c113054c1d3094c313084c2d30d4c3d30e4c513104c453124c4d30a4c55316fffd3174c613194c7131a4c6d31e4c753204c7d3214c8d3224c9d3254c993294c913284cad32a4cb13304cb932d4cbd3334cd93314cc93354cdd33b4cd13414ce13394ce933e4cfd1e73d0cc9f27ec75712cc20f4d0133cfffd3434d0933d4d193444d2534a4d153474d2d3484d393504d3534c4d4d34f4d453524d513554d59357fffd3584d6535a4d7935b4d713664d7d3604d8535d4d8d3644d8936a4d9d3654da53684db136d4db936b4dc53734dc936f4dc13754dd137c4de53774dd93784ded3834df537a4df91e83d10ca027f075812d02104dfffff4e013824e193854e1d3814e213844e2538b4e3538c4e2938e4e3d3904e453964e493934e513954e61397fffd39b4e7139e4e753a14e653a04e6939f4e893a34e913a74e993a54ea93a84ea53ac4ead3ad4eb93b24ec13b14ebd3b44ecd3b54ed93ba4edd3b84ee53bb4ef13bf4ef53be4f0d1e23cf8c9a27d875212b820a4f013c14f193c2fffd3c44f1d3ca4f153c94f213cb4f313ce4f453cd4f3d3d34f493d64f513d04f6d3d74f613d9fffd3d54f693dd4f793dc4f853df4f893e64f813e34f913ea4f9d3e54fa53e84fb13ee4fad3ed4fbd3f14fcd3f04fd13f54fe53f74fc93f84fe93fe4fed3ff4ff14034ff53f650051e63d08c9e27e875612c820efffd4055001402501d4045025406502140e502940b503540c504940f504141150514135055416505d419506941c5063fff507d41e506d41d50854205095422508d424509942750a542850a942d50ad42e50c143150b142f50cd43250d143550e143950ed43750e943c50f543650fd44050f944151111e93d14ca127f475912d42115115442fffd4495119448511d443513144a513544e512d44f51514525145450514d45851554575165456516d45afffd45d518145e5189463517145f51854645195466519d46851a546c51ad46a51b947051b546f51c547451c947951cd47551d947b51dd47851e947c520947d521547e520148152111ec3d20ca4280075c12e0214fffd4865229487522d48c5481523548948d54995245485528549d529549552b54a952e54b152d54c552f54c153654d3fff54c953554dd53854cd53954e953c54f554054f953f54ed5415509543551554955115475521546552954b554d54c553954d553d551555155655415555549557556155b52211ea3d18ca227f875a12d82125567fff557555a558d55f557155e5585562559156055a15675595569559956f55a956b55b556c55b957155c9570fffd57355d957555d157755e957855f557955ed57c55f957f560d58256115805615581561d586562558b563158d562958e563d588564d5905655591565d594564959a566159952251e53d04c9d27e475512c420d567559b567ffff56715a0565959e56855a2568d5a456955a6569d5a956a15aa56b15ab56b95af56c15ad56cd5b156ebfff56c95b556dd5b456f55b856e55b656ed5be56f15bf57015c157095c3571d5c457215c557195c957395cf572d5ca57315d157355d057515d357555d957615d6575d5da523d1eb3d1cca327fc75b12dc213576ffff57495e857715de577d5e057855dd57895e457955e3579d5e657a95e957ad5ed57bd5ec57b95f157cd5f257d3fff57d55f057d95f757e95f957f15fb57f95ff57e15fd5801601581560458256075809603582160a581960c582d60d583960f58496105845616585161a584d618585561752391ee3d28ca6280875e12e8216587161bfffd619587561f5885620588961e5895624588d62658a162a589d62958c162b58b162d58cd62e58bd631fffd63558c963858d163658dd63b58e963958f163d58f963f590564259116435901645591964759216495929652593564b593d64e594164c594565359556545959658596d65752451ed3d24ca5280475d12e4215fffd65d596965e5965662598165c598565f59956635999667599166959a166b59a966c59b966f59c166d59c5672fffd67359e167559d167a59f567659dd67959ed67f59f16815a0967e5a016855a0d6845a1d6885a196895a2968c5a3568f5a3968b5a496905a556935a616915a596975a5169952411f03d30ca8281076012f0218fffd69a5a6d69c5a796a25a756a05a7d6a35a996a75a856a95a916a85a956aa5ab16ab5ab56ae5ac56af5ac16b25acd6b5fffd6b45add6b65ae16b95af16bb5ae96bd5af96c05b0d6bf5b056c45b096c65b156c95b216cf5b296c75b2d6cd5b316ce5b496d05b456d35b5d6d45b556d65b616dd52491f33d3ccab281c76312fc21b5b67fff5b696db5b716df5b796e05b8d6e45b856e55ba56e85b996e75b896eb5bb16ea5bb96f05bbd6ed5bc56f45bc96f5fffd6f35bdd6f65be96f95be16fd5bed6fc5c056ff5bf97025c0d7005c117075c197055c2170a5c2570c5c3d70b5c3570e5c417115c497135c517155c597185c6971752511f23d38caa281876212f821a5c67fff5c6d71c5c8171f5c757225c8571e5c957245ca17265ca972b5cb17295cb572e5cc172f5cc97315cd17385cd7fff5ccd73b5cd973a5f117c55f197cb5f1d7c85f317ca5f257ce5f457cd5f3d7d05f497d55f4d7d65f657d45f617db5f5d7dd5f697de5f717df5f817e15f917e35f89737524d1ef3d2cca7280c75f12ec2175f9bfff5fad7e95f9d7e55fa17ec5fb97ea5fbd7f15fc17f25fb57f45fd57f35fd97f75fe57f85ff97fa5ff57fbfffd7fc60017ff600d80260058056011807602180a6031809601980d603d815604180e604d80b60458126051819606181b6069816605d81c609981d607d824608181e608d73c52591f43d40cac2820764130021cfffd8216089825609d82960b182b60a982860b982d60cd82f60c183460d583260e183160d9837610d83b60e983c60e583f60f583efffd8406109844610584561198496121847612d84a613d84c615584d61398506151851614d8576165858616d85c615985a614985d617d8656181861618973952551f13d34ca9281476112f4219fffd85e618d866619186961a186761a987261b986b61b187061bd86d61cd87161d187561dd87661e587861f187afffd87d61ed87e6209883620187f62118856205887622588a622188f621988c622d892624588d623989362518906255896625d898626989b626589e627d89d628189c628d740525d1f83d50cb02830768131022062898a5fffd8a162918a662a18a762a58ab62b58ae62b18af62c18aa62c58b362c98b462d58bb62d98b762e98b862e7fff62f18bd62f98c263018bf630d8c563118c163198c9631d8c863298cb63358cc63398cf63418d163498d363518d563618d6635d8db63658da63718dd63798df638174452611fc3d60cb4284076c132022463858e2fffd8e363918e963958e663ad8e763a98ec63a18f063b58ee63bd8f363d18f263c58f663dd8f863d58fa63f98f963effff63f18ff63f59006405902640d90464159066421907642590b643190e643590a644590f644191264559146459913645d91a6465918646d91c647591e647d73d52651f53d44cad2824765130421d649bfff6481927648d924649592164cd92964b5928648992b64b192e64c992f64c593064d193564a993664e1937fffd93964ed93a64f993c6501941650993d64fd944652d947651594365259486535946652994e653194f6541951654d95465619526559957656d955656595a657995c658174352711fb3d5ccb3283c76b131c2236575963657d967fffd961658996465a5968659996a65b596565b997265ad96f65b197165c197465d597365dd97665e3fff65f197a65e598065f597f65ed98165f99826611985660d9866625988661d98a663198b663598e663d990664999166559936651996665d998667199b666599a667574252791fa3d58cb2283876a131822266799a0667d9a1fffd9a966899a366959a666919a766b19a866ad9aa66b59b066cd9af66b99b466c59b266d99b766e19ba66f59be66d59bbfffd9c066e59bc66fd9c167099c367159c667119ce67219d067259cd67299cc673d9d467459d567499d6674d9d867659da675d9dc67759de671d72351fd1db3cdcc9327bc74b129c203fffd9df676d9e067919e1679d9e667a1a6869a9a6969b9a6b69b1a6f69b5a7069c5a7369d5a7269d9a7469f1a77fffda7969e1a7b69fda7a69f5a826a05a8069f9a836a11a866a25a8a6a1da886a2da8c6a35a856a41a8f6a49a8e6a51a916a4da976a65a956a75a966a69a986a6da9e67a5745527d1fd3d64cb5284476d1324225fffdaa46a7da9c6a81aa16a99aa56a8daa86a89aa96aa9aa76aadaae6ac1aac6ab5ab26abdab56ac5ab36ad1ab9fffdab76ae9abb6ae1abd6af9ab66b01abc6b05ac26afdac36b11ac56b1dac96b19ac86b29acb6b31ad06b39acd6b3dad26b45ad46b4dad66b61ad76b71ad56b69ad967a974652811fe3d68cb6284876e13282266b6ffff6b75ade6b7dae06b91ae16b8dae66b9dae56b89aec6ba1ae96badaea6bbdaed6bc1aee6bc5af26bd1af36bd5af7fffdaf96be1af66bedafc6bf5aff6be9b006bf9b026c11b016c0db056c19b086c1db0a6c31b096c39b0b6c35b106c3db156c45b146c4db1e6c59b126c69b1867b174852852003d70cb8285077013302286c5db196c73fff6c7db1b6c81b1d6c89b216c91b236c99b276c95b286ca5b2e6cadb2a6cb1b2d6cbdb306cc5b326cd3fff6ccdb356cddb3c6cedb396ce9b366cf5b386cfdb3e6d11b456d1db406d09b416d0db466d21b496d31b4e6d3db4a6d2db516d35b526d4db546d41b596d59b5b67b974a52892023d78cba2858772133822afffdb576d55b5a6d61b5c6d7db616d75b5e6d81b626d9db636d95b646da9b666da5b686db5b6c6dadb6e6dc1b6ffffdb716dc9b736dddb746dd5b766de1b7b6de9b796df1b836e05b7f6e09b7e6e19b7d6e11b8a6e01b856e21b876e2db896e31b8f6e35b906e45b926e55b8e6e5db9367ad747528d1ff3d6ccb7284c76f132c2276e53fff5299b966e69b986e65b9b6e71b9d6e7db9e6e89ba16e81ba66e8dba46e9dba56ea5ba86ea9bad6eb9bacfffd4a46ebdbb16eadbb86ec1bb36ed1bb26ed9bba6eddbb56ef5bb96eedbbf6ef1bc06ef9bc16f09bc36f1dbc56f11bc66f21bc96f35bca6f39bcf6f31bcb6f49bd167b574952952013d74cb928547711334229fffdbd06f4dbd46f59bd56f5dbd86f65bdb6f69bde6f71bdd6f7dbe06f8dbe16f89be46f95be66fa5beb6f9dbea6fbbfff6fb5bec6fa1bef6fc1bf46fc5bf26fd5bfa6fd9bf76fcdbf86fedbff6ff1bf97001bfe6ff5c037005c027019c077011c087015c097031c0b7035c0a7039c1067c574d52a52053d84cbd2864775134422d7047fff703dc137049c167051c177069c18706dc157071c1d7065c1f7079c207085c23709dc227091c257099c2970affff70a9c2870b5c2e70bdc3170b1c3370d1c3270c1c3570e1c3770f5c3670e5c3c70e9c3b70f9c3f7101c42710dc417111c477119c457121c4b7129c4c7125c4d67bd74b529d2033d7ccbb285c773133c22b7143fff7139c4f7149c577145c537155c547165c5a7161c56716dc5c717dc5d7179c607185c647195c637189c66fffdc68719dc6971adc6d71a9c6c71c5c7071b9c7271cdc7471d5c7771e5c7671e1c7c71f5c7a71f9c7f7201c817209c84720dc7b722dc85723dc8e7229c8c7221c8d67c174c52a12043d80cbc2860774134022c7243fff7245c927431c94743dd0d7439d107445d127451d15744dd177459d19747dd1b7461d1a7479d1c7481d21748bfff7475d237491d2774a5d2574a1d2b7499d2c74a9d2e74b5d2f74c1d3174cdd3274d1d3574e5d3674ddd3874e9d3b74f1d3f74f5d3e7505d40750dd427519c9367d175052b12083d90cc0287077813502307515d44fffdd477521d4a7525d4c752dd4e7535d4f7541d577545d567549d537565d607551d55757dd587569d5efffdd5c7585d5b7575d65758dd6275a5d677591d6675a9d6b75b5d6c75bdd6875d1d6e75d9d7075c9d7575ddd7175cdd7975e1d7a75edd7c75f5d7e75fdd827601c9567cd74f52ad2073d8ccbf286c777134c22f7611d81fffdd837615d877619d887625d8b7629d8d7639d8f7641d8c7649d937645d947655d96765dd987665d9bfffdd9a7679d9c7675da07685d9f768dda47695da27699da776a1daa76addac76c1da976b9dad76c5db276d5daf76d9db476dddba76e5dc376cddbc76e1dbb76f5c9867d575152b52093d94cc12874779135423176f9dbf7701dc27711dc6fffddc57705dc87735dc9771ddca772ddcf7731dd07745dd37739dd27751dd57759dd7fffddd87765ddb7771dda7785ddd7781dde778dddf7791de27795de677a9de9779dde877b1def77added77b9df277c1df177d1df577cddf877dddfb77e9dfc77d9c9667c974e52a92063d88cbe2868776134822e77e7fff77f5dfe77fde007809e01780de057819e09781de047829e0b7821e107835e0c7839e11783de147859e12fffde137865e157869e18785de1c7875e1b7879e21787de227881e27788de247895e2878a5e2678b5e2a78b9e2c78c5e2b78cde2f78c9e3078dde3478d9e3878d5c9b67dd75352bd20b3d9ccc3287c77b135c233fffde3b78e5e3c78e9e3d78f9e4178fde427901e46790de447915e4a791de4b7939e4f7925e4c7935e487941e51fffde537951e527955e567961e5a795de597979e5c796de5f7981e617975e637991e627995e66799de6a79a1e6b79b1e6d79b9e7179bde7379a5e7279c1e7579d9c9767e575552c520d3da4cc5288477d136423579dffff79d1e7879e5e7b79e9e7d7a05e7f79f9e807a09e7c7a11e837a19e887a15e877a25e8b7a29e8c7a4de8d7a3bfff7a49e8f7a41e957a45e947a61e967a5de997a69e9c7a6de9d7a7de9e7a85ea07a89ea47a9dea57a99ea37aa1eaa7aa5eab7ab1ead7abdeae7acdeb07ad9c9d680175c52e12143dc0ccc28a0784138023c7ac5eb2fffdeb47ad5eb77af1eb97af9eba7b0debb7ae1ebd7b11ec17afdec27b01ec67b1dec97b2deca7b15eccfffdecf7b35ec87b39ed17b41ed27b4ded57b51ed67b7ded77b6ded87b69ed97b75ede7b71ee07b85ee37b89ee57b99ee47ba1eea7bb1ee77ba5eef7bc5eeb7bc1c9967e975652c920e3da8cc6288877e13682367bb9eedfffdef47bc9ef37bd9ef87be9efb7bd5efc7be5ef77bf5efe7bfdf017c01f047c0df057c19f027c1df0b7c23fff7c25f0a7c39f107c3df0c7c49f0d7c51f117c55f167c65f187c5df1b7c69f1d7c81f1e7c71f1f7c85f237c91f257c99f227c9df287cb9f297cb1f2f7cc1c9e680575d52e52153dc4ccd28a4785138423dfffdf317cc9f347ccdf357cd9f377ce1f397ce9f3d7cfdfb17ec9fb67ec1fb57ecdfb47eddfb87ee5fba7ef1fbb7efdfbd7ef9fc77f01fc1fffdfc27f0dfc67f15fc47f25fcb7f29fd17f35fce7f51fd07f31fcf7f4dfd57f49fd97f5dfda7f59fdb7f61fde7f75fdc7f81fe17c4dc6f672d727520d1df3cecc9727cc74f12ac207fffdfe47f7dfe37f9dfe87fa5feb7f99fe57fa9fec7fb5fee7fbdff17fc1ff47fc9ff57fd9ff87fe5ff37ff5ffb8009ffefffdffa80120008005ff77ffe003801a0058022009801e00c803600b803a00a803e014804a010804e0118056018806601a8072017807601f807a0207d09ca5681176052f12183dd0cd028b078813902408087fff808a01b808e0268092029809602780a202b80aa02c80b602e80be03280da03480d603380e203180de03cfffe03f80e603b80f603a811203e810a0408106046810e04b81460478122045813a049813204f8136052815205581420538162056816a05b815e059817205d7cedca6680975e52e92163dc8cce28a8786138823e817ffff817a060818e0658186066818a06a819e06c81a206b81b607181a606e81be07281d607381d207081da07781e3fff81e607d81fe07c81ea08081ee0828206084821608b821a083821e088822608a823a08c823608f82460908252092824e095827a096826609d826e0977d21caa681976252f921a3dd8cd228b878a1398242fffe0a0826a09c828e09f828a0a482860a5829e0a682a20a982aa0ab82be0ac82b60b082ba0b182ce0b682d20b5fffe0b882ee0b782e60ba82f20bd82fa0c083060bf830e0c283120c5831e0c683220c9832e0ca833a0cf83420cd83460d583520d3835a0d2835e0da83620d97d05ca8681d76352fd21b3ddccd328bc78b139c243836ffff83720dd83820de838e0e1837e0e5839e0e283920e883a60ea83b20eb83ba0ed83c20ef83c60f283ce0f5fffe0f683de0f983e210283ee0f483ea0fc8406103841a0ff83f610483fa10a8426105841e10b843610e843210f842211084461128456113845a114845e11c7d25ca7680d75f52ed2173dccccf28ac787138c23ffffe1188476119848211f847a1238486122849a125849212784a212a84a612d84ba12f84ae12c84ca13084c613584ce13784dbfff84e213a84f213d84e613e84fe13b85061428516144850e14685021498522147852a14c852e14d8542153853e155855e152855215185621597d2dca4681576152f52193dd4cd128b47891394241fffe15c857615a855a15b857a162857e164858e16085961668586169859e16a85b216e85c216b85c616f85ce16d85cbfff85d217685d617985de17885ee17d85f217e85ea18785fe1808606183862a1848622189861618d861a190863a18f862e18c8646192864e19586521967d29cac6821764530121c3de0cd428c078c13a0244fffe199865e198866e19d867e19a867a1a386821a4868a1a786861a686a21a586b21ab86a61aa86be1ad86ba1b0fffe1b186ca1b386d61b886de1ba86d21bb86f21b986f61be87061bf87021c3871a1c5870a254895a2578966255896e25a8972258897625f898225e89861c47d31ca96829766530921e3de8cd628c878e13a8246898bfff898e2658992266899e26989aa26889ae26c89b626e89be27789ce27089c627689d227289e227589f227d89e7fff89ee27a89fa2818a122838a0a27f8a162808a1a2888a1e28c8a2a2898a3a28b8a4a2908a5a28d8a3e2938a462948a562978a6229a8a6e2998a761ca7d4dcab682d767530d21f3deccd728cc78f13ac247fffe29c8a7a2a08a8e2a18a7e2a28a9e2a58a922a68ab62a88aaa2a98aae2ac8aba2b28abe2b18ac22b68ace2b58ae22b4fffe2b98aea2bc8aee2b78b022bd8b0e2bf8b062c28b162be8b1a2c48b2e2c78b222cc8b2a2cd8b262cf8b3a2d28b562d38b462d48b5e2d08b5a1c77d39cad6825765530521d3de4cd528c478d13a4245fffe2d88b662da8b6e2dd8b722df8b822de8b862e28b922e58b8e2e68ba62e78ba22ea8bb62eb8bb22ee8bbe2f6fffe2f08bc62f38bca2f78bd62f88bd22fb8bea2ff8bf23008bf62fe8be63018c0a3078c0e3048c163068c2630a8c2230b8c4230c8c3630e8c4630f8c4e1c87d41cae6869776534922e3e28ce6290879e13e8256fffdf518c5a3128c523178c623158c6631c8c6a31b8c7e3248c7631e8c863208c963228c8e32a8cb23268c9e3288ca632bfffe32e7cf232d8cbe3308cc63328cce3348cd63368ce23378cea33d8cee3398cfe3408cf233e8d0a3418d0e3448d163478d1a3498d2e34c8d221c97d35cb0683176853112203df0cd828d079013b0248fffe3518d2a34d8d3a3508d3e3538d563528d523568d663578d7635b8d6235e8d6a35f8d8235c8d863638d96362fffe3648d9e3688d9a36a8dae3698db236d8dba3718dc23728dbe3758dda3738dde3798dd23788dee37a8df237e8dfe3808e0e37d8e163828e0638b8e121cb7d49caf687d77b535d2333e3cceb291c7a313fc25bfffe38987323878e323868e363888e3e38a8e3a3918e4a3948e623938e563908e5a3998e5e39e8e6e39f8e723a1fffe1cd8e6a39d8e8a3a38e823a48e963a68e9e3a88ea63ab8ebe3aa8eb23b08eb63ae8ec63b28ed23b58ee23b98eda3b38eee3ba8ede3be8ef63bc8efe1d27d51cb3683d76b531d2233dfccdb28dc79313bc24bfffe3c08f0a3c18f0e3c48f1a3c88f263c58f2a3c78f2e3cd8f323d08f3e3ce8f463d58f4a3d38f5e3d48f6e3d68f623dc8f663ddfffe3df8f7a3da8f823e18f923e58fa23e28f8e3e68fa63ec8faa3e78fce3eb8fb63f08fba3ef8fc63f28fda3f58fd23f98fe23ff8ff21d47d01c9c67e175452c120c3da0cc4288077c13602348fea3fb8fde3fdfffe3fe900640390024049022405900a406902a4079036409903240e902e40f90424149046413fffe416904a4179056419906a41c906241b907a41d907e4219082423908a4279092428909a42590a642a90ae42d90be42c90d243190ba43290ce43090d61d77d91cbe687177853512303e30ce829107a013f0258fffe43690e243790e643a90f243d90fa44090ee441910e44490fe4429116446911e448912644b913244d913a450fffe44a913e45391464569156454914a45c916245d915e45a916e459917a461917e464918e46291a2460919646691b246e91aa46991be46791d246d91de1d37d8dcbf686d777534d22f3e2cce7290c79f13ec257fffe46b91da47a91c247191e247b91e647c91f647e91fe480920a485920e48492224fa93e64fb93f650093f24ff941a4f8fffe504942250593fa502940e50b9406509941e50c942a50f943650e9442511944e5129452515946251a945a519945e51b9476521947251f922a1d67d3dcc3688577d53652353e44ced29247a5140425dfffe490947a5209492525949a522948e52894a652794ae52a94ba52d94b253094c652f94ca53494d653394de536fffe49294e653a950253b94e253d94fa53c94fe542950e545951e5449506546952254a952e549953254d953a54f9542551954a5539566554955e555925e1d57d95cc0687577953552313e34ce929147a113f4259fffe556956255c957a55a956e55f9576560958a561958e564959a567959656b95a256a95b256f95a657195b656efffe57095ce57295da57495de57595e257a95f257995ee58195f657e95fe580961a5829612587962658a962e5859622583963658e9632591963e590921e1db7dadcc1688d77f536d2373e4ccef292c7a7140c25f9663fff964a595965e593965a599966e59c967a594966a59d968659f96825a2968e5a896965a696925aa969e5a996b25abfffe5ad96ba5b496c25af96c65b296ce5b596de5b896da5b996ea5bb96f65c196f25be96fe5c0970e5c297165c4971a5c797225ca97265cb92461d87d99cc2687977a53592323e38cea29187a213f825afffe5cc97425cd92565cf97465ce974a5d397565d797625d4977e5de97865d697665db97925dc976a5e297825e5fffe494978e5e797765e697a65ed97a25ea97ae5ee97b25fa97c65ef97c25f297da5f597ce5f497de5fb97e25f997f260197f6600980a5fe97fe603924e1d97d89cc4688177c53612343e40cec29207a4140025c926ffff981260b982260d9826605981a60c981e611984260f983a60a984a614985a617984e618985661d986a619fffe498987e61c987a61b988262498966229886628988e626989e62a98a662b98ba63398b262f98b663198ca63098d263698d663798e663898ee63c925a1de7d9dcc5688977e53692363e48cee29287a6140825efffe64098f663e98ea63f990664299166449926643991a648991e64e992a64b993264d993e650995a652994e654fffe657996665b9946655997265d996265f996a65e998a660998e6679992669999666199a266a99ae66699b266f99b666e99c267199ce67499de67292661dc7da1cc8689178053712383e50cf029307a8141026099d7fff99d9f6a99e267a99e667d9a0267b99f267e9a0667f9a0a6849a0e6869a166899a2e6879a326889a4268efffdf6c9a366919a2a6949a4a68f9a566979a4e6969a6669d9a6269c9a6e69f9a926a09a7a6a19a9e69a9a8a6a39a966a89a9a6aa9aae6a99ab26ad926a1da7db5cc7689578153752393e54cf129347a91414261fffe6b09aca6b19abe6ae9ae26b39ad66b49ada6b99af66ba9aee6be9b0e6bc9ade6c09b066c29afe6c59b126c89b2bfff9b266c69b1e6cc9b2e6d19b3a6cd9b3e6d59b426d49b4e6d29b626d79b5a6d99b6a6df9b726db9b766de9b8e6e59b826e29b866e69b926e892721e37dd9cd268b978a53992423e78cfa29587b2143826a9b9e6e9fffe6ea9bb26ee9bc26ed9bbe6f49bc66eb9bce6f29bd66f89bde6f99bda6fa9bee7019bf26fd9bfa6fffffe7009c0e7029c127099c1e7059c3e7069c2270a9c3670b9c6a70c9c4271f9c3a71c9c4a71d9c4e71b9c827249c8a7259c867369c7a7359c9a72992aa1dd7db9cca6899782537923a3e58cf229387aa14182629cde7279cd273afffe73c9ce27399d0273d9cfe73b9d3a79c9e7a73e9e8279f9e767a39e8a7a49e867a59ea27a7fffe7aa9eae7a69ea67ae9eb27ad9ec67b09ed27b29ebe7b89ed67b69efa7ba9ee67bc9ede7bd9eee7bf9f067c29f027c39f127c59f227c69f1e75192ae1e07dbdccb689d783537d23b3e5ccf3293c7ab141c2639f3a4ae9f2a7c9fffe7d19f2e7d39f3e7d29f327d79f527d09f567d69f627d99f6a7db9f767dc9f7e7e19f7a7e092bffff9f8e7e29f927e59fa27e99f9a7eb9faa7ed9fc27ee9fd27ef9fb27f19fca7f39fe27f69fd67f99fde7fc9ffe7faa00a7fba0027fd9ffa74f92ce1ec7df1cc668d179053b12483e90d0029707b81450270a016803a01a807a013fffa022809a02a80ba03280da03a80fa042811a04e812a062814a05e815a05a81ca06681aa07ffffa07681ea086822a09a823a092827a096828a08282ea0a682aa0b282ba0c282fa0b6831a0ca836a0ce837a0e2839a0ea83ba0d283ca0f675492b61e47da5cd868d579153b52493e94d0129747b91454271fffe840a1064aca0fa83fa11a843a10a848a11e844a12684aa11684ba13684ca13a853a146850a156852a162854a15e856fffe85a9206859a17a85ba172861a17e860a18e85da18a864a196866a1a2867a1ae86ca1aa86da1c286ea1be874a1ca875a1c6873a1da75292c61ed7dc9cc968a9786538923e3e68cf629487ae1428266846ffff877e1ee87861e687c61f087be1f387ca1f787d61f687d2207882220b883e209881a20c883a2108886213882bfff88361f887961d086da19c860a168853a134846a100839a0cc82ca09881fa064812a0308059ffc7f89fc8a1e2879a1de87aa1ee87ca1f675092da2117e01cd968e179453c124c3ea0d0429807bc1460274a1fa880fffe87fa206887a212885a20a888a226886a22a88ba23288ea23e891a236894a242895a24a893a25e898fffe899a26a89ba27a896a27289fa2968a6a2828a3a28a8a1a2928a9a29e8a8a2b28aea2ae8aaa2c28ada2be8b5a2c68b3a2ca8b4a2da8baa2e675592c22207df5cdd68e579553c524d3ea4d0529847bd1464275fffe8b8a2ee8c0a2f28bea2f68bfa3068c3a30a8c4a3168c6a31e8c9a33a8c8a32a8cda33e8d2a3428cba3328d5fffe8d3a35a8d7a36e8d4a36a8d8a3668dda37e8e0a37a8dca3868e2a39a8e7a38e8e5a3aa8e8a3928eda3b28e9a3ba8efa3c68f2a3c28f4a3d675392ca2227df9cda68d979253b924a3e98d0229787ba145827287ee8f6a3fffffa3ce8f7a3f68f8a3e68fca3ee900a3ea8fea406902a40e907a41a904a42290ca42690da42e90e884a90fa447fffa42a910a452915a44a913a45a917a462919a46a91ba472920a476921a49691ea48e928a49a922a492929a49e92ba4aa92ea4b2742927a1fa7d59cb2683976a53192223df8cda28d879213b824aa4b7fffa4ca933a4be930a4d6936a4d2931a4de938a4f693aa4ee93fa4fa943a4f2944a502941a516946a51e942fffe948a52e949a52a94ca53a951a536952a55294fa55a950a55695ca566958a56e95aa576957a58295ea57e963a586962a592965a59a969a59e75693222247e09cdc68e979653c924e3ea8d0629887be1468276fffe72ca5aa968a5b296ba5ca970a5c696ea5d2977a5d6979a5da978a5ce97aa5ee97da5fa97fa5f2982a602985a606757a60e986fffe984a62698aa62298ba63698ca63e991a63a993a642992a662997a65a994a66a99da66699ca65699fa6a29a4a90299ea69672392261e97d15ca167f575952d52113db4cc928947811374239fffe758a906a42a90ea44a69aa47a91aa4aa916a4ba922a49a93ea4ca942a53a936a4ea946a54a94aa55a95aa58a977fffa95ea5b9ca2a59a972a5ea97ea5aa992a60a98aa66a986a65a98ea67a9a6a68a9bea6aa9aea6ca9baa74a9c2a71a9caa6da9daa7ba69e76b92de2237dfdcdb68dd79353bd24b3e9cd03297c7bb145c273fffe9aca9d6a78a9cea79a9dea7ca9f6a80a9fea7aa9faa82aa0ea84aa06a85aa1aa88aa1ea8eaa2ea8faa26a8afffea8da6aaa8caa46a90aa4aa94aa4ea9aaa56a97aa6ea96aa66a98aa76a9eaa7eaa2aa86a9caa82aa4aa8eaa9aa9aaa5aaa2aabaaaaaa7a6b6759931e2267e05cde68f179853d12503eb0d0829907c01470278fffeaacaab69aeaacaaaeaabeab0aad2ab1aaceab5aae2ab9aadeab6aaeaabcaaf6ac3aafeabbab06ac2ab1aabea6a6ac0ab12ac7fffeac9ab2aac8ab36ac5ab3eaccab2eaceab4ead1ab4aad0ab72ad4ab66ad5ab5aad8ab6aad7ab6eadeab76adfab8eae1a6be72a921a1e27cf9c9a67d975252b920a3d98cc2287877a1358232fffeae4ab96ae6ab82ae2ab9eae9aba2aeaabb6aecabaeaeeabc2aefabcaaf6abc6af4abdeaf3abd6afbabe2afaabe6afdfffeb00abf2b02abfab01ac0eaffac12b07ac16b08ac2eb06ac2ab0dac32b0eac26b0fac4ab14ac46b13ac42b15ac5ab18ac66b1aa6c675a92d62147dc1ccc68a1784538123c3e60cf429407ac1420264a5be9a2fffe9a0a68e9b3a6ae9b0a66e9b2a6d29b6a6fa9bfa7029c3a7069c2a71a9cca7129c5a71e9c9a7629f3a72ffffa7d29caa7429b8a686987a5b6953a4e691fa4168eba3468b7a276883a1a684fa0d681ba0067e79f367b3ac6eb17ac72b1dac82b1ea72275b93262257e0dcdf68ed79753cd24f3eacd07298c7bf146c2779da7fffa76a768a7cab1fac86b22ac92b28acaab23a7d6b25ac9ab2eac9eb29acb2b2dacaeb2facc2b31accab339db7fffa7e2743a7469faaceeb34acd6b36acdeb3aace2b3cacfab3dace6b3fad02b43ad06b42ad1ab44ad16b49ad1eb48ad32b4bad2ab4da7da76a932a22a7e19ce068f979a53d92523eb8d0a29987c2147827afffe75ea766b4fad3ab50ad46b52ad4eb57ad52b55ad62b56ad66b5bad6ab5fad72b5ead86b65ad82b5dad9ab63ad8bfff9d8a9dbad9eb68adaab64adaeb6cada6b6eadbeb71adb6b73adc2b72add2b75addab78addeb7aadeeb7dade6b7eae02b7cadfeb82a7ee76c93322287e11ce168f579953d52513eb4d0929947c114742797e16b81a73bfffa6d6b83ae1ab85ae22b87ae26b84a7e6b8dae32b8eae2ab90ae2eb95ae3eb97ae46b98ae5ab92fffe9ffae51f57a7369b7ae72b99ae4eb9fae6ab9eae6eb9dae8aba0ae86ba4ae8eba5ae9aba7aebabafaea2bb0aea6baaaeaebacaecabb1a7de77093122277e21ce2690179c53e12543ec0d0c29a07c4148027cfffe9bcaedabb3aed2bb7aed6bad9c46bb8aee6bbcaeeebbaaefabbfaef6bc0af0ebc2af12bc5af06bc9af1abcaa7f2bceaf1ffffaf2e715af22bccaf36bd2af3ebd0af46bd5af4ebd4af5abd7af62bd9af7abdbaf7ebdaaf76be3af92be5af82be1af72be2a77274192761f97d55cb1683576953152213df4cd928d479113b4249fffebe6afa2be9afaabe7afaebecafb6befafc2beeafcabf1afd2bf5afcebf6afe6bf7afe2bffafeabfbaff2bfdaffac01fffec07b00ac03b002c08b012c05b026c0bb036c06b02ac0eb03ec10b032c13b056c12b052c18b05ec11b066c1ab05ac1bb072c1da7f675f92d22177dcdccf68ad787538d23f3e6ccf7294c7af142c267b07bfffa74ac20b08e49fb086c22b07ec24b09ac28b0a6c25b0aac27b0b2c2bb0b6c30b0c6c2fb0cac33b0d2c2eb0eac3592ebfffa7fac37b0dac3cb0e6c3eb0e2c3bb0fec3db10ac41b102c43b112c47b11ac48b12ac4cb126c4db12ec45b13ac4fb146c50a78e74492821fc7d61cb4684176c53212243e00cdc28e079413c024cfffec52b14ec54b15ec5ab156c56b162c59b16ec5db182c62b172c68b192c65b19ec63b19ac69b1aec6ab1b6c6cb1bffffb1bac70b1cac73b1c6c7cb1f6c7eb202ce4b1fec81b39ac82b396ce9b3aece7b3a2ceab3b2cedb3bacefb3c2cf1b3cacf3b3dac83a80276f931622c7e29ce6690979e53e92563ec8d0e29a87c6148827eb25bfffb212cf9b3d2cf7b3e2cf5b3eacfcb3eecfeb402d01b3fed03b40ad07b412d05b41ad0ab422d09b42ed0cfffec85b25ed0db43ad10b43ed11b44ed15b44ad16b462d14b46ed19b46ad1cb476d1eb482d21b47ed22b48ed26b4a6d25b492d28b4aec9ca832772933622e7e2dce7690d79f53ed2573eccd0f29ac7c7148c27fb4aad27b4bed2eb4b3fffb4b6d30b4ced36b4cad34b4e2d35b4e6d37b4ead3cb4f6d3bb4fad3fb506d42b50ed40b516d44b51bfffb522d47b526d4db52ad4eb53ed4cb542d51b54ed56b54ad54b556d57b566d58b56ed5ab576d5eb58ad5cb57ed66b582c86a77674892922007d71cb8685177053312283e10ce028f079813d02507392d61a787fffb226d63b592d67b5aad68b5a6d6bb5b6d6cb5c2d71b5cad73b5bad75b5d2d76b5ead6fb5ded78fffec98733aa02b5e6d7bb5f2d7eb602d82b60ed81b616d7db612d86b626d87b62ed8cb622d8db63ed8eb62ad90b64ed92b646d9ab652c99a83a771932e2297e25ce5690579d53e52553ec4d0d29a47c5148427dfffea0fb65ed96b662d9bb26ad95b672d9fb676d9eb686da3b682da2b692da5b69eda6b6a6daab6a2dacb6bedadb26ffffb6ba9deb6c2db2b6aedb1b6d6db6b6d2db9b6dedb8b6f2dbab6eedbdb6fadc0b6fedc3b716dc1b71adc2b712dc7b726dc8b72ec9da836776933a22d7e31ce869117a053f12583ed0d1029b07c8149028092e3fffb732dca88c2dceb73edd0b74edd1b74add4b75add9b76edd5b776dd7b77addab772dd8b77ede0b786de2fffe22f92fade4b796de3b7a2de6b7a6deab7aededb7b2deeb7bedf0b7c6df9b7d6df2b7cedf4b7dadfab7dedf8b7f6dfcb7eedfeb7feca3a842784934223c7e61cf469417ac54212643f00d1c29e07d414c028cfffee03a6e6e00b816e02b81ee04b822e06b82ae0bb826e0eb846e0cb83ee0db842e12b856e13b85ee16b852e1da846e18b86ae1cb867fffb87ae23b886e1fb882e22b892e25b89ee28b89ae2eb8a6e2ab8bee2cb8c2e2bb8c6e2db8dae37b8cae34b8cec5ea6ea71491ca1ce7ca9c86678973e52691f63d48cae2828766130821efffee389dba72db8eee39b8eae3db8f2e3eb902e3fa73ee41b90ee42b916e46b912e49b91ee4ab922e4db932e51fffe774b94a9df9caee53b92ee4eb942e55b962e57b966e54b95ae5db96ee5ab986e5eb972e5fb98ee60b996e62b992e66b99ee6bb9aaca4a84a773933e22b7e1dce368fd79b53dd2533ebcd0b299c7c3147c27bb9a3fffb9b2e6db9bee71b9cee6eb9cae70b9d6e7bb9dee76b9d2e78b9f2e7fb9e6e7db9fae7aba06e82ba02e84fffee86ba1ee88ba16e8cba36e89ba2ae8bba3ae90ba46e92ba4ee95ba3ee97ba5ae98ba52e9aba6ee99ba72e9fba82ea1ba7aea3ba92ca0a84e777931a2317e35ce969157a153f52593ed4d1129b47c91494281a756c75ba8bfffba9aea7ba96ea9baa2eaabad6eadbab2eafbac2eabbabaeb2baeaeb1bad2eb6baceeb8baf6eb9baeec9fbaf29e0fffeebebb0aebfbb06ec0bb1aec7bb2aec3bb22ec5bb12ec9bb2eed2bb36ed6bb4ef88bb56f8abe26f8bbe36f8cbb52c76a74e72f922e1e77d0dc9f67ed75752cd20f3daccc7288c77f136c237bb5eedafffecb0be46f8fbe42f94be3af92be56f96be4ef97be62f9abe66f9bbe72f9dbe8efa4be96fa2be9afa7fffefaab27aed8bb66fabbea2fa9beb2faebec2fb2bed2fadbec6fbcbecefafbef6fb5befefb7bedafbebf02fc2bf06fc3bf12fc5bb6eca2a852783937e23b7e5dcf3693d7ab541d2633efcd1b29dc7d314bc28bfffecb2bf1eedcbb76fc6bf22fcbbf26fcebf2afccbf3efcdbf42fd1bf5afd9bf6afdbbf72fd8bf76fd7bf7afe0fffecb3bf7eedebb82fe1bf92fe2bf9efe3bfa2fe6bfa6fe5bfaeff0bfcafeabfc6ff6bff2ff4bfceffdbfeeff7bfd6ff8bfeaff9bb8acb6a85678993462417e75cf969557b154352693f14d2129f47d914d4291fffe75cbb86ffebfff002c003003c013001c047005c02b00cc03700ec03f00bc043012c04f014c06f018c05b015c073019fffeeec9cc701ac077017c07b01fc093029c0b3027c0a3025c0c7026c0ab02bc0b702ec0bf032c0cf030c0d7034c0db037bb8eca7a80e76092ee2187dd1cd068b178853912403e70cf829507b01430268934ffff9dd6ee5c0e3040c0e703ec107044c10f03fc10b045c11f046c12704ec13304ac12f04fc123050c14b058c137fffc14705b9236716bb7f053c177059c16b05ec17305fc187064c183062c15303ac083006bfb2fd2bee2f9ec18f065c19b069bbc2cb4a85a778934a2327e39cea69197a253f925a3ed8d1229b87ca1498282bb9bfffbbbf068c1b3067b21f06ac1af06dc1cf06ec1d3076c1d7079c1cb07ac1df07bc1f3078c1f707ed41707fb32eeeec207fffbbc7080c213082c217083c223086c23308ec21f092c23f08dc247096c243093c257098c25f094c26b099c27709bbbcec88a792746928a1fe7d69cb6684976e53292263e08cde28e879613c824effff09ca85f09eb2c709fc29b0a2c2870aac29f0abc2830a9c2b30a8c2bf0aec2b70b0c2e70b1c2d30b2c2cf0b6fffecb7a8130b5c2e30b7c3070bbc2eb0c0c30f0c2c31b0c8c3170c7c3130c9c3330cbc32b0cec3430d1c34b0cfc34f0cdc3570d4bbb6cb8a86277993622347e41cec69217a4540125c3ee0d1429c07cc14a0284bbd30d6ffff0dcc36b0ddc3870dbc37b0e0c37f0e2c38f0e9c39b0ebc3b70e4c3ab0eed4130e7c3bf4d1c3b34d2c3c30e5ffff0f4bc1b0f6c3a30f9c3df0fbc3d70f8c3f3102c3eb0fdc3fb100d423103c3ff4d0d41b509c8b74d4c43f4d5c413101bc26ca8a81e76392f221b7dddcd368bd78b539d2433e7ccfb295c7b3143c26bffff10ec44b110c447114c44f117c45b119c457118c8b322fc46b230c8bb231c8cb246d3bf4eec9234ecd3af4eaffff11ec8cf235c8db11bc8df234c8e7238c8eb23bc8f7240c8f327bc8fb522d42f241c91f51fd487507c9274d3c90b4edc9f711fbbe2cb5a866785938223d7e65cf569457ad54252653f04d1d29e47d514c428dfffe77cc476f07c483129c93724ac4b324cc48b24bc93b24fc94f251c94b254c943260c997264c98f262c987269fffe77abc2311cc487106c4ab128c957257c96325ac99f256c97325bc9a327ac9fb26ac99b283c9f326dc9bb26bc9bf53cca0312bbc32cbca876782937a23a7e59cf269397aa54192623ef8d1a29d87d214b828a92fec79a81bfffbb3b109bc2b12fbc3726cc4b7105c9c3271c9d3275c9db27fca07282ca13272ca1f285ca2b2869386a1bfffeef6b1d30bcc4c2f0ebc2f132c7e7288ca27290ca3f28bca5728eca5328cca63296ca5f299ca6f29cca6b520ca87144bc42ca5a80675d92e62157dc5ccd68a5785538523d3e64cf529447ad1424265bb9eef5ffff10ac4bb108c41f134c4db131c4df133c50f138c517146c51f142c527148c52f14ac53714cc53b152c53f151c557154bc3ffffbba715ec54313ac48f10bc3c70d7c2f70a3c22706fc15703bc087007bfb6fd3bee6f9fca77538ca7f158bbcac5fa6ee71791ce1cf7cadc87678d73f526d1f73d4ccaf282c767130c21fbc4f2a0ca8bfffca7b2a3caa72a4ca9b2a8ca972aacabf2aecac32b7cac72b2d35f2b6d48f53ad497554d4ef51efffef11cad72b3cad32b8caeb2b9caef2becaf32bdcb032c4caff2c2cbf3539d54b2c3cb2353ed49350ad3c34d6cb2b555cb2f162bc4accaa8a2786938a23e7e69cf669497ae54292663f08d1e29e87d614c828efffe72ec49713ec4f713cc4ef159c4e715dc573157c4d7160c58f15fc587166c59f164c5a7165c5a316bc5e316cc5db16ac5df179fffe718c5ff16ec56b13fc49310cc3cb0d8c2fb0a4c22b070c15b03cc08b008bfbafd4beeafa0cb27556cb3317abc52c7aa75a732923a1ea7d19ca267f975a52d92123db8cca2898782137823afffec8aa796f15bc5b156cb3f2cdcb3b2d0cb472d3cb4b2d4cb732e3cb8b316d55f553d4f7558d61b588d61f589a89eccdbc5ffffc5eeef7cb5b2d5cb632d7cb6b2d9cba72ddcb97300cb9b5a0d62b2e4d567541d49f50dd3cf4d9cbf75a2cc0717dbc6ec8ea78a747928e1ff7d6dcb7684d76f532d2273e0ccdf28ec79713cc24fffff180b2e72e8cbab2eeb2eb2e7cbb32edcbaf2f2cbbf2f0cbc72f3cbff302cbdb306cbd3303cc1f318cc6b317fffecbdb29b17ecbdf30ccbfb304cc17309cc2b30bcc2330dcc4730ecc67310cbe32e0cb1b2acca4b278c97b244cc6f58bcc7317cbc62cbba89a787938e23f7e6dcf7694d7af542d2673f0cd1f29ec7d714cc28ffffecc0a86aecfbc83126bbe716fc503312c54f314cc7731ecc872facc9b31fcc97323cc8b320cc93327ddd732bfffea20b286efabcef182c606eccc60f32ac613328ccbb32cccc3332ccd7333ccd3336ccdf331cce3339cceb33ede3b58fccf31aabc8accfa8a678a939a2427e79cfa69597b2543926a3f18d2229f87da14d8292fffecbec617186bcf733dc62733fccef342cd07340cd13346cd2355bd5d7345d3c756dd5c7570d5bf56ede3f56cbc8ffffc61ec8bc6b334ac62b34dcd2f34fce0734ccd3b351d6374dacd9f572d6334f4d57353fd4a350eddd3779de4f576cd4b1abbcf2cbfa87277e935a2367e49cee69297a6540925e3ee8d1629c87ce14a8286b2429eac5c2ed0bbef350cd57353ffff354c5cb356cd5f358cd6735bcd6b35ccd7f360de4335ecf3f7aacd8b36ba8aecccc6b7fffc622efccd96f3acd9336ecd9b368cdab36fcda7371d36336ccdd336ddf0f372dddb370de47777dea75a1cdcf1c5bc86c8ca79a74592861fd7d65cb5684576d53252253e04cdd28e479513c424dffff378cdfb376ce0337fce0f382ce17384ce1f388d50b5a7d68f5a5d6935eed69b5efd7c35f1deb77c4df1f7f6ce27fffce1b38bce6338acf9f574d3cb50cd5035bbd56b526d7cf58ed6a3608d7575f4dfdf63ddf177a8de4b778e04768bce7b1aebcfacc2a87a77b93562337e3dceb691d7a353fd25b3edcd1329bc7cb149c283ffff171bca31b0bc931afc6cf18db23738ccb7b38dce4b390ce3f394ce6739ace6f3b3dfef7abdfe77f8dfeb813b33af3fbd53fffc6c7173c6cb213c6d338ece7339fd8273a0ce773a1d6eb63cd7533a2dff360edf0b7acde5377ae04368aced31c4bca6c8fa7ae74a929a2027d79cba6859772533922a3e18ce228f879a13d8252bd06f57cf331b6c6e73d0ffff3d2cf375a9d7d73ced6ab60bd83f5f2d8fb60ad8ff830e0577c6e0ab82ce0af8c6fffef42c7f2f2cc7233a3ce9b3a5d36f529cf534f5d43f5f8d7e755dd6435abe04b573dff7543df277afde5777be053644cfa71c6bd62cd2a8b678b939e2437e7dcfb695d7b3543d26b3f1cd2329fc7db14dc293a87eefefffe4d7c62f1cabc033b2c71f375ce933b6cee33d1cf4f3bccf573d6df8f7aedf877e0df7f7c8df777dcfffe4dabd029e8bd573bdc72f1fdc77f3accf633d7e0bb37acfa3402d377593e0cf817dfff4f7df2f7b1de5f77ddf7b641d1ab1ccbc96cd0a8aa78893922407e71cf869517b054312683f10d2029f07d814d0290bd0f1b5c7371debbff37cc7273a7ffff3a8ce5b41ccebb3bad0133aadf973eae0b782fe127848e05b846e117844fffeefdbd1f1cfc6ef3a9d00316dc783403ced741de11f451d75f5bdd837640e0cb818dffb7e2df2b7b0de5b77ce12b647d1af1e3bd16cd6a8be78e93962467e89cfe69697b6544926e3f28d262a087de14e8296bcb7fffa79ef1ac757518cde73bbcedf41ad44f41bd447510d6475c4d70f5c2d7075c0d6ff5bed9cf5bcd95f670bcbaf56fffe9e9c6e33dbcf033eccf733d9cf9b64ad00760cd7df41fd3735aed65357ad583546d4b3512d3e34dee12f5c8d13b1e1bd26ca9a81676192f62167dd5cd168b578953952413e74cf929547b11434269b307fffc632f27bd67407d0173ebc63b393d03f545cfb74e4d3db4dfe06784ce13787ee1f787ce1ef87ae1e7878fffecc4c78af26c792f02ceb740acfbb420d01b435e31f544d5334fed66b84fe0d781be0077e4df377b3de6777fe20f642d13f1fabd72cd9a8b279193b62497e95d0169757b954552713f34d292a147e114f4299ffff1d2d8431d0bc074f9d5df611d917616d91b5f6d95b65adf9f658e2038b4e2cf87fe2c78b0e2bf8aee2b78acbc131f8c853fffd4af579d51f5add57f595d75b643e327612d7ef881d71f84ee0d381ae0037e6df337b2de6377ee2d7659d1a31cebcbec93a7be74b929e2037d7dcbb685d773533d22b3e1cce328fc79b13dc253ffff1a8c69f1a6c6971a4c68f1a2c6871a0c67f19ec67719cc66f19ac667198c65f196c657194c64f192c647190c7ff1fbc7a31d1c6dffffc63f174c56f141c49f10dc3cf0d9c2ff0a5c22f071c15f03dc08f009bfbefd5beeefa1e2cb68dd0db1a9bc0ec61a6f671991d61d17cb5c89679574152751f93d54cb128347691314221bcaffffc75a9ecc7533e1d157408d14b40cd4ab52dd15b532e1a7868e19f866e197864e18f862e187860e17f85ea8baee4c79bfffc7fb3b0cfcb40ed07b438d143649e3238b9d767885d9c7851e0df81de00f7e9df3f7b5de6f781e1af68cd1a71d3bcc6c94a7c274c92a22047d81cbc6861774534122c3e20ce4290079c13e0254c79f3da886b3b9cf8b3e0ffff3decf773efcfc33f3d09f426d097424d08f409d087422d0e746cd0df484d20f482ffff200886746dd14f43bd0a740bcfdb3dfcefb3abce47377cd77343cca730fcbd72dbcb072a7ca37273c96723fe32b672d21b215bd6ecd4a8c278c93a22447e81cfc69617b4544126c3f20d242a007dc14e0294fffef5ab30f3f4c80f5b4cfd73f1cfdf3f8d6bf65dd857592d84f65ed973692d97f690d96f68eda3f6c0daff6befffecc6bd1b3c2c6eb43ad0b7413d7f3676d987648cfeb614d7eb5dad71b5acd65b578d57b548d4bb514d3eb4e0e337691d153216bd76cd5a8c678d93a62457e85cfd69657b5544526d3f24d252a047dd14e4295c8073bfffff3c1cf1f3c6cf173c3cffb42ad0af428d0fb42ed0b345bd29743cd28f4a2d2874a0d27f49ed27749cffff205d21746ed16343dd0bf412cfef3e3cf133afce5737bcd87347ccb7313cbe72dfcb172abca47277c977243e32f6c1d29f21bbd82cd7a8ce78f93ae2477e8dcff696d7b7544d26f3f2cd272a0c7df14ec297fffea32da631e5d983694db0f6c2db176c4db1b6c7e27f6c8e277882e26f89ae267898e25f896e257894e24f892fffea22c7a7617d58757bd7275b0da5b64bd98f675e3338b8d7f7884e1ab850e0c781ce00b7e8df3b7b4de6b780e2736cad0d3212bd12cd1a8d679393be24b7e9dd03697d7bb545d2733f3cd2b2a1c7e314fc29bffff3cacf273c8cf933f9d0cb446d1073fcd0c3442d10f440d0ff472d037470d1bf488d21f4bad2e74b8d2df4b6ffff4a4d227474d16b444d0c7414cff73e5cf2f3b1ce5f37dcd8f349ccbf315cbef2e1cb1f2adca4f279c97f245e0db664d2ef217bd22cd8a8d279093aa2487e91d0069717b854512703f30d282a107e014f0298a8def5ec6f3fffc6fb445bd2f3ffd16745cd58b566e33f8ece2df8eae3a78e8e3478e6e3978e4e38f8e2e3878e0ffff202bd329eebc67473d1771dad2a35d8d22b674e3438bee27b88ae1c3856e0f3822e0237eedf537bade83786e3af6cdd2fb21abd7ecdaa8da79293b224a7e99d0269797ba54592723f38d2a2a187e214f829afffecdbc5d7416c873415bd878d2d047410d5f3580e33b8ede4178b6e3cb902e39f900e3ff8fee3f78fce3ef8faffff207b2aaf2ad2af477d0cf1edd9df5dbd2338efe3578bbe287887e1b7853e0e781fe0177ebdf477b7de77783e407697d2f7219bd8acdca8e279493ba24c7ea1d0469817bc54612743f40d2c2a207e4150029cffff21ed717678d98b67ad9ff8d8d9e767de4f767ee34f903e41b904e4df936e4d7934e4cf932e4c7930e4bf92effff204d9435dcd73b665db27602da6761ce4238eee3538bae283886e1b3852e0e381ee0137eadf437b6de73782e4e767bd2f3218bcc2cdda8e679593c624d7ea5d0569857bd54652753f44d2d2a247e5150429dffff1c2c6f7419d15f636d11f460d17b5cad8c7630d8bf62ed8b762cd8af62ad8a7628d89f626d897624d88f622c8774aac7b3476ffff448db3b48dda5767cd99b64cd307618d7fb5dfd72f5b1d65f57dd58f549d4bf515d3ef4e1e4eb632d18b1bfbc72c78a75273092321e87d11ca067f175852d12103db0cc828907801370238ffff1eab2af1f1c7bf5e8d05f48bd7975e4d78f5e2d7875e0dabf5ded7776acdaaf6aadaa76a8da9f6a6da976a4b34f206ffff1d7c7034bfdb2f471da4f680d99f64dd8cf619d7ff5ead7435b6d673582d5a354ed4d351ad4034e6e4276add23b1ebbd2acafa82e767930e21f7dedcd768cd78f53ad2473e8ccff296c7b7144c26fffff220c87f46493c3449d30b8a4d8134c3e433970e41f93be5b7938e5af96ae5a7968e59f966e597964e58f962fffe4d4c7c31dcd29b44ad1eb48fe50369ee43b8f4e36b8c0e29b88ce1cb858e0fb824e02b7f0df5b7bcde8b788e5b36aed313221bd8ecdfa8ee79793ce24f7eadd07698d7bf546d2773f4cd2f2a2c7e7150c29fd17ef32ffff61ed30366ad31b4c5da0769adacf6b2dac769bdb8f6d2db876e0db7f6dedb776dcdb6f6dadb676d8ffff4a9bd37475d19744bdb336b0da73682d9a364ed8d361ad8035e6d7335b2d66357ed59354ad4c3516d3f34e2e5bb6e4d31f223bccece1a8f679993d62517eb5d0969957c154752793f54d312a347e915142a1bd3bfffc7bb1f2d13793cd18f96fd94b478e62f98ae627988e61f986e617984e60f982e607980e5ff97ee5f797cc88af66ffff20bd2bb44ce5d347be5076e6e4378f3e3678bfe29788be1c7857e0f7823e0277efdf577bbde87787e63b6b4d2431f4bd42caca822764930221c7de1cd468c178c53a12443e80cfc29607b4144026cfffeeeac7df491d25b95ce56f95ad9b3418e55f956e557954e54f952e547950e53f94ee53794ce52f94ae527948fffef65c82347fd2b398ce5cb492e4fb6b5e42b8f0e35b8bce28b888e1bb854e0eb820e01b7ecdf4b7b8de7b784e5636e2d333228bba2ce0a8f279893d22507eb1d0869917c054712783f50d302a307e815102a0fffef36d1e7461c763942e63f971d8e3990e6979a4e68f9a2e6879a0e67f99ee67799ce66f99ae667998e65f996d32720cbd3ffffd2bf992e5d795ee513684e4438f6e3738c2e2a388ee1d385ae103826e0337f2df637bede9378ae69b6e5d1fb1dbbcdec92a7c674d92a62057d85cbd6865775534522d3e24ce5290479d13e4255fffef1ec7076bab1df6b8d19b6b6db3f702dc07700dbff6fedbf76fcdbef6fadbe76f8dbdf6f6dbd76f4dbcf6f2c896f67d256c95ffff6ebdb476b7da77683d9a764fd8d761bd8075e7d7375b3d66757fd59754bd4c7517d3f74e3e6a7705d19f1c3bc76c7ba75e733923e1eb7d1dca367fd75b52dd2133dbcccb289c783137c23bffff224d3236a0c89f6e7ddb776cdc0f76adda7768dd9f766dd97764dd8f762dd87760dd7f75edd7775cdd6f75affff20ad2531dddc136eadb436bdda8f686d9bf655d8ef621d81f5edd74f5b9d67f585d5af551d4df51dd40f4e9e6a376ed32b226bcd2cdea8ea79693ca24e7ea9d0669897be54692763f48d2e2a287e6150829effff6e8db5392adbb3928e49f926dba7924e48f922e487920e47f91ee47791ce46f91ae467918e45f916e457914ddc3fffdb5f70be69f98de5cf959e4ff689e42f8f1e35f8bde28f889e1bf855e0ef821e01f7eddf4f7b9de7f785e4976eed2b7209bdaacc7a88e77f936e2377e4dcef692d7a7540d25f3eecd1729cc7cf14ac287d20720ed2c39acffff976e70f9c2e6ab9c0e6ff9bee6f79bce6ef9bae6e79b8e6df9b6e6d79b4e6cf9b2e6c79b0d32ffffc7cf47ce6af991e5df95de50f929e43f8f5e36f8c1e29f88de1cf859e0ff825e02f7f1df5f7bdde8f789e713706d2c720dbd92cc5a88677d93662357e45ced69257a5540525d3ee4d1529c47cd14a4285dcfffffd263708d24f73adce7738dcdf736dcd7734dccf732dcc7730dcbf72edcb772cdcaf72adca7728dc9f726ddaf4b3ffff480dc276efdb576bbda87687d9b7653d8e761fd8175ebd7475b7d677583d5a754fd4d751bd4074e7e70773dd25f1f5bd46cada826765930621d7de5cd568c578d53a52453e84cfd29647b5144426dfffef68be16f84be0ef82be06f80bdfef7ebdf6f7cbdeef7abde6f78bddef76bdd6f74bdcef72bdc6f70bdbef6efffef6bbd4ef39bc7ef05bbaeed1badee9dba0ee69b93ee35b86ee01b79edcdb6ced99b5fed65b52ed31b45ecfde5e3773d33f229be1ece3a8fe79b93de2537ebdd0b699d7c3547d27b3f5cd332a3c7eb151c2a3dbc7fffdd5f756bda7754dd4f752dd47750dd3f74edd3774cdd2f74add27748dd1f746dd17744dd0f742dd07740ddc7fffdcf2f38dc2b6f0db5b6bcda8b688d9bb654d8eb620d81b5ecd74b5b8d67b584d5ab550d4db51cd40b4e8e71b758d2cb20fbdb2cc8a89278093722387e51cf069317a854112603ef0d1829d07d014b0288d26ffffd2679e0e77f9dee7779dce76f9dae7679d8e75f9d6e7579d4e74f9d2e7479d0e73f9cee7379cce72f9cad3374b4ffff9c7e6b7993e5e795fe51792be4478f7e3778c3e2a788fe1d785be107827e0377f3df677bfde9778be78773ed26b1f6bd4acaea82a766930a21e7de9cd668c978e53a92463e88cfe29687b6144826ec8affffe857a14e84fa12e847a10e83fa0ee837a0ce82fa0ae827a08e81fa06e817a04e80fa02e807a00e7ff9feffff210e78b9c8e6bb994e5eb960e51b92ce44b8f8e37b8c4e2ab890e1db85ce10b828e03b7f4df6b7c0de9b78ce85b772d33b22abe1ace2a8fa79a93da2527eb9d0a69997c2547927a3f58d322a387ea15182a2dc97724dc8f722ffff720dc7f71edc7771cdc6f71adc67718dc5f716dc57714dc4f712dc47710dc3f70edc3770cddbf755dceffffdc1f6eddb4f6b9da7f685d9af651d8df61dd80f5e9d73f5b5d66f581d59f54dd4cf519d3ff4e5e717721d1f71d9bcd6c91a7b674992962017d75cb9685577153352293e14ce128f479913d4251ffff9fce7ef9fae7e79f8e7df9f6e7d79f4e7cf9f2e7c79f0e7bf9eee7b79ece7af9eae7a79e8e79f9e6e7979e4e85ffffe78f9c9e6bf995e5ef961e51f92de44f8f9e37f8c5e2af891e1df85de10f829e03f7f5df6f7c1de9f78de7f7759d2d7211bdb6cc9a89678193762397e55cf169357a954152613ef4d1929d47d114b4289
open Friedland.Binary.PivotSteps
def mask := geometric 14872 15318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n119 := eval% (catRows 14872 (row 22 26 26 P) 119 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n119eq : catRows 14872 (row 22 26 26 P) 119 0 = block0n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block119n120 := eval% (catRows 14872 (row 22 26 26 P) 120 119)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block119n120eq : catRows 14872 (row 22 26 26 P) 120 119 = block119n120 := by decide +kernel
def block0n239 := block0n119 + (block119n120 <<< 1769768)
theorem block0n239eq : catRows 14872 (row 22 26 26 P) 239 0 = block0n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 0 block0n119 block119n120 block0n119eq block119n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block239n119 := eval% (catRows 14872 (row 22 26 26 P) 119 239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block239n119eq : catRows 14872 (row 22 26 26 P) 119 239 = block239n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block358n120 := eval% (catRows 14872 (row 22 26 26 P) 120 358)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block358n120eq : catRows 14872 (row 22 26 26 P) 120 358 = block358n120 := by decide +kernel
def block239n239 := block239n119 + (block358n120 <<< 1769768)
theorem block239n239eq : catRows 14872 (row 22 26 26 P) 239 239 = block239n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 239 block239n119 block358n120 block239n119eq block358n120eq
def block0n478 := block0n239 + (block239n239 <<< 3554408)
theorem block0n478eq : catRows 14872 (row 22 26 26 P) 478 0 = block0n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 0 block0n239 block239n239 block0n239eq block239n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block478n119 := eval% (catRows 14872 (row 22 26 26 P) 119 478)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block478n119eq : catRows 14872 (row 22 26 26 P) 119 478 = block478n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block597n120 := eval% (catRows 14872 (row 22 26 26 P) 120 597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block597n120eq : catRows 14872 (row 22 26 26 P) 120 597 = block597n120 := by decide +kernel
def block478n239 := block478n119 + (block597n120 <<< 1769768)
theorem block478n239eq : catRows 14872 (row 22 26 26 P) 239 478 = block478n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 478 block478n119 block597n120 block478n119eq block597n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block717n120 := eval% (catRows 14872 (row 22 26 26 P) 120 717)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block717n120eq : catRows 14872 (row 22 26 26 P) 120 717 = block717n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block837n120 := eval% (catRows 14872 (row 22 26 26 P) 120 837)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block837n120eq : catRows 14872 (row 22 26 26 P) 120 837 = block837n120 := by decide +kernel
def block717n240 := block717n120 + (block837n120 <<< 1784640)
theorem block717n240eq : catRows 14872 (row 22 26 26 P) 240 717 = block717n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 717 block717n120 block837n120 block717n120eq block837n120eq
def block478n479 := block478n239 + (block717n240 <<< 3554408)
theorem block478n479eq : catRows 14872 (row 22 26 26 P) 479 478 = block478n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 478 block478n239 block717n240 block478n239eq block717n240eq
def block0n957 := block0n478 + (block478n479 <<< 7108816)
theorem block0n957eq : catRows 14872 (row 22 26 26 P) 957 0 = block0n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 0 block0n478 block478n479 block0n478eq block478n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block957n119 := eval% (catRows 14872 (row 22 26 26 P) 119 957)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block957n119eq : catRows 14872 (row 22 26 26 P) 119 957 = block957n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1076n120 := eval% (catRows 14872 (row 22 26 26 P) 120 1076)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1076n120eq : catRows 14872 (row 22 26 26 P) 120 1076 = block1076n120 := by decide +kernel
def block957n239 := block957n119 + (block1076n120 <<< 1769768)
theorem block957n239eq : catRows 14872 (row 22 26 26 P) 239 957 = block957n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 957 block957n119 block1076n120 block957n119eq block1076n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1196n119 := eval% (catRows 14872 (row 22 26 26 P) 119 1196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1196n119eq : catRows 14872 (row 22 26 26 P) 119 1196 = block1196n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1315n120 := eval% (catRows 14872 (row 22 26 26 P) 120 1315)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1315n120eq : catRows 14872 (row 22 26 26 P) 120 1315 = block1315n120 := by decide +kernel
def block1196n239 := block1196n119 + (block1315n120 <<< 1769768)
theorem block1196n239eq : catRows 14872 (row 22 26 26 P) 239 1196 = block1196n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 1196 block1196n119 block1315n120 block1196n119eq block1315n120eq
def block957n478 := block957n239 + (block1196n239 <<< 3554408)
theorem block957n478eq : catRows 14872 (row 22 26 26 P) 478 957 = block957n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 957 block957n239 block1196n239 block957n239eq block1196n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1435n119 := eval% (catRows 14872 (row 22 26 26 P) 119 1435)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1435n119eq : catRows 14872 (row 22 26 26 P) 119 1435 = block1435n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1554n120 := eval% (catRows 14872 (row 22 26 26 P) 120 1554)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1554n120eq : catRows 14872 (row 22 26 26 P) 120 1554 = block1554n120 := by decide +kernel
def block1435n239 := block1435n119 + (block1554n120 <<< 1769768)
theorem block1435n239eq : catRows 14872 (row 22 26 26 P) 239 1435 = block1435n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 1435 block1435n119 block1554n120 block1435n119eq block1554n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1674n120 := eval% (catRows 14872 (row 22 26 26 P) 120 1674)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1674n120eq : catRows 14872 (row 22 26 26 P) 120 1674 = block1674n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1794n120 := eval% (catRows 14872 (row 22 26 26 P) 120 1794)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1794n120eq : catRows 14872 (row 22 26 26 P) 120 1794 = block1794n120 := by decide +kernel
def block1674n240 := block1674n120 + (block1794n120 <<< 1784640)
theorem block1674n240eq : catRows 14872 (row 22 26 26 P) 240 1674 = block1674n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 1674 block1674n120 block1794n120 block1674n120eq block1794n120eq
def block1435n479 := block1435n239 + (block1674n240 <<< 3554408)
theorem block1435n479eq : catRows 14872 (row 22 26 26 P) 479 1435 = block1435n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 1435 block1435n239 block1674n240 block1435n239eq block1674n240eq
def block957n957 := block957n478 + (block1435n479 <<< 7108816)
theorem block957n957eq : catRows 14872 (row 22 26 26 P) 957 957 = block957n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 957 block957n478 block1435n479 block957n478eq block1435n479eq
def block0n1914 := block0n957 + (block957n957 <<< 14232504)
theorem block0n1914eq : catRows 14872 (row 22 26 26 P) 1914 0 = block0n1914 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 957 0 block0n957 block957n957 block0n957eq block957n957eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1914n119 := eval% (catRows 14872 (row 22 26 26 P) 119 1914)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1914n119eq : catRows 14872 (row 22 26 26 P) 119 1914 = block1914n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2033n120 := eval% (catRows 14872 (row 22 26 26 P) 120 2033)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2033n120eq : catRows 14872 (row 22 26 26 P) 120 2033 = block2033n120 := by decide +kernel
def block1914n239 := block1914n119 + (block2033n120 <<< 1769768)
theorem block1914n239eq : catRows 14872 (row 22 26 26 P) 239 1914 = block1914n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 1914 block1914n119 block2033n120 block1914n119eq block2033n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2153n119 := eval% (catRows 14872 (row 22 26 26 P) 119 2153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2153n119eq : catRows 14872 (row 22 26 26 P) 119 2153 = block2153n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2272n120 := eval% (catRows 14872 (row 22 26 26 P) 120 2272)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2272n120eq : catRows 14872 (row 22 26 26 P) 120 2272 = block2272n120 := by decide +kernel
def block2153n239 := block2153n119 + (block2272n120 <<< 1769768)
theorem block2153n239eq : catRows 14872 (row 22 26 26 P) 239 2153 = block2153n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 2153 block2153n119 block2272n120 block2153n119eq block2272n120eq
def block1914n478 := block1914n239 + (block2153n239 <<< 3554408)
theorem block1914n478eq : catRows 14872 (row 22 26 26 P) 478 1914 = block1914n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 1914 block1914n239 block2153n239 block1914n239eq block2153n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2392n119 := eval% (catRows 14872 (row 22 26 26 P) 119 2392)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2392n119eq : catRows 14872 (row 22 26 26 P) 119 2392 = block2392n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2511n120 := eval% (catRows 14872 (row 22 26 26 P) 120 2511)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2511n120eq : catRows 14872 (row 22 26 26 P) 120 2511 = block2511n120 := by decide +kernel
def block2392n239 := block2392n119 + (block2511n120 <<< 1769768)
theorem block2392n239eq : catRows 14872 (row 22 26 26 P) 239 2392 = block2392n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 2392 block2392n119 block2511n120 block2392n119eq block2511n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2631n120 := eval% (catRows 14872 (row 22 26 26 P) 120 2631)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2631n120eq : catRows 14872 (row 22 26 26 P) 120 2631 = block2631n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2751n120 := eval% (catRows 14872 (row 22 26 26 P) 120 2751)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2751n120eq : catRows 14872 (row 22 26 26 P) 120 2751 = block2751n120 := by decide +kernel
def block2631n240 := block2631n120 + (block2751n120 <<< 1784640)
theorem block2631n240eq : catRows 14872 (row 22 26 26 P) 240 2631 = block2631n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 2631 block2631n120 block2751n120 block2631n120eq block2751n120eq
def block2392n479 := block2392n239 + (block2631n240 <<< 3554408)
theorem block2392n479eq : catRows 14872 (row 22 26 26 P) 479 2392 = block2392n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 2392 block2392n239 block2631n240 block2392n239eq block2631n240eq
def block1914n957 := block1914n478 + (block2392n479 <<< 7108816)
theorem block1914n957eq : catRows 14872 (row 22 26 26 P) 957 1914 = block1914n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 1914 block1914n478 block2392n479 block1914n478eq block2392n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2871n119 := eval% (catRows 14872 (row 22 26 26 P) 119 2871)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2871n119eq : catRows 14872 (row 22 26 26 P) 119 2871 = block2871n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2990n120 := eval% (catRows 14872 (row 22 26 26 P) 120 2990)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2990n120eq : catRows 14872 (row 22 26 26 P) 120 2990 = block2990n120 := by decide +kernel
def block2871n239 := block2871n119 + (block2990n120 <<< 1769768)
theorem block2871n239eq : catRows 14872 (row 22 26 26 P) 239 2871 = block2871n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 2871 block2871n119 block2990n120 block2871n119eq block2990n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3110n120 := eval% (catRows 14872 (row 22 26 26 P) 120 3110)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3110n120eq : catRows 14872 (row 22 26 26 P) 120 3110 = block3110n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3230n120 := eval% (catRows 14872 (row 22 26 26 P) 120 3230)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3230n120eq : catRows 14872 (row 22 26 26 P) 120 3230 = block3230n120 := by decide +kernel
def block3110n240 := block3110n120 + (block3230n120 <<< 1784640)
theorem block3110n240eq : catRows 14872 (row 22 26 26 P) 240 3110 = block3110n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 3110 block3110n120 block3230n120 block3110n120eq block3230n120eq
def block2871n479 := block2871n239 + (block3110n240 <<< 3554408)
theorem block2871n479eq : catRows 14872 (row 22 26 26 P) 479 2871 = block2871n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 2871 block2871n239 block3110n240 block2871n239eq block3110n240eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3350n119 := eval% (catRows 14872 (row 22 26 26 P) 119 3350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3350n119eq : catRows 14872 (row 22 26 26 P) 119 3350 = block3350n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3469n120 := eval% (catRows 14872 (row 22 26 26 P) 120 3469)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3469n120eq : catRows 14872 (row 22 26 26 P) 120 3469 = block3469n120 := by decide +kernel
def block3350n239 := block3350n119 + (block3469n120 <<< 1769768)
theorem block3350n239eq : catRows 14872 (row 22 26 26 P) 239 3350 = block3350n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 3350 block3350n119 block3469n120 block3350n119eq block3469n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3589n120 := eval% (catRows 14872 (row 22 26 26 P) 120 3589)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3589n120eq : catRows 14872 (row 22 26 26 P) 120 3589 = block3589n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3709n120 := eval% (catRows 14872 (row 22 26 26 P) 120 3709)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3709n120eq : catRows 14872 (row 22 26 26 P) 120 3709 = block3709n120 := by decide +kernel
def block3589n240 := block3589n120 + (block3709n120 <<< 1784640)
theorem block3589n240eq : catRows 14872 (row 22 26 26 P) 240 3589 = block3589n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 3589 block3589n120 block3709n120 block3589n120eq block3709n120eq
def block3350n479 := block3350n239 + (block3589n240 <<< 3554408)
theorem block3350n479eq : catRows 14872 (row 22 26 26 P) 479 3350 = block3350n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 3350 block3350n239 block3589n240 block3350n239eq block3589n240eq
def block2871n958 := block2871n479 + (block3350n479 <<< 7123688)
theorem block2871n958eq : catRows 14872 (row 22 26 26 P) 958 2871 = block2871n958 :=
  PivotSteps.join 14872 (row 22 26 26 P) 479 479 2871 block2871n479 block3350n479 block2871n479eq block3350n479eq
def block1914n1915 := block1914n957 + (block2871n958 <<< 14232504)
theorem block1914n1915eq : catRows 14872 (row 22 26 26 P) 1915 1914 = block1914n1915 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 958 1914 block1914n957 block2871n958 block1914n957eq block2871n958eq
def block0n3829 := block0n1914 + (block1914n1915 <<< 28465008)
theorem block0n3829eq : catRows 14872 (row 22 26 26 P) 3829 0 = block0n3829 :=
  PivotSteps.join 14872 (row 22 26 26 P) 1914 1915 0 block0n1914 block1914n1915 block0n1914eq block1914n1915eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3829n119 := eval% (catRows 14872 (row 22 26 26 P) 119 3829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3829n119eq : catRows 14872 (row 22 26 26 P) 119 3829 = block3829n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3948n120 := eval% (catRows 14872 (row 22 26 26 P) 120 3948)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3948n120eq : catRows 14872 (row 22 26 26 P) 120 3948 = block3948n120 := by decide +kernel
def block3829n239 := block3829n119 + (block3948n120 <<< 1769768)
theorem block3829n239eq : catRows 14872 (row 22 26 26 P) 239 3829 = block3829n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 3829 block3829n119 block3948n120 block3829n119eq block3948n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4068n119 := eval% (catRows 14872 (row 22 26 26 P) 119 4068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4068n119eq : catRows 14872 (row 22 26 26 P) 119 4068 = block4068n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4187n120 := eval% (catRows 14872 (row 22 26 26 P) 120 4187)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4187n120eq : catRows 14872 (row 22 26 26 P) 120 4187 = block4187n120 := by decide +kernel
def block4068n239 := block4068n119 + (block4187n120 <<< 1769768)
theorem block4068n239eq : catRows 14872 (row 22 26 26 P) 239 4068 = block4068n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 4068 block4068n119 block4187n120 block4068n119eq block4187n120eq
def block3829n478 := block3829n239 + (block4068n239 <<< 3554408)
theorem block3829n478eq : catRows 14872 (row 22 26 26 P) 478 3829 = block3829n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 3829 block3829n239 block4068n239 block3829n239eq block4068n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4307n119 := eval% (catRows 14872 (row 22 26 26 P) 119 4307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4307n119eq : catRows 14872 (row 22 26 26 P) 119 4307 = block4307n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4426n120 := eval% (catRows 14872 (row 22 26 26 P) 120 4426)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4426n120eq : catRows 14872 (row 22 26 26 P) 120 4426 = block4426n120 := by decide +kernel
def block4307n239 := block4307n119 + (block4426n120 <<< 1769768)
theorem block4307n239eq : catRows 14872 (row 22 26 26 P) 239 4307 = block4307n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 4307 block4307n119 block4426n120 block4307n119eq block4426n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4546n120 := eval% (catRows 14872 (row 22 26 26 P) 120 4546)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4546n120eq : catRows 14872 (row 22 26 26 P) 120 4546 = block4546n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4666n120 := eval% (catRows 14872 (row 22 26 26 P) 120 4666)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4666n120eq : catRows 14872 (row 22 26 26 P) 120 4666 = block4666n120 := by decide +kernel
def block4546n240 := block4546n120 + (block4666n120 <<< 1784640)
theorem block4546n240eq : catRows 14872 (row 22 26 26 P) 240 4546 = block4546n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 4546 block4546n120 block4666n120 block4546n120eq block4666n120eq
def block4307n479 := block4307n239 + (block4546n240 <<< 3554408)
theorem block4307n479eq : catRows 14872 (row 22 26 26 P) 479 4307 = block4307n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 4307 block4307n239 block4546n240 block4307n239eq block4546n240eq
def block3829n957 := block3829n478 + (block4307n479 <<< 7108816)
theorem block3829n957eq : catRows 14872 (row 22 26 26 P) 957 3829 = block3829n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 3829 block3829n478 block4307n479 block3829n478eq block4307n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4786n119 := eval% (catRows 14872 (row 22 26 26 P) 119 4786)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4786n119eq : catRows 14872 (row 22 26 26 P) 119 4786 = block4786n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4905n120 := eval% (catRows 14872 (row 22 26 26 P) 120 4905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4905n120eq : catRows 14872 (row 22 26 26 P) 120 4905 = block4905n120 := by decide +kernel
def block4786n239 := block4786n119 + (block4905n120 <<< 1769768)
theorem block4786n239eq : catRows 14872 (row 22 26 26 P) 239 4786 = block4786n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 4786 block4786n119 block4905n120 block4786n119eq block4905n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5025n120 := eval% (catRows 14872 (row 22 26 26 P) 120 5025)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5025n120eq : catRows 14872 (row 22 26 26 P) 120 5025 = block5025n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5145n120 := eval% (catRows 14872 (row 22 26 26 P) 120 5145)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5145n120eq : catRows 14872 (row 22 26 26 P) 120 5145 = block5145n120 := by decide +kernel
def block5025n240 := block5025n120 + (block5145n120 <<< 1784640)
theorem block5025n240eq : catRows 14872 (row 22 26 26 P) 240 5025 = block5025n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 5025 block5025n120 block5145n120 block5025n120eq block5145n120eq
def block4786n479 := block4786n239 + (block5025n240 <<< 3554408)
theorem block4786n479eq : catRows 14872 (row 22 26 26 P) 479 4786 = block4786n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 4786 block4786n239 block5025n240 block4786n239eq block5025n240eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5265n119 := eval% (catRows 14872 (row 22 26 26 P) 119 5265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5265n119eq : catRows 14872 (row 22 26 26 P) 119 5265 = block5265n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5384n120 := eval% (catRows 14872 (row 22 26 26 P) 120 5384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5384n120eq : catRows 14872 (row 22 26 26 P) 120 5384 = block5384n120 := by decide +kernel
def block5265n239 := block5265n119 + (block5384n120 <<< 1769768)
theorem block5265n239eq : catRows 14872 (row 22 26 26 P) 239 5265 = block5265n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 5265 block5265n119 block5384n120 block5265n119eq block5384n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5504n120 := eval% (catRows 14872 (row 22 26 26 P) 120 5504)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5504n120eq : catRows 14872 (row 22 26 26 P) 120 5504 = block5504n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5624n120 := eval% (catRows 14872 (row 22 26 26 P) 120 5624)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5624n120eq : catRows 14872 (row 22 26 26 P) 120 5624 = block5624n120 := by decide +kernel
def block5504n240 := block5504n120 + (block5624n120 <<< 1784640)
theorem block5504n240eq : catRows 14872 (row 22 26 26 P) 240 5504 = block5504n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 5504 block5504n120 block5624n120 block5504n120eq block5624n120eq
def block5265n479 := block5265n239 + (block5504n240 <<< 3554408)
theorem block5265n479eq : catRows 14872 (row 22 26 26 P) 479 5265 = block5265n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 5265 block5265n239 block5504n240 block5265n239eq block5504n240eq
def block4786n958 := block4786n479 + (block5265n479 <<< 7123688)
theorem block4786n958eq : catRows 14872 (row 22 26 26 P) 958 4786 = block4786n958 :=
  PivotSteps.join 14872 (row 22 26 26 P) 479 479 4786 block4786n479 block5265n479 block4786n479eq block5265n479eq
def block3829n1915 := block3829n957 + (block4786n958 <<< 14232504)
theorem block3829n1915eq : catRows 14872 (row 22 26 26 P) 1915 3829 = block3829n1915 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 958 3829 block3829n957 block4786n958 block3829n957eq block4786n958eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5744n119 := eval% (catRows 14872 (row 22 26 26 P) 119 5744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5744n119eq : catRows 14872 (row 22 26 26 P) 119 5744 = block5744n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5863n120 := eval% (catRows 14872 (row 22 26 26 P) 120 5863)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5863n120eq : catRows 14872 (row 22 26 26 P) 120 5863 = block5863n120 := by decide +kernel
def block5744n239 := block5744n119 + (block5863n120 <<< 1769768)
theorem block5744n239eq : catRows 14872 (row 22 26 26 P) 239 5744 = block5744n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 5744 block5744n119 block5863n120 block5744n119eq block5863n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5983n119 := eval% (catRows 14872 (row 22 26 26 P) 119 5983)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5983n119eq : catRows 14872 (row 22 26 26 P) 119 5983 = block5983n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6102n120 := eval% (catRows 14872 (row 22 26 26 P) 120 6102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6102n120eq : catRows 14872 (row 22 26 26 P) 120 6102 = block6102n120 := by decide +kernel
def block5983n239 := block5983n119 + (block6102n120 <<< 1769768)
theorem block5983n239eq : catRows 14872 (row 22 26 26 P) 239 5983 = block5983n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 5983 block5983n119 block6102n120 block5983n119eq block6102n120eq
def block5744n478 := block5744n239 + (block5983n239 <<< 3554408)
theorem block5744n478eq : catRows 14872 (row 22 26 26 P) 478 5744 = block5744n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 5744 block5744n239 block5983n239 block5744n239eq block5983n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6222n119 := eval% (catRows 14872 (row 22 26 26 P) 119 6222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6222n119eq : catRows 14872 (row 22 26 26 P) 119 6222 = block6222n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6341n120 := eval% (catRows 14872 (row 22 26 26 P) 120 6341)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6341n120eq : catRows 14872 (row 22 26 26 P) 120 6341 = block6341n120 := by decide +kernel
def block6222n239 := block6222n119 + (block6341n120 <<< 1769768)
theorem block6222n239eq : catRows 14872 (row 22 26 26 P) 239 6222 = block6222n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 6222 block6222n119 block6341n120 block6222n119eq block6341n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6461n120 := eval% (catRows 14872 (row 22 26 26 P) 120 6461)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6461n120eq : catRows 14872 (row 22 26 26 P) 120 6461 = block6461n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6581n120 := eval% (catRows 14872 (row 22 26 26 P) 120 6581)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6581n120eq : catRows 14872 (row 22 26 26 P) 120 6581 = block6581n120 := by decide +kernel
def block6461n240 := block6461n120 + (block6581n120 <<< 1784640)
theorem block6461n240eq : catRows 14872 (row 22 26 26 P) 240 6461 = block6461n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 6461 block6461n120 block6581n120 block6461n120eq block6581n120eq
def block6222n479 := block6222n239 + (block6461n240 <<< 3554408)
theorem block6222n479eq : catRows 14872 (row 22 26 26 P) 479 6222 = block6222n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 6222 block6222n239 block6461n240 block6222n239eq block6461n240eq
def block5744n957 := block5744n478 + (block6222n479 <<< 7108816)
theorem block5744n957eq : catRows 14872 (row 22 26 26 P) 957 5744 = block5744n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 5744 block5744n478 block6222n479 block5744n478eq block6222n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6701n119 := eval% (catRows 14872 (row 22 26 26 P) 119 6701)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6701n119eq : catRows 14872 (row 22 26 26 P) 119 6701 = block6701n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6820n120 := eval% (catRows 14872 (row 22 26 26 P) 120 6820)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6820n120eq : catRows 14872 (row 22 26 26 P) 120 6820 = block6820n120 := by decide +kernel
def block6701n239 := block6701n119 + (block6820n120 <<< 1769768)
theorem block6701n239eq : catRows 14872 (row 22 26 26 P) 239 6701 = block6701n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 6701 block6701n119 block6820n120 block6701n119eq block6820n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6940n120 := eval% (catRows 14872 (row 22 26 26 P) 120 6940)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6940n120eq : catRows 14872 (row 22 26 26 P) 120 6940 = block6940n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7060n120 := eval% (catRows 14872 (row 22 26 26 P) 120 7060)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7060n120eq : catRows 14872 (row 22 26 26 P) 120 7060 = block7060n120 := by decide +kernel
def block6940n240 := block6940n120 + (block7060n120 <<< 1784640)
theorem block6940n240eq : catRows 14872 (row 22 26 26 P) 240 6940 = block6940n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 6940 block6940n120 block7060n120 block6940n120eq block7060n120eq
def block6701n479 := block6701n239 + (block6940n240 <<< 3554408)
theorem block6701n479eq : catRows 14872 (row 22 26 26 P) 479 6701 = block6701n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 6701 block6701n239 block6940n240 block6701n239eq block6940n240eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7180n119 := eval% (catRows 14872 (row 22 26 26 P) 119 7180)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7180n119eq : catRows 14872 (row 22 26 26 P) 119 7180 = block7180n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7299n120 := eval% (catRows 14872 (row 22 26 26 P) 120 7299)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7299n120eq : catRows 14872 (row 22 26 26 P) 120 7299 = block7299n120 := by decide +kernel
def block7180n239 := block7180n119 + (block7299n120 <<< 1769768)
theorem block7180n239eq : catRows 14872 (row 22 26 26 P) 239 7180 = block7180n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 7180 block7180n119 block7299n120 block7180n119eq block7299n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7419n120 := eval% (catRows 14872 (row 22 26 26 P) 120 7419)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7419n120eq : catRows 14872 (row 22 26 26 P) 120 7419 = block7419n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7539n120 := eval% (catRows 14872 (row 22 26 26 P) 120 7539)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7539n120eq : catRows 14872 (row 22 26 26 P) 120 7539 = block7539n120 := by decide +kernel
def block7419n240 := block7419n120 + (block7539n120 <<< 1784640)
theorem block7419n240eq : catRows 14872 (row 22 26 26 P) 240 7419 = block7419n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 7419 block7419n120 block7539n120 block7419n120eq block7539n120eq
def block7180n479 := block7180n239 + (block7419n240 <<< 3554408)
theorem block7180n479eq : catRows 14872 (row 22 26 26 P) 479 7180 = block7180n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 7180 block7180n239 block7419n240 block7180n239eq block7419n240eq
def block6701n958 := block6701n479 + (block7180n479 <<< 7123688)
theorem block6701n958eq : catRows 14872 (row 22 26 26 P) 958 6701 = block6701n958 :=
  PivotSteps.join 14872 (row 22 26 26 P) 479 479 6701 block6701n479 block7180n479 block6701n479eq block7180n479eq
def block5744n1915 := block5744n957 + (block6701n958 <<< 14232504)
theorem block5744n1915eq : catRows 14872 (row 22 26 26 P) 1915 5744 = block5744n1915 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 958 5744 block5744n957 block6701n958 block5744n957eq block6701n958eq
def block3829n3830 := block3829n1915 + (block5744n1915 <<< 28479880)
theorem block3829n3830eq : catRows 14872 (row 22 26 26 P) 3830 3829 = block3829n3830 :=
  PivotSteps.join 14872 (row 22 26 26 P) 1915 1915 3829 block3829n1915 block5744n1915 block3829n1915eq block5744n1915eq
def block0n7659 := block0n3829 + (block3829n3830 <<< 56944888)
theorem block0n7659eq : catRows 14872 (row 22 26 26 P) 7659 0 = block0n7659 :=
  PivotSteps.join 14872 (row 22 26 26 P) 3829 3830 0 block0n3829 block3829n3830 block0n3829eq block3829n3830eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7659n119 := eval% (catRows 14872 (row 22 26 26 P) 119 7659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7659n119eq : catRows 14872 (row 22 26 26 P) 119 7659 = block7659n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7778n120 := eval% (catRows 14872 (row 22 26 26 P) 120 7778)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7778n120eq : catRows 14872 (row 22 26 26 P) 120 7778 = block7778n120 := by decide +kernel
def block7659n239 := block7659n119 + (block7778n120 <<< 1769768)
theorem block7659n239eq : catRows 14872 (row 22 26 26 P) 239 7659 = block7659n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 7659 block7659n119 block7778n120 block7659n119eq block7778n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7898n119 := eval% (catRows 14872 (row 22 26 26 P) 119 7898)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7898n119eq : catRows 14872 (row 22 26 26 P) 119 7898 = block7898n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8017n120 := eval% (catRows 14872 (row 22 26 26 P) 120 8017)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8017n120eq : catRows 14872 (row 22 26 26 P) 120 8017 = block8017n120 := by decide +kernel
def block7898n239 := block7898n119 + (block8017n120 <<< 1769768)
theorem block7898n239eq : catRows 14872 (row 22 26 26 P) 239 7898 = block7898n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 7898 block7898n119 block8017n120 block7898n119eq block8017n120eq
def block7659n478 := block7659n239 + (block7898n239 <<< 3554408)
theorem block7659n478eq : catRows 14872 (row 22 26 26 P) 478 7659 = block7659n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 7659 block7659n239 block7898n239 block7659n239eq block7898n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8137n119 := eval% (catRows 14872 (row 22 26 26 P) 119 8137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8137n119eq : catRows 14872 (row 22 26 26 P) 119 8137 = block8137n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8256n120 := eval% (catRows 14872 (row 22 26 26 P) 120 8256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8256n120eq : catRows 14872 (row 22 26 26 P) 120 8256 = block8256n120 := by decide +kernel
def block8137n239 := block8137n119 + (block8256n120 <<< 1769768)
theorem block8137n239eq : catRows 14872 (row 22 26 26 P) 239 8137 = block8137n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 8137 block8137n119 block8256n120 block8137n119eq block8256n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8376n120 := eval% (catRows 14872 (row 22 26 26 P) 120 8376)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8376n120eq : catRows 14872 (row 22 26 26 P) 120 8376 = block8376n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8496n120 := eval% (catRows 14872 (row 22 26 26 P) 120 8496)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8496n120eq : catRows 14872 (row 22 26 26 P) 120 8496 = block8496n120 := by decide +kernel
def block8376n240 := block8376n120 + (block8496n120 <<< 1784640)
theorem block8376n240eq : catRows 14872 (row 22 26 26 P) 240 8376 = block8376n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 8376 block8376n120 block8496n120 block8376n120eq block8496n120eq
def block8137n479 := block8137n239 + (block8376n240 <<< 3554408)
theorem block8137n479eq : catRows 14872 (row 22 26 26 P) 479 8137 = block8137n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 8137 block8137n239 block8376n240 block8137n239eq block8376n240eq
def block7659n957 := block7659n478 + (block8137n479 <<< 7108816)
theorem block7659n957eq : catRows 14872 (row 22 26 26 P) 957 7659 = block7659n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 7659 block7659n478 block8137n479 block7659n478eq block8137n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8616n119 := eval% (catRows 14872 (row 22 26 26 P) 119 8616)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8616n119eq : catRows 14872 (row 22 26 26 P) 119 8616 = block8616n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8735n120 := eval% (catRows 14872 (row 22 26 26 P) 120 8735)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8735n120eq : catRows 14872 (row 22 26 26 P) 120 8735 = block8735n120 := by decide +kernel
def block8616n239 := block8616n119 + (block8735n120 <<< 1769768)
theorem block8616n239eq : catRows 14872 (row 22 26 26 P) 239 8616 = block8616n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 8616 block8616n119 block8735n120 block8616n119eq block8735n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8855n119 := eval% (catRows 14872 (row 22 26 26 P) 119 8855)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8855n119eq : catRows 14872 (row 22 26 26 P) 119 8855 = block8855n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8974n120 := eval% (catRows 14872 (row 22 26 26 P) 120 8974)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8974n120eq : catRows 14872 (row 22 26 26 P) 120 8974 = block8974n120 := by decide +kernel
def block8855n239 := block8855n119 + (block8974n120 <<< 1769768)
theorem block8855n239eq : catRows 14872 (row 22 26 26 P) 239 8855 = block8855n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 8855 block8855n119 block8974n120 block8855n119eq block8974n120eq
def block8616n478 := block8616n239 + (block8855n239 <<< 3554408)
theorem block8616n478eq : catRows 14872 (row 22 26 26 P) 478 8616 = block8616n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 8616 block8616n239 block8855n239 block8616n239eq block8855n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9094n119 := eval% (catRows 14872 (row 22 26 26 P) 119 9094)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9094n119eq : catRows 14872 (row 22 26 26 P) 119 9094 = block9094n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9213n120 := eval% (catRows 14872 (row 22 26 26 P) 120 9213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9213n120eq : catRows 14872 (row 22 26 26 P) 120 9213 = block9213n120 := by decide +kernel
def block9094n239 := block9094n119 + (block9213n120 <<< 1769768)
theorem block9094n239eq : catRows 14872 (row 22 26 26 P) 239 9094 = block9094n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 9094 block9094n119 block9213n120 block9094n119eq block9213n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9333n120 := eval% (catRows 14872 (row 22 26 26 P) 120 9333)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9333n120eq : catRows 14872 (row 22 26 26 P) 120 9333 = block9333n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9453n120 := eval% (catRows 14872 (row 22 26 26 P) 120 9453)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9453n120eq : catRows 14872 (row 22 26 26 P) 120 9453 = block9453n120 := by decide +kernel
def block9333n240 := block9333n120 + (block9453n120 <<< 1784640)
theorem block9333n240eq : catRows 14872 (row 22 26 26 P) 240 9333 = block9333n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 9333 block9333n120 block9453n120 block9333n120eq block9453n120eq
def block9094n479 := block9094n239 + (block9333n240 <<< 3554408)
theorem block9094n479eq : catRows 14872 (row 22 26 26 P) 479 9094 = block9094n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 9094 block9094n239 block9333n240 block9094n239eq block9333n240eq
def block8616n957 := block8616n478 + (block9094n479 <<< 7108816)
theorem block8616n957eq : catRows 14872 (row 22 26 26 P) 957 8616 = block8616n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 8616 block8616n478 block9094n479 block8616n478eq block9094n479eq
def block7659n1914 := block7659n957 + (block8616n957 <<< 14232504)
theorem block7659n1914eq : catRows 14872 (row 22 26 26 P) 1914 7659 = block7659n1914 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 957 7659 block7659n957 block8616n957 block7659n957eq block8616n957eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9573n119 := eval% (catRows 14872 (row 22 26 26 P) 119 9573)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9573n119eq : catRows 14872 (row 22 26 26 P) 119 9573 = block9573n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9692n120 := eval% (catRows 14872 (row 22 26 26 P) 120 9692)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9692n120eq : catRows 14872 (row 22 26 26 P) 120 9692 = block9692n120 := by decide +kernel
def block9573n239 := block9573n119 + (block9692n120 <<< 1769768)
theorem block9573n239eq : catRows 14872 (row 22 26 26 P) 239 9573 = block9573n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 9573 block9573n119 block9692n120 block9573n119eq block9692n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9812n119 := eval% (catRows 14872 (row 22 26 26 P) 119 9812)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9812n119eq : catRows 14872 (row 22 26 26 P) 119 9812 = block9812n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9931n120 := eval% (catRows 14872 (row 22 26 26 P) 120 9931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9931n120eq : catRows 14872 (row 22 26 26 P) 120 9931 = block9931n120 := by decide +kernel
def block9812n239 := block9812n119 + (block9931n120 <<< 1769768)
theorem block9812n239eq : catRows 14872 (row 22 26 26 P) 239 9812 = block9812n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 9812 block9812n119 block9931n120 block9812n119eq block9931n120eq
def block9573n478 := block9573n239 + (block9812n239 <<< 3554408)
theorem block9573n478eq : catRows 14872 (row 22 26 26 P) 478 9573 = block9573n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 9573 block9573n239 block9812n239 block9573n239eq block9812n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10051n119 := eval% (catRows 14872 (row 22 26 26 P) 119 10051)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10051n119eq : catRows 14872 (row 22 26 26 P) 119 10051 = block10051n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10170n120 := eval% (catRows 14872 (row 22 26 26 P) 120 10170)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10170n120eq : catRows 14872 (row 22 26 26 P) 120 10170 = block10170n120 := by decide +kernel
def block10051n239 := block10051n119 + (block10170n120 <<< 1769768)
theorem block10051n239eq : catRows 14872 (row 22 26 26 P) 239 10051 = block10051n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 10051 block10051n119 block10170n120 block10051n119eq block10170n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10290n120 := eval% (catRows 14872 (row 22 26 26 P) 120 10290)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10290n120eq : catRows 14872 (row 22 26 26 P) 120 10290 = block10290n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10410n120 := eval% (catRows 14872 (row 22 26 26 P) 120 10410)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10410n120eq : catRows 14872 (row 22 26 26 P) 120 10410 = block10410n120 := by decide +kernel
def block10290n240 := block10290n120 + (block10410n120 <<< 1784640)
theorem block10290n240eq : catRows 14872 (row 22 26 26 P) 240 10290 = block10290n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 10290 block10290n120 block10410n120 block10290n120eq block10410n120eq
def block10051n479 := block10051n239 + (block10290n240 <<< 3554408)
theorem block10051n479eq : catRows 14872 (row 22 26 26 P) 479 10051 = block10051n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 10051 block10051n239 block10290n240 block10051n239eq block10290n240eq
def block9573n957 := block9573n478 + (block10051n479 <<< 7108816)
theorem block9573n957eq : catRows 14872 (row 22 26 26 P) 957 9573 = block9573n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 9573 block9573n478 block10051n479 block9573n478eq block10051n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10530n119 := eval% (catRows 14872 (row 22 26 26 P) 119 10530)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10530n119eq : catRows 14872 (row 22 26 26 P) 119 10530 = block10530n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10649n120 := eval% (catRows 14872 (row 22 26 26 P) 120 10649)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10649n120eq : catRows 14872 (row 22 26 26 P) 120 10649 = block10649n120 := by decide +kernel
def block10530n239 := block10530n119 + (block10649n120 <<< 1769768)
theorem block10530n239eq : catRows 14872 (row 22 26 26 P) 239 10530 = block10530n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 10530 block10530n119 block10649n120 block10530n119eq block10649n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10769n120 := eval% (catRows 14872 (row 22 26 26 P) 120 10769)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10769n120eq : catRows 14872 (row 22 26 26 P) 120 10769 = block10769n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10889n120 := eval% (catRows 14872 (row 22 26 26 P) 120 10889)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10889n120eq : catRows 14872 (row 22 26 26 P) 120 10889 = block10889n120 := by decide +kernel
def block10769n240 := block10769n120 + (block10889n120 <<< 1784640)
theorem block10769n240eq : catRows 14872 (row 22 26 26 P) 240 10769 = block10769n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 10769 block10769n120 block10889n120 block10769n120eq block10889n120eq
def block10530n479 := block10530n239 + (block10769n240 <<< 3554408)
theorem block10530n479eq : catRows 14872 (row 22 26 26 P) 479 10530 = block10530n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 10530 block10530n239 block10769n240 block10530n239eq block10769n240eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11009n119 := eval% (catRows 14872 (row 22 26 26 P) 119 11009)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11009n119eq : catRows 14872 (row 22 26 26 P) 119 11009 = block11009n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11128n120 := eval% (catRows 14872 (row 22 26 26 P) 120 11128)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11128n120eq : catRows 14872 (row 22 26 26 P) 120 11128 = block11128n120 := by decide +kernel
def block11009n239 := block11009n119 + (block11128n120 <<< 1769768)
theorem block11009n239eq : catRows 14872 (row 22 26 26 P) 239 11009 = block11009n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 11009 block11009n119 block11128n120 block11009n119eq block11128n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11248n120 := eval% (catRows 14872 (row 22 26 26 P) 120 11248)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11248n120eq : catRows 14872 (row 22 26 26 P) 120 11248 = block11248n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11368n120 := eval% (catRows 14872 (row 22 26 26 P) 120 11368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11368n120eq : catRows 14872 (row 22 26 26 P) 120 11368 = block11368n120 := by decide +kernel
def block11248n240 := block11248n120 + (block11368n120 <<< 1784640)
theorem block11248n240eq : catRows 14872 (row 22 26 26 P) 240 11248 = block11248n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 11248 block11248n120 block11368n120 block11248n120eq block11368n120eq
def block11009n479 := block11009n239 + (block11248n240 <<< 3554408)
theorem block11009n479eq : catRows 14872 (row 22 26 26 P) 479 11009 = block11009n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 11009 block11009n239 block11248n240 block11009n239eq block11248n240eq
def block10530n958 := block10530n479 + (block11009n479 <<< 7123688)
theorem block10530n958eq : catRows 14872 (row 22 26 26 P) 958 10530 = block10530n958 :=
  PivotSteps.join 14872 (row 22 26 26 P) 479 479 10530 block10530n479 block11009n479 block10530n479eq block11009n479eq
def block9573n1915 := block9573n957 + (block10530n958 <<< 14232504)
theorem block9573n1915eq : catRows 14872 (row 22 26 26 P) 1915 9573 = block9573n1915 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 958 9573 block9573n957 block10530n958 block9573n957eq block10530n958eq
def block7659n3829 := block7659n1914 + (block9573n1915 <<< 28465008)
theorem block7659n3829eq : catRows 14872 (row 22 26 26 P) 3829 7659 = block7659n3829 :=
  PivotSteps.join 14872 (row 22 26 26 P) 1914 1915 7659 block7659n1914 block9573n1915 block7659n1914eq block9573n1915eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11488n119 := eval% (catRows 14872 (row 22 26 26 P) 119 11488)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11488n119eq : catRows 14872 (row 22 26 26 P) 119 11488 = block11488n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11607n120 := eval% (catRows 14872 (row 22 26 26 P) 120 11607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11607n120eq : catRows 14872 (row 22 26 26 P) 120 11607 = block11607n120 := by decide +kernel
def block11488n239 := block11488n119 + (block11607n120 <<< 1769768)
theorem block11488n239eq : catRows 14872 (row 22 26 26 P) 239 11488 = block11488n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 11488 block11488n119 block11607n120 block11488n119eq block11607n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11727n119 := eval% (catRows 14872 (row 22 26 26 P) 119 11727)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11727n119eq : catRows 14872 (row 22 26 26 P) 119 11727 = block11727n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11846n120 := eval% (catRows 14872 (row 22 26 26 P) 120 11846)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11846n120eq : catRows 14872 (row 22 26 26 P) 120 11846 = block11846n120 := by decide +kernel
def block11727n239 := block11727n119 + (block11846n120 <<< 1769768)
theorem block11727n239eq : catRows 14872 (row 22 26 26 P) 239 11727 = block11727n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 11727 block11727n119 block11846n120 block11727n119eq block11846n120eq
def block11488n478 := block11488n239 + (block11727n239 <<< 3554408)
theorem block11488n478eq : catRows 14872 (row 22 26 26 P) 478 11488 = block11488n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 11488 block11488n239 block11727n239 block11488n239eq block11727n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11966n119 := eval% (catRows 14872 (row 22 26 26 P) 119 11966)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11966n119eq : catRows 14872 (row 22 26 26 P) 119 11966 = block11966n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12085n120 := eval% (catRows 14872 (row 22 26 26 P) 120 12085)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12085n120eq : catRows 14872 (row 22 26 26 P) 120 12085 = block12085n120 := by decide +kernel
def block11966n239 := block11966n119 + (block12085n120 <<< 1769768)
theorem block11966n239eq : catRows 14872 (row 22 26 26 P) 239 11966 = block11966n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 11966 block11966n119 block12085n120 block11966n119eq block12085n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12205n120 := eval% (catRows 14872 (row 22 26 26 P) 120 12205)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12205n120eq : catRows 14872 (row 22 26 26 P) 120 12205 = block12205n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12325n120 := eval% (catRows 14872 (row 22 26 26 P) 120 12325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12325n120eq : catRows 14872 (row 22 26 26 P) 120 12325 = block12325n120 := by decide +kernel
def block12205n240 := block12205n120 + (block12325n120 <<< 1784640)
theorem block12205n240eq : catRows 14872 (row 22 26 26 P) 240 12205 = block12205n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 12205 block12205n120 block12325n120 block12205n120eq block12325n120eq
def block11966n479 := block11966n239 + (block12205n240 <<< 3554408)
theorem block11966n479eq : catRows 14872 (row 22 26 26 P) 479 11966 = block11966n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 11966 block11966n239 block12205n240 block11966n239eq block12205n240eq
def block11488n957 := block11488n478 + (block11966n479 <<< 7108816)
theorem block11488n957eq : catRows 14872 (row 22 26 26 P) 957 11488 = block11488n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 11488 block11488n478 block11966n479 block11488n478eq block11966n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12445n119 := eval% (catRows 14872 (row 22 26 26 P) 119 12445)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12445n119eq : catRows 14872 (row 22 26 26 P) 119 12445 = block12445n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12564n120 := eval% (catRows 14872 (row 22 26 26 P) 120 12564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12564n120eq : catRows 14872 (row 22 26 26 P) 120 12564 = block12564n120 := by decide +kernel
def block12445n239 := block12445n119 + (block12564n120 <<< 1769768)
theorem block12445n239eq : catRows 14872 (row 22 26 26 P) 239 12445 = block12445n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 12445 block12445n119 block12564n120 block12445n119eq block12564n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12684n120 := eval% (catRows 14872 (row 22 26 26 P) 120 12684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12684n120eq : catRows 14872 (row 22 26 26 P) 120 12684 = block12684n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12804n120 := eval% (catRows 14872 (row 22 26 26 P) 120 12804)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12804n120eq : catRows 14872 (row 22 26 26 P) 120 12804 = block12804n120 := by decide +kernel
def block12684n240 := block12684n120 + (block12804n120 <<< 1784640)
theorem block12684n240eq : catRows 14872 (row 22 26 26 P) 240 12684 = block12684n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 12684 block12684n120 block12804n120 block12684n120eq block12804n120eq
def block12445n479 := block12445n239 + (block12684n240 <<< 3554408)
theorem block12445n479eq : catRows 14872 (row 22 26 26 P) 479 12445 = block12445n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 12445 block12445n239 block12684n240 block12445n239eq block12684n240eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12924n119 := eval% (catRows 14872 (row 22 26 26 P) 119 12924)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12924n119eq : catRows 14872 (row 22 26 26 P) 119 12924 = block12924n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13043n120 := eval% (catRows 14872 (row 22 26 26 P) 120 13043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13043n120eq : catRows 14872 (row 22 26 26 P) 120 13043 = block13043n120 := by decide +kernel
def block12924n239 := block12924n119 + (block13043n120 <<< 1769768)
theorem block12924n239eq : catRows 14872 (row 22 26 26 P) 239 12924 = block12924n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 12924 block12924n119 block13043n120 block12924n119eq block13043n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13163n120 := eval% (catRows 14872 (row 22 26 26 P) 120 13163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13163n120eq : catRows 14872 (row 22 26 26 P) 120 13163 = block13163n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13283n120 := eval% (catRows 14872 (row 22 26 26 P) 120 13283)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13283n120eq : catRows 14872 (row 22 26 26 P) 120 13283 = block13283n120 := by decide +kernel
def block13163n240 := block13163n120 + (block13283n120 <<< 1784640)
theorem block13163n240eq : catRows 14872 (row 22 26 26 P) 240 13163 = block13163n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 13163 block13163n120 block13283n120 block13163n120eq block13283n120eq
def block12924n479 := block12924n239 + (block13163n240 <<< 3554408)
theorem block12924n479eq : catRows 14872 (row 22 26 26 P) 479 12924 = block12924n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 12924 block12924n239 block13163n240 block12924n239eq block13163n240eq
def block12445n958 := block12445n479 + (block12924n479 <<< 7123688)
theorem block12445n958eq : catRows 14872 (row 22 26 26 P) 958 12445 = block12445n958 :=
  PivotSteps.join 14872 (row 22 26 26 P) 479 479 12445 block12445n479 block12924n479 block12445n479eq block12924n479eq
def block11488n1915 := block11488n957 + (block12445n958 <<< 14232504)
theorem block11488n1915eq : catRows 14872 (row 22 26 26 P) 1915 11488 = block11488n1915 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 958 11488 block11488n957 block12445n958 block11488n957eq block12445n958eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13403n119 := eval% (catRows 14872 (row 22 26 26 P) 119 13403)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13403n119eq : catRows 14872 (row 22 26 26 P) 119 13403 = block13403n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13522n120 := eval% (catRows 14872 (row 22 26 26 P) 120 13522)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13522n120eq : catRows 14872 (row 22 26 26 P) 120 13522 = block13522n120 := by decide +kernel
def block13403n239 := block13403n119 + (block13522n120 <<< 1769768)
theorem block13403n239eq : catRows 14872 (row 22 26 26 P) 239 13403 = block13403n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 13403 block13403n119 block13522n120 block13403n119eq block13522n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13642n119 := eval% (catRows 14872 (row 22 26 26 P) 119 13642)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13642n119eq : catRows 14872 (row 22 26 26 P) 119 13642 = block13642n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13761n120 := eval% (catRows 14872 (row 22 26 26 P) 120 13761)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13761n120eq : catRows 14872 (row 22 26 26 P) 120 13761 = block13761n120 := by decide +kernel
def block13642n239 := block13642n119 + (block13761n120 <<< 1769768)
theorem block13642n239eq : catRows 14872 (row 22 26 26 P) 239 13642 = block13642n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 13642 block13642n119 block13761n120 block13642n119eq block13761n120eq
def block13403n478 := block13403n239 + (block13642n239 <<< 3554408)
theorem block13403n478eq : catRows 14872 (row 22 26 26 P) 478 13403 = block13403n478 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 239 13403 block13403n239 block13642n239 block13403n239eq block13642n239eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13881n119 := eval% (catRows 14872 (row 22 26 26 P) 119 13881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13881n119eq : catRows 14872 (row 22 26 26 P) 119 13881 = block13881n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14000n120 := eval% (catRows 14872 (row 22 26 26 P) 120 14000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14000n120eq : catRows 14872 (row 22 26 26 P) 120 14000 = block14000n120 := by decide +kernel
def block13881n239 := block13881n119 + (block14000n120 <<< 1769768)
theorem block13881n239eq : catRows 14872 (row 22 26 26 P) 239 13881 = block13881n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 13881 block13881n119 block14000n120 block13881n119eq block14000n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14120n120 := eval% (catRows 14872 (row 22 26 26 P) 120 14120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14120n120eq : catRows 14872 (row 22 26 26 P) 120 14120 = block14120n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14240n120 := eval% (catRows 14872 (row 22 26 26 P) 120 14240)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14240n120eq : catRows 14872 (row 22 26 26 P) 120 14240 = block14240n120 := by decide +kernel
def block14120n240 := block14120n120 + (block14240n120 <<< 1784640)
theorem block14120n240eq : catRows 14872 (row 22 26 26 P) 240 14120 = block14120n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 14120 block14120n120 block14240n120 block14120n120eq block14240n120eq
def block13881n479 := block13881n239 + (block14120n240 <<< 3554408)
theorem block13881n479eq : catRows 14872 (row 22 26 26 P) 479 13881 = block13881n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 13881 block13881n239 block14120n240 block13881n239eq block14120n240eq
def block13403n957 := block13403n478 + (block13881n479 <<< 7108816)
theorem block13403n957eq : catRows 14872 (row 22 26 26 P) 957 13403 = block13403n957 :=
  PivotSteps.join 14872 (row 22 26 26 P) 478 479 13403 block13403n478 block13881n479 block13403n478eq block13881n479eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14360n119 := eval% (catRows 14872 (row 22 26 26 P) 119 14360)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14360n119eq : catRows 14872 (row 22 26 26 P) 119 14360 = block14360n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14479n120 := eval% (catRows 14872 (row 22 26 26 P) 120 14479)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14479n120eq : catRows 14872 (row 22 26 26 P) 120 14479 = block14479n120 := by decide +kernel
def block14360n239 := block14360n119 + (block14479n120 <<< 1769768)
theorem block14360n239eq : catRows 14872 (row 22 26 26 P) 239 14360 = block14360n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 14360 block14360n119 block14479n120 block14360n119eq block14479n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14599n120 := eval% (catRows 14872 (row 22 26 26 P) 120 14599)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14599n120eq : catRows 14872 (row 22 26 26 P) 120 14599 = block14599n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14719n120 := eval% (catRows 14872 (row 22 26 26 P) 120 14719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14719n120eq : catRows 14872 (row 22 26 26 P) 120 14719 = block14719n120 := by decide +kernel
def block14599n240 := block14599n120 + (block14719n120 <<< 1784640)
theorem block14599n240eq : catRows 14872 (row 22 26 26 P) 240 14599 = block14599n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 14599 block14599n120 block14719n120 block14599n120eq block14719n120eq
def block14360n479 := block14360n239 + (block14599n240 <<< 3554408)
theorem block14360n479eq : catRows 14872 (row 22 26 26 P) 479 14360 = block14360n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 14360 block14360n239 block14599n240 block14360n239eq block14599n240eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14839n119 := eval% (catRows 14872 (row 22 26 26 P) 119 14839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14839n119eq : catRows 14872 (row 22 26 26 P) 119 14839 = block14839n119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14958n120 := eval% (catRows 14872 (row 22 26 26 P) 120 14958)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14958n120eq : catRows 14872 (row 22 26 26 P) 120 14958 = block14958n120 := by decide +kernel
def block14839n239 := block14839n119 + (block14958n120 <<< 1769768)
theorem block14839n239eq : catRows 14872 (row 22 26 26 P) 239 14839 = block14839n239 :=
  PivotSteps.join 14872 (row 22 26 26 P) 119 120 14839 block14839n119 block14958n120 block14839n119eq block14958n120eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15078n120 := eval% (catRows 14872 (row 22 26 26 P) 120 15078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15078n120eq : catRows 14872 (row 22 26 26 P) 120 15078 = block15078n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15198n120 := eval% (catRows 14872 (row 22 26 26 P) 120 15198)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15198n120eq : catRows 14872 (row 22 26 26 P) 120 15198 = block15198n120 := by decide +kernel
def block15078n240 := block15078n120 + (block15198n120 <<< 1784640)
theorem block15078n240eq : catRows 14872 (row 22 26 26 P) 240 15078 = block15078n240 :=
  PivotSteps.join 14872 (row 22 26 26 P) 120 120 15078 block15078n120 block15198n120 block15078n120eq block15198n120eq
def block14839n479 := block14839n239 + (block15078n240 <<< 3554408)
theorem block14839n479eq : catRows 14872 (row 22 26 26 P) 479 14839 = block14839n479 :=
  PivotSteps.join 14872 (row 22 26 26 P) 239 240 14839 block14839n239 block15078n240 block14839n239eq block15078n240eq
def block14360n958 := block14360n479 + (block14839n479 <<< 7123688)
theorem block14360n958eq : catRows 14872 (row 22 26 26 P) 958 14360 = block14360n958 :=
  PivotSteps.join 14872 (row 22 26 26 P) 479 479 14360 block14360n479 block14839n479 block14360n479eq block14839n479eq
def block13403n1915 := block13403n957 + (block14360n958 <<< 14232504)
theorem block13403n1915eq : catRows 14872 (row 22 26 26 P) 1915 13403 = block13403n1915 :=
  PivotSteps.join 14872 (row 22 26 26 P) 957 958 13403 block13403n957 block14360n958 block13403n957eq block14360n958eq
def block11488n3830 := block11488n1915 + (block13403n1915 <<< 28479880)
theorem block11488n3830eq : catRows 14872 (row 22 26 26 P) 3830 11488 = block11488n3830 :=
  PivotSteps.join 14872 (row 22 26 26 P) 1915 1915 11488 block11488n1915 block13403n1915 block11488n1915eq block13403n1915eq
def block7659n7659 := block7659n3829 + (block11488n3830 <<< 56944888)
theorem block7659n7659eq : catRows 14872 (row 22 26 26 P) 7659 7659 = block7659n7659 :=
  PivotSteps.join 14872 (row 22 26 26 P) 3829 3830 7659 block7659n3829 block11488n3830 block7659n3829eq block11488n3830eq
def block0n15318 := block0n7659 + (block7659n7659 <<< 113904648)
theorem block0n15318eq : catRows 14872 (row 22 26 26 P) 15318 0 = block0n15318 :=
  PivotSteps.join 14872 (row 22 26 26 P) 7659 7659 0 block0n7659 block7659n7659 block0n7659eq block7659n7659eq
def initialWord := block0n15318
theorem initialEq : catRows 14872 (row 22 26 26 P) 15318 0 = initialWord := block0n15318eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 14872 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 14872 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 14872 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 14872 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 14872 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 14872 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 14872 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 14872 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 14872 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 14872 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 14872 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 14872 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 14872 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 14872 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 14872 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 14872 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 14872 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 14872 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 14872 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 14872 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 14872 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 14872 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 14872 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 14872 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 14872 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 14872 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 14872 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 14872 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 14872 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 14872 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 14872 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 14872 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 14872 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 14872 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 14872 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 14872 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 14872 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 14872 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 14872 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 14872 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 14872 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 14872 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 14872 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 14872 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 14872 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 14872 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 14872 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 14872 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 14872 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 14872 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 14872 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 14872 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 14872 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 14872 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 14872 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 14872 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 14872 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 14872 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 14872 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 14872 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 14872 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 14872 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 14872 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 14872 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 14872 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 14872 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 14872 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 14872 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 14872 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 14872 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 14872 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 14872 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 14872 mask 10 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 14872 mask 10 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 14872 mask 10 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 14872 mask 10 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 14872 mask 10 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 14872 mask 10 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 14872 mask 10 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 14872 mask 10 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 14872 mask 10 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 14872 mask 10 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 14872 mask 10 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 14872 mask 10 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 14872 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 14872 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 14872 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 14872 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 14872 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 14872 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 14872 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 14872 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 14872 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 14872 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 14872 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 14872 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 14872 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 14872 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 14872 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 14872 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 14872 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 14872 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 14872 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 14872 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 14872 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 14872 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 14872 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 14872 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 14872 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 14872 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 14872 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 14872 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 14872 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 14872 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 14872 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 14872 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 14872 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 14872 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 14872 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 14872 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 14872 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 14872 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 14872 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 14872 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 14872 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 14872 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 14872 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 14872 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 14872 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 14872 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 14872 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 14872 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 14872 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 14872 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 14872 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 14872 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 14872 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 14872 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 14872 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 14872 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 14872 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 14872 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 14872 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 14872 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 14872 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 14872 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 14872 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 14872 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 14872 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 14872 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 14872 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 14872 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 14872 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 14872 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 14872 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 14872 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 14872 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 14872 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 14872 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 14872 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 14872 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 14872 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 14872 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 14872 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 14872 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 14872 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 14872 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 14872 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 14872 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 14872 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 14872 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 14872 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 14872 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 14872 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 14872 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 14872 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 14872 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 14872 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 14872 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 14872 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 14872 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 14872 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 14872 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 14872 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 14872 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 14872 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 14872 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 14872 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 14872 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 14872 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 14872 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 14872 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 14872 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 14872 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 14872 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 14872 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 14872 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 14872 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 14872 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 14872 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 14872 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 14872 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 14872 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 14872 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 14872 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 14872 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 14872 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 14872 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 14872 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 14872 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 14872 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 14872 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 14872 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 14872 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 14872 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 14872 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 14872 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 14872 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 14872 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 14872 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 14872 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 14872 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 14872 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 14872 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 14872 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 14872 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 14872 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 14872 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 14872 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 14872 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 14872 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 14872 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 14872 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 14872 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 14872 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 14872 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 14872 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 14872 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 14872 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 14872 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 14872 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 14872 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 14872 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 14872 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 14872 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 14872 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 14872 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 14872 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 14872 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 14872 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 14872 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 14872 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 14872 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 14872 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 14872 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 14872 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 14872 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 14872 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 14872 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 14872 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 14872 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 14872 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 14872 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 14872 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 14872 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 14872 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 14872 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 14872 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 14872 mask 11 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 14872 mask 11 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 14872 mask 11 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 14872 mask 11 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 14872 mask 11 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 14872 mask 11 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 14872 mask 11 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 14872 mask 11 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 14872 mask 11 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 14872 mask 11 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 14872 mask 11 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 14872 mask 11 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 14872 mask 11 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 14872 mask 11 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 14872 mask 11 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 14872 mask 11 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 14872 mask 11 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 14872 mask 11 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 14872 mask 11 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 14872 mask 11 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 14872 mask 11 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 14872 mask 11 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 14872 mask 11 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 14872 mask 11 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 14872 mask 11 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 14872 mask 11 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 14872 mask 11 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 14872 mask 11 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 14872 mask 11 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 14872 mask 11 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 14872 mask 11 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 14872 mask 11 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 14872 mask 11 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 14872 mask 11 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 14872 mask 11 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 14872 mask 11 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 14872 mask 11 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 14872 mask 11 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 14872 mask 11 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 14872 mask 11 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 14872 mask 11 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 14872 mask 11 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 14872 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 14872 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 14872 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 14872 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 14872 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 14872 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 14872 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 14872 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 14872 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 14872 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 14872 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 14872 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 14872 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 14872 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 14872 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 14872 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 14872 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 14872 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 14872 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 14872 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 14872 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 14872 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 14872 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 14872 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 14872 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 14872 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 14872 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 14872 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 14872 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 14872 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 14872 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 14872 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 14872 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 14872 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 14872 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 14872 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 14872 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 14872 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 14872 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 14872 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 14872 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 14872 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 14872 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 14872 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 14872 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 14872 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 14872 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 14872 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 14872 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 14872 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 14872 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 14872 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 14872 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 14872 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 14872 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 14872 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 14872 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 14872 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 14872 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 14872 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 14872 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 14872 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 14872 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 14872 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 14872 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 14872 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 14872 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 14872 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 14872 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 14872 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 14872 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 14872 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 14872 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 14872 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 14872 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 14872 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 14872 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 14872 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 14872 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 14872 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 14872 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 14872 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 14872 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 14872 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 14872 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 14872 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 14872 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 14872 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 14872 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 14872 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 14872 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 14872 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 14872 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 14872 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 14872 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 14872 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 14872 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 14872 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 14872 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 14872 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 14872 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 14872 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 14872 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 14872 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 14872 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 14872 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 14872 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 14872 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 14872 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 14872 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 14872 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 14872 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 14872 mask 12 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 14872 mask 12 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 14872 mask 12 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 14872 mask 12 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 14872 mask 12 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 14872 mask 12 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 14872 mask 12 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 14872 mask 12 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 14872 mask 12 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 14872 mask 12 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 14872 mask 12 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 14872 mask 12 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 14872 mask 12 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 14872 mask 12 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 14872 mask 12 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 14872 mask 12 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 14872 mask 12 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 14872 mask 12 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 14872 mask 12 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 14872 mask 12 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 14872 mask 12 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 14872 mask 12 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 14872 mask 12 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 14872 mask 12 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 14872 mask 12 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 14872 mask 12 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 14872 mask 12 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 14872 mask 12 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 14872 mask 12 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 14872 mask 12 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 14872 mask 12 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 14872 mask 12 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 14872 mask 12 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 14872 mask 12 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 14872 mask 12 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 14872 mask 12 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 14872 mask 12 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 14872 mask 12 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 14872 mask 12 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 14872 mask 12 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 14872 mask 12 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 14872 mask 12 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 14872 mask 12 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 14872 mask 12 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 14872 mask 12 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 14872 mask 12 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 14872 mask 12 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 14872 mask 12 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 14872 mask 12 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 14872 mask 12 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 14872 mask 12 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 14872 mask 12 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 14872 mask 12 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 14872 mask 12 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 14872 mask 12 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 14872 mask 12 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 14872 mask 12 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 14872 mask 12 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 14872 mask 12 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 14872 mask 12 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 14872 mask 12 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 14872 mask 12 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 14872 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 14872 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 14872 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 14872 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 14872 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 14872 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 14872 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 14872 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 14872 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 14872 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 14872 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 14872 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 14872 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 14872 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 14872 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 14872 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 14872 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 14872 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 14872 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 14872 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 14872 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 14872 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 14872 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 14872 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 14872 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 14872 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 14872 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 14872 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 14872 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 14872 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 14872 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 14872 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 14872 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 14872 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 14872 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 14872 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 14872 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 14872 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 14872 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 14872 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 14872 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 14872 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 14872 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 14872 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 14872 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 14872 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 14872 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 14872 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 14872 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 14872 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 14872 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 14872 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 14872 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 14872 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 14872 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 14872 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 14872 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 14872 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 14872 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 14872 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 14872 mask 13 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 14872 mask 13 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 14872 mask 13 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 14872 mask 13 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 14872 mask 13 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 14872 mask 13 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 14872 mask 13 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 14872 mask 13 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 14872 mask 13 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 14872 mask 13 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 14872 mask 13 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 14872 mask 13 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 14872 mask 13 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 14872 mask 13 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 14872 mask 13 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 14872 mask 13 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 14872 mask 13 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 14872 mask 13 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 14872 mask 13 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 14872 mask 13 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 14872 mask 13 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 14872 mask 13 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 14872 mask 13 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 14872 mask 13 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 14872 mask 13 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 14872 mask 13 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 14872 mask 13 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 14872 mask 13 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 14872 mask 13 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 14872 mask 13 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 14872 mask 13 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 14872 mask 13 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 14872 mask 13 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 14872 mask 13 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 14872 mask 13 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 14872 mask 13 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 14872 mask 13 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 14872 mask 13 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 14872 mask 13 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 14872 mask 13 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 14872 mask 13 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 14872 mask 13 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 14872 mask 13 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 14872 mask 13 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 14872 mask 13 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 14872 mask 13 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 14872 mask 13 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 14872 mask 13 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 14872 mask 13 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 14872 mask 13 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 14872 mask 13 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 14872 mask 13 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 14872 mask 13 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 14872 mask 13 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 14872 mask 13 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 14872 mask 13 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 14872 mask 13 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 14872 mask 13 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 14872 mask 13 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 14872 mask 13 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 14872 mask 13 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 14872 mask 13 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 14872 mask 13 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 14872 mask 13 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 14872 mask 13 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 14872 mask 13 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 14872 mask 13 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 14872 mask 13 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 14872 mask 13 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 14872 mask 13 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 14872 mask 13 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 14872 mask 13 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 14872 mask 13 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 14872 mask 13 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 14872 mask 13 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 14872 mask 13 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 14872 mask 13 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 14872 mask 13 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 14872 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 14872 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 14872 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 14872 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 14872 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 14872 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 14872 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 14872 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 14872 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 14872 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 14872 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 14872 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 14872 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 14872 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 14872 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 14872 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 14872 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 14872 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 14872 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 14872 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 14872 mask 14 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 14872 mask 14 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 14872 mask 14 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 14872 mask 14 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 14872 mask 14 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 14872 mask 14 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 14872 mask 14 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 14872 mask 14 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 14872 mask 14 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 14872 mask 14 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 14872 mask 14 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 14872 mask 14 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 14872 mask 14 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 14872 mask 14 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 14872 mask 14 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 14872 mask 14 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 14872 mask 14 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 14872 mask 14 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 14872 mask 14 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 14872 mask 14 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 14872 mask 14 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 14872 mask 14 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 14872 mask 14 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 14872 mask 14 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 14872 mask 14 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 14872 mask 14 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 14872 mask 14 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 14872 mask 14 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 14872 mask 14 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 14872 mask 14 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 14872 mask 14 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 14872 mask 14 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 14872 mask 14 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 14872 mask 14 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 14872 mask 14 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 14872 mask 14 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 14872 mask 14 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 14872 mask 14 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 14872 mask 14 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 14872 mask 14 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 14872 mask 14 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 14872 mask 14 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 14872 mask 14 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 14872 mask 14 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 14872 mask 14 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 14872 mask 14 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 14872 mask 14 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 14872 mask 14 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 14872 mask 14 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 14872 mask 14 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 14872 mask 14 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 14872 mask 14 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 14872 mask 14 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 14872 mask 14 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 14872 mask 14 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 14872 mask 14 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 14872 mask 14 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 14872 mask 14 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 14872 mask 14 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 14872 mask 14 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 14872 mask 14 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 14872 mask 14 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 14872 mask 14 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 14872 mask 14 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 14872 mask 14 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 14872 mask 14 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 14872 mask 14 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 14872 mask 14 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 14872 mask 14 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 14872 mask 14 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 14872 mask 14 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 14872 mask 14 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 14872 mask 14 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 14872 mask 14 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 14872 mask 14 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 14872 mask 14 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 14872 mask 14 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 14872 mask 14 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 14872 mask 14 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 14872 mask 14 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 14872 mask 14 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 14872 mask 14 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 14872 mask 14 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 14872 mask 14 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 14872 mask 14 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 14872 mask 14 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 14872 mask 14 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 14872 mask 14 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 14872 mask 14 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 14872 mask 14 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 14872 mask 14 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 14872 mask 14 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 14872 mask 15 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 14872 mask 15 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 14872 mask 15 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 14872 mask 15 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 14872 mask 15 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 14872 mask 15 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 14872 mask 15 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 14872 mask 15 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 14872 mask 15 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 14872 mask 15 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 14872 mask 15 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 14872 mask 15 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 14872 mask 15 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 14872 mask 15 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 14872 mask 15 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 14872 mask 15 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 14872 mask 15 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 14872 mask 15 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 14872 mask 15 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 14872 mask 15 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 14872 mask 15 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 14872 mask 15 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 14872 mask 15 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 14872 mask 15 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 14872 mask 15 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 14872 mask 15 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 14872 mask 15 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 14872 mask 15 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 14872 mask 15 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 14872 mask 15 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 14872 mask 15 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 14872 mask 15 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 14872 mask 15 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 14872 mask 15 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 14872 mask 15 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 14872 mask 15 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 14872 mask 15 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 14872 mask 15 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 14872 mask 15 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 14872 mask 15 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 14872 mask 15 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 14872 mask 15 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 14872 mask 15 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 14872 mask 15 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 14872 mask 15 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 14872 mask 15 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 14872 mask 15 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 14872 mask 15 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 14872 mask 15 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 14872 mask 15 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 14872 mask 15 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 14872 mask 15 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 14872 mask 15 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 14872 mask 15 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 14872 mask 15 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 14872 mask 15 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 14872 mask 15 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 14872 mask 15 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 14872 mask 15 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 14872 mask 15 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 14872 mask 15 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 14872 mask 15 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 14872 mask 15 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 14872 mask 15 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 14872 mask 15 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 14872 mask 15 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 14872 mask 15 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 14872 mask 15 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 14872 mask 15 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 14872 mask 15 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 14872 mask 15 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 14872 mask 15 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 14872 mask 15 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 14872 mask 15 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 14872 mask 15 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 14872 mask 15 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 14872 mask 15 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 14872 mask 15 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 14872 mask 15 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 14872 mask 15 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 14872 mask 15 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 14872 mask 15 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 14872 mask 15 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 14872 mask 15 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 14872 mask 15 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 14872 mask 15 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 14872 mask 15 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 14872 mask 15 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 14872 mask 15 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 14872 mask 15 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 14872 mask 16 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 14872 mask 16 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 14872 mask 16 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 14872 mask 16 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 14872 mask 16 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 14872 mask 16 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 14872 mask 16 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 14872 mask 16 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 14872 mask 16 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 14872 mask 16 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 14872 mask 16 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 14872 mask 16 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 14872 mask 16 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 14872 mask 16 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 14872 mask 16 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 14872 mask 16 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 14872 mask 16 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 14872 mask 16 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 14872 mask 16 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 14872 mask 16 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 14872 mask 16 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 14872 mask 16 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 14872 mask 16 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 14872 mask 16 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 14872 mask 16 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 14872 mask 16 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 14872 mask 16 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 14872 mask 16 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 14872 mask 16 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 14872 mask 16 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 14872 mask 16 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 14872 mask 16 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 14872 mask 16 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 14872 mask 16 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 14872 mask 16 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 14872 mask 16 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 14872 mask 16 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 14872 mask 16 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 14872 mask 16 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 14872 mask 16 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 14872 mask 16 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 14872 mask 16 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 14872 mask 16 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 14872 mask 16 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 14872 mask 16 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 14872 mask 16 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 14872 mask 16 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 14872 mask 16 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 14872 mask 16 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 14872 mask 16 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 14872 mask 16 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 14872 mask 16 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 14872 mask 16 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 14872 mask 16 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 14872 mask 16 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 14872 mask 16 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 14872 mask 16 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 14872 mask 16 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 14872 mask 16 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 14872 mask 16 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 14872 mask 16 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 14872 mask 16 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 14872 mask 16 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 14872 mask 16 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 14872 mask 16 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 14872 mask 16 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 14872 mask 16 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 14872 mask 16 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 14872 mask 16 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 14872 mask 16 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 14872 mask 16 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 14872 mask 16 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 14872 mask 16 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 14872 mask 16 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 14872 mask 16 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 14872 mask 16 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 14872 mask 17 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 14872 mask 17 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 14872 mask 17 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 14872 mask 17 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 14872 mask 17 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 14872 mask 17 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 14872 mask 17 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 14872 mask 17 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 14872 mask 17 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 14872 mask 17 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 14872 mask 17 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 14872 mask 17 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 14872 mask 17 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 14872 mask 17 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 14872 mask 17 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 14872 mask 17 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 14872 mask 17 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 14872 mask 17 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 14872 mask 17 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 14872 mask 17 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 14872 mask 17 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 14872 mask 17 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 14872 mask 17 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 14872 mask 17 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 14872 mask 17 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 14872 mask 17 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 14872 mask 17 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 14872 mask 17 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 14872 mask 17 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 14872 mask 17 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 14872 mask 17 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 14872 mask 17 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 14872 mask 17 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 14872 mask 17 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 14872 mask 17 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 14872 mask 17 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 14872 mask 17 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 14872 mask 17 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 14872 mask 17 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 14872 mask 17 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 14872 mask 17 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 14872 mask 17 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 14872 mask 17 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 14872 mask 17 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 14872 mask 17 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 14872 mask 17 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 14872 mask 17 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 14872 mask 17 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 14872 mask 17 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 14872 mask 17 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 14872 mask 17 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 14872 mask 17 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 14872 mask 17 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 14872 mask 17 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 14872 mask 17 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 14872 mask 17 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 14872 mask 17 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 14872 mask 17 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 14872 mask 17 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 14872 mask 17 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 14872 mask 17 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 14872 mask 17 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 14872 mask 18 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 14872 mask 18 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 14872 mask 18 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 14872 mask 18 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 14872 mask 18 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 14872 mask 18 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 14872 mask 18 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 14872 mask 18 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 14872 mask 18 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 14872 mask 18 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 14872 mask 18 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 14872 mask 18 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 14872 mask 18 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 14872 mask 18 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 14872 mask 18 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 14872 mask 18 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 14872 mask 18 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 14872 mask 18 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 14872 mask 18 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 14872 mask 18 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 14872 mask 18 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 14872 mask 18 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 14872 mask 18 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 14872 mask 18 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 14872 mask 18 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 14872 mask 18 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 14872 mask 18 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 14872 mask 18 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 14872 mask 18 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 14872 mask 18 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 14872 mask 18 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 14872 mask 18 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 14872 mask 18 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 14872 mask 18 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 14872 mask 18 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 14872 mask 18 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 14872 mask 18 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 14872 mask 18 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 14872 mask 18 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 14872 mask 18 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 14872 mask 18 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 14872 mask 18 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 14872 mask 18 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 14872 mask 18 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 14872 mask 18 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 14872 mask 18 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 14872 mask 18 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 14872 mask 18 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 14872 mask 18 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 14872 mask 18 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 14872 mask 18 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 14872 mask 18 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 14872 mask 18 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 14872 mask 18 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 14872 mask 19 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 14872 mask 19 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 14872 mask 19 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 14872 mask 19 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 14872 mask 19 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 14872 mask 19 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 14872 mask 19 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 14872 mask 19 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 14872 mask 19 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 14872 mask 19 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 14872 mask 19 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 14872 mask 19 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 14872 mask 19 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 14872 mask 19 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 14872 mask 19 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 14872 mask 19 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 14872 mask 19 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 14872 mask 19 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 14872 mask 19 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 14872 mask 19 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 14872 mask 19 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 14872 mask 19 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 14872 mask 19 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 14872 mask 19 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 14872 mask 19 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 14872 mask 19 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 14872 mask 19 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 14872 mask 19 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 14872 mask 19 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 14872 mask 19 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 14872 mask 19 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 14872 mask 19 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 14872 mask 19 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 14872 mask 19 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 14872 mask 19 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 14872 mask 19 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 14872 mask 19 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 14872 mask 19 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 14872 mask 19 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 14872 mask 19 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 14872 mask 19 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 14872 mask 19 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 14872 mask 19 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 14872 mask 19 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 14872 mask 19 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 14872 mask 19 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 14872 mask 20 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 14872 mask 20 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 14872 mask 20 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 14872 mask 20 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 14872 mask 20 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 14872 mask 20 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 14872 mask 20 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 14872 mask 20 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 14872 mask 20 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 14872 mask 20 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 14872 mask 20 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 14872 mask 20 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 14872 mask 20 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 14872 mask 20 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 14872 mask 20 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 14872 mask 20 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 14872 mask 20 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 14872 mask 20 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 14872 mask 20 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 14872 mask 20 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 14872 mask 20 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 14872 mask 20 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 14872 mask 20 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 14872 mask 20 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 14872 mask 20 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 14872 mask 20 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 14872 mask 20 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 14872 mask 20 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 14872 mask 20 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 14872 mask 20 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 14872 mask 20 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 14872 mask 20 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 14872 mask 20 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 14872 mask 20 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 14872 mask 20 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 14872 mask 20 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 14872 mask 20 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 14872 mask 20 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 14872 mask 21 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 14872 mask 21 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 14872 mask 21 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 14872 mask 21 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 14872 mask 21 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 14872 mask 21 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 14872 mask 21 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 14872 mask 21 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 14872 mask 21 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 14872 mask 21 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 14872 mask 21 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 14872 mask 21 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 14872 mask 21 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 14872 mask 21 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 14872 mask 21 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 14872 mask 21 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 14872 mask 21 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 14872 mask 21 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 14872 mask 21 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 14872 mask 21 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 14872 mask 21 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 14872 mask 21 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 14872 mask 21 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 14872 mask 21 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 14872 mask 21 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 14872 mask 21 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 14872 mask 21 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 14872 mask 21 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 14872 mask 21 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 14872 mask 21 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 14872 mask 21 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 14872 mask 21 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 14872 mask 21 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 14872 mask 21 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 14872 mask 22 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 14872 mask 22 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 14872 mask 22 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 14872 mask 22 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 14872 mask 22 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 14872 mask 22 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 14872 mask 22 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 14872 mask 22 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 14872 mask 22 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 14872 mask 22 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 14872 mask 22 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 14872 mask 22 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 14872 mask 22 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 14872 mask 22 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 14872 mask 22 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 14872 mask 22 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 14872 mask 22 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 14872 mask 22 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 14872 mask 22 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 14872 mask 22 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 14872 mask 22 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 14872 mask 22 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 14872 mask 22 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 14872 mask 22 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 14872 mask 22 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 14872 mask 22 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 14872 mask 22 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 14872 mask 22 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 14872 mask 22 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 14872 mask 22 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 14872 mask 23 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 14872 mask 23 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 14872 mask 23 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 14872 mask 23 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 14872 mask 23 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 14872 mask 23 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 14872 mask 23 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 14872 mask 23 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 14872 mask 23 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 14872 mask 23 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 14872 mask 23 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 14872 mask 23 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 14872 mask 23 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 14872 mask 23 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 14872 mask 23 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 14872 mask 23 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 14872 mask 23 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 14872 mask 23 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 14872 mask 23 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 14872 mask 23 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 14872 mask 23 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 14872 mask 23 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 14872 mask 23 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 14872 mask 23 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 14872 mask 23 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 14872 mask 23 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 14872 mask 24 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 14872 mask 24 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 14872 mask 24 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 14872 mask 24 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 14872 mask 24 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 14872 mask 24 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 14872 mask 24 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 14872 mask 24 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 14872 mask 24 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 14872 mask 24 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 14872 mask 24 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 14872 mask 24 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 14872 mask 24 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 14872 mask 24 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 14872 mask 24 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 14872 mask 24 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 14872 mask 24 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 14872 mask 24 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 14872 mask 24 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 14872 mask 24 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 14872 mask 24 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 14872 mask 24 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 14872 mask 25 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 14872 mask 25 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 14872 mask 25 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 14872 mask 25 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 14872 mask 25 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 14872 mask 25 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 14872 mask 25 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 14872 mask 25 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 14872 mask 25 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 14872 mask 25 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 14872 mask 25 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 14872 mask 25 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 14872 mask 25 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 14872 mask 25 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 14872 mask 25 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 14872 mask 25 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 14872 mask 25 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 14872 mask 25 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 14872 mask 25 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 14872 mask 25 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 14872 mask 26 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 14872 mask 26 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 14872 mask 26 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 14872 mask 26 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 14872 mask 26 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 14872 mask 26 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 14872 mask 26 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 14872 mask 26 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 14872 mask 26 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 14872 mask 26 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 14872 mask 26 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 14872 mask 26 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 14872 mask 26 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 14872 mask 26 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 14872 mask 26 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 14872 mask 26 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 14872 mask 26 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 14872 mask 26 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 14872 mask 27 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 14872 mask 27 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 14872 mask 27 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 14872 mask 27 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 14872 mask 27 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 14872 mask 27 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 14872 mask 27 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 14872 mask 27 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 14872 mask 27 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 14872 mask 27 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 14872 mask 27 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 14872 mask 27 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 14872 mask 27 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 14872 mask 27 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 14872 mask 27 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 14872 mask 27 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 14872 mask 28 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 14872 mask 28 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 14872 mask 28 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 14872 mask 28 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 14872 mask 28 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 14872 mask 28 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 14872 mask 28 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 14872 mask 28 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 14872 mask 28 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 14872 mask 28 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 14872 mask 28 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 14872 mask 28 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 14872 mask 28 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 14872 mask 28 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 14872 mask 29 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 14872 mask 29 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 14872 mask 29 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 14872 mask 29 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 14872 mask 29 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 14872 mask 29 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 14872 mask 29 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 14872 mask 29 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 14872 mask 29 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 14872 mask 29 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 14872 mask 29 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 14872 mask 29 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 14872 mask 29 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 14872 mask 29 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 14872 mask 30 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 14872 mask 30 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 14872 mask 30 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 14872 mask 30 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z650 : State := eval% ((advance 14872 mask 30 z649).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step649 : advance 14872 mask 30 z649 = some z650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z651 : State := eval% ((advance 14872 mask 30 z650).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step650 : advance 14872 mask 30 z650 = some z651 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z652 : State := eval% ((advance 14872 mask 30 z651).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step651 : advance 14872 mask 30 z651 = some z652 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z653 : State := eval% ((advance 14872 mask 30 z652).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step652 : advance 14872 mask 30 z652 = some z653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z654 : State := eval% ((advance 14872 mask 31 z653).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step653 : advance 14872 mask 31 z653 = some z654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z655 : State := eval% ((advance 14872 mask 31 z654).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step654 : advance 14872 mask 31 z654 = some z655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z656 : State := eval% ((advance 14872 mask 31 z655).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step655 : advance 14872 mask 31 z655 = some z656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 : State := eval% ((advance 14872 mask 31 z656).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step656 : advance 14872 mask 31 z656 = some z657 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z658 : State := eval% ((advance 14872 mask 31 z657).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step657 : advance 14872 mask 31 z657 = some z658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z659 : State := eval% ((advance 14872 mask 32 z658).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step658 : advance 14872 mask 32 z658 = some z659 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z660 : State := eval% ((advance 14872 mask 32 z659).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step659 : advance 14872 mask 32 z659 = some z660 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z661 : State := eval% ((advance 14872 mask 32 z660).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step660 : advance 14872 mask 32 z660 = some z661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z662 : State := eval% ((advance 14872 mask 32 z661).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step661 : advance 14872 mask 32 z661 = some z662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 : State := eval% ((advance 14872 mask 32 z662).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step662 : advance 14872 mask 32 z662 = some z663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z664 : State := eval% ((advance 14872 mask 33 z663).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step663 : advance 14872 mask 33 z663 = some z664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z665 : State := eval% ((advance 14872 mask 33 z664).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step664 : advance 14872 mask 33 z664 = some z665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z666 : State := eval% ((advance 14872 mask 33 z665).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step665 : advance 14872 mask 33 z665 = some z666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z667 : State := eval% ((advance 14872 mask 33 z666).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step666 : advance 14872 mask 33 z666 = some z667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z668 : State := eval% ((advance 14872 mask 34 z667).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step667 : advance 14872 mask 34 z667 = some z668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z669 : State := eval% ((advance 14872 mask 34 z668).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step668 : advance 14872 mask 34 z668 = some z669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 : State := eval% ((advance 14872 mask 34 z669).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step669 : advance 14872 mask 34 z669 = some z670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z671 : State := eval% ((advance 14872 mask 34 z670).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step670 : advance 14872 mask 34 z670 = some z671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z672 : State := eval% ((advance 14872 mask 35 z671).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step671 : advance 14872 mask 35 z671 = some z672 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z673 : State := eval% ((advance 14872 mask 35 z672).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step672 : advance 14872 mask 35 z672 = some z673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z674 : State := eval% ((advance 14872 mask 35 z673).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step673 : advance 14872 mask 35 z673 = some z674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z675 : State := eval% ((advance 14872 mask 35 z674).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step674 : advance 14872 mask 35 z674 = some z675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z676 : State := eval% ((advance 14872 mask 36 z675).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step675 : advance 14872 mask 36 z675 = some z676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z677 : State := eval% ((advance 14872 mask 36 z676).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step676 : advance 14872 mask 36 z676 = some z677 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z678 : State := eval% ((advance 14872 mask 36 z677).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step677 : advance 14872 mask 36 z677 = some z678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z679 : State := eval% ((advance 14872 mask 36 z678).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step678 : advance 14872 mask 36 z678 = some z679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z680 : State := eval% ((advance 14872 mask 37 z679).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step679 : advance 14872 mask 37 z679 = some z680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z681 : State := eval% ((advance 14872 mask 37 z680).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step680 : advance 14872 mask 37 z680 = some z681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 : State := eval% ((advance 14872 mask 37 z681).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step681 : advance 14872 mask 37 z681 = some z682 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z683 : State := eval% ((advance 14872 mask 38 z682).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step682 : advance 14872 mask 38 z682 = some z683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z684 : State := eval% ((advance 14872 mask 38 z683).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step683 : advance 14872 mask 38 z683 = some z684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z685 : State := eval% ((advance 14872 mask 38 z684).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step684 : advance 14872 mask 38 z684 = some z685 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z686 : State := eval% ((advance 14872 mask 39 z685).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step685 : advance 14872 mask 39 z685 = some z686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z687 : State := eval% ((advance 14872 mask 39 z686).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step686 : advance 14872 mask 39 z686 = some z687 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z688 : State := eval% ((advance 14872 mask 40 z687).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step687 : advance 14872 mask 40 z687 = some z688 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z689 : State := eval% ((advance 14872 mask 40 z688).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step688 : advance 14872 mask 40 z688 = some z689 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z690 : State := eval% ((advance 14872 mask 40 z689).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step689 : advance 14872 mask 40 z689 = some z690 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z691 : State := eval% ((advance 14872 mask 41 z690).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step690 : advance 14872 mask 41 z690 = some z691 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z692 : State := eval% ((advance 14872 mask 41 z691).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step691 : advance 14872 mask 41 z691 = some z692 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z693 : State := eval% ((advance 14872 mask 42 z692).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step692 : advance 14872 mask 42 z692 = some z693 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z694 : State := eval% ((advance 14872 mask 42 z693).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step693 : advance 14872 mask 42 z693 = some z694 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z695 : State := eval% ((advance 14872 mask 43 z694).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step694 : advance 14872 mask 43 z694 = some z695 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z696 : State := eval% ((advance 14872 mask 43 z695).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step695 : advance 14872 mask 43 z695 = some z696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z697 : State := eval% ((advance 14872 mask 44 z696).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step696 : advance 14872 mask 44 z696 = some z697 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z698 : State := eval% ((advance 14872 mask 44 z697).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step697 : advance 14872 mask 44 z697 = some z698 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z699 : State := eval% ((advance 14872 mask 45 z698).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step698 : advance 14872 mask 45 z698 = some z699 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z700 : State := eval% ((advance 14872 mask 45 z699).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step699 : advance 14872 mask 45 z699 = some z700 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z701 : State := eval% ((advance 14872 mask 46 z700).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step700 : advance 14872 mask 46 z700 = some z701 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z702 : State := eval% ((advance 14872 mask 46 z701).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step701 : advance 14872 mask 46 z701 = some z702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z703 : State := eval% ((advance 14872 mask 47 z702).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step702 : advance 14872 mask 47 z702 = some z703 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z704 : State := eval% ((advance 14872 mask 48 z703).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step703 : advance 14872 mask 48 z703 = some z704 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z705 : State := eval% ((advance 14872 mask 48 z704).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step704 : advance 14872 mask 48 z704 = some z705 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z706 : State := eval% ((advance 14872 mask 49 z705).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step705 : advance 14872 mask 49 z705 = some z706 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z707 : State := eval% ((advance 14872 mask 50 z706).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step706 : advance 14872 mask 50 z706 = some z707 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z708 : State := eval% ((advance 14872 mask 51 z707).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step707 : advance 14872 mask 51 z707 = some z708 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z709 : State := eval% ((advance 14872 mask 51 z708).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step708 : advance 14872 mask 51 z708 = some z709 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z710 : State := eval% ((advance 14872 mask 52 z709).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step709 : advance 14872 mask 52 z709 = some z710 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z711 : State := eval% ((advance 14872 mask 53 z710).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step710 : advance 14872 mask 53 z710 = some z711 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z712 : State := eval% ((advance 14872 mask 54 z711).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step711 : advance 14872 mask 54 z711 = some z712 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z713 : State := eval% ((advance 14872 mask 55 z712).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step712 : advance 14872 mask 55 z712 = some z713 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z714 : State := eval% ((advance 14872 mask 56 z713).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step713 : advance 14872 mask 56 z713 = some z714 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z715 : State := eval% ((advance 14872 mask 57 z714).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step714 : advance 14872 mask 57 z714 = some z715 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z716 : State := eval% ((advance 14872 mask 59 z715).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step715 : advance 14872 mask 59 z715 = some z716 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z717 : State := eval% ((advance 14872 mask 60 z716).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step716 : advance 14872 mask 60 z716 = some z717 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z718 : State := eval% ((advance 14872 mask 61 z717).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step717 : advance 14872 mask 61 z717 = some z718 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z719 : State := eval% ((advance 14872 mask 63 z718).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step718 : advance 14872 mask 63 z718 = some z719 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z720 : State := eval% ((advance 14872 mask 64 z719).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step719 : advance 14872 mask 64 z719 = some z720 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z721 : State := eval% ((advance 14872 mask 66 z720).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step720 : advance 14872 mask 66 z720 = some z721 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z722 : State := eval% ((advance 14872 mask 68 z721).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step721 : advance 14872 mask 68 z721 = some z722 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z723 : State := eval% ((advance 14872 mask 70 z722).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step722 : advance 14872 mask 70 z722 = some z723 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z724 : State := eval% ((advance 14872 mask 72 z723).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step723 : advance 14872 mask 72 z723 = some z724 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z725 : State := eval% ((advance 14872 mask 74 z724).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step724 : advance 14872 mask 74 z724 = some z725 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z726 : State := eval% ((advance 14872 mask 77 z725).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step725 : advance 14872 mask 77 z725 = some z726 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z727 : State := eval% ((advance 14872 mask 80 z726).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step726 : advance 14872 mask 80 z726 = some z727 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z728 : State := eval% ((advance 14872 mask 83 z727).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step727 : advance 14872 mask 83 z727 = some z728 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z729 : State := eval% ((advance 14872 mask 87 z728).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step728 : advance 14872 mask 87 z728 = some z729 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z730 : State := eval% ((advance 14872 mask 91 z729).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step729 : advance 14872 mask 91 z729 = some z730 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z731 : State := eval% ((advance 14872 mask 96 z730).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step730 : advance 14872 mask 96 z730 = some z731 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z732 : State := eval% ((advance 14872 mask 102 z731).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step731 : advance 14872 mask 102 z731 = some z732 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z733 : State := eval% ((advance 14872 mask 109 z732).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step732 : advance 14872 mask 109 z732 = some z733 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z734 : State := eval% ((advance 14872 mask 117 z733).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step733 : advance 14872 mask 117 z733 = some z734 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z735 : State := eval% ((advance 14872 mask 128 z734).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step734 : advance 14872 mask 128 z734 = some z735 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z736 : State := eval% ((advance 14872 mask 142 z735).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step735 : advance 14872 mask 142 z735 = some z736 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z737 : State := eval% ((advance 14872 mask 163 z736).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step736 : advance 14872 mask 163 z736 = some z737 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z738 : State := eval% ((advance 14872 mask 194 z737).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step737 : advance 14872 mask 194 z737 = some z738 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z739 : State := eval% ((advance 14872 mask 253 z738).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step738 : advance 14872 mask 253 z738 = some z739 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z740 : State := eval% ((advance 14872 mask 392 z739).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step739 : advance 14872 mask 392 z739 = some z740 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 14872 mask 1 z740 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 22 26 26 207 P 15285 ops=true :=
  PivotSteps.verify_of_pass 22 26 26 207 P 15285 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 14872 mask 10 15275 z0 z1 step0 (PivotSteps.append 14872 mask 10 15265 z1 z2 step1 (PivotSteps.append 14872 mask 10 15255 z2 z3 step2 (PivotSteps.append 14872 mask 10 15245 z3 z4 step3 (PivotSteps.append 14872 mask 10 15235 z4 z5 step4 (PivotSteps.append 14872 mask 10 15225 z5 z6 step5 (PivotSteps.append 14872 mask 10 15215 z6 z7 step6 (PivotSteps.append 14872 mask 10 15205 z7 z8 step7 (PivotSteps.append 14872 mask 10 15195 z8 z9 step8 (PivotSteps.append 14872 mask 10 15185 z9 z10 step9 (PivotSteps.append 14872 mask 10 15175 z10 z11 step10 (PivotSteps.append 14872 mask 10 15165 z11 z12 step11 (PivotSteps.append 14872 mask 10 15155 z12 z13 step12 (PivotSteps.append 14872 mask 10 15145 z13 z14 step13 (PivotSteps.append 14872 mask 10 15135 z14 z15 step14 (PivotSteps.append 14872 mask 10 15125 z15 z16 step15 (PivotSteps.append 14872 mask 10 15115 z16 z17 step16 (PivotSteps.append 14872 mask 10 15105 z17 z18 step17 (PivotSteps.append 14872 mask 10 15095 z18 z19 step18 (PivotSteps.append 14872 mask 10 15085 z19 z20 step19 (PivotSteps.append 14872 mask 10 15075 z20 z21 step20 (PivotSteps.append 14872 mask 10 15065 z21 z22 step21 (PivotSteps.append 14872 mask 10 15055 z22 z23 step22 (PivotSteps.append 14872 mask 10 15045 z23 z24 step23 (PivotSteps.append 14872 mask 10 15035 z24 z25 step24 (PivotSteps.append 14872 mask 10 15025 z25 z26 step25 (PivotSteps.append 14872 mask 10 15015 z26 z27 step26 (PivotSteps.append 14872 mask 10 15005 z27 z28 step27 (PivotSteps.append 14872 mask 10 14995 z28 z29 step28 (PivotSteps.append 14872 mask 10 14985 z29 z30 step29 (PivotSteps.append 14872 mask 10 14975 z30 z31 step30 (PivotSteps.append 14872 mask 10 14965 z31 z32 step31 (PivotSteps.append 14872 mask 10 14955 z32 z33 step32 (PivotSteps.append 14872 mask 10 14945 z33 z34 step33 (PivotSteps.append 14872 mask 10 14935 z34 z35 step34 (PivotSteps.append 14872 mask 10 14925 z35 z36 step35 (PivotSteps.append 14872 mask 10 14915 z36 z37 step36 (PivotSteps.append 14872 mask 10 14905 z37 z38 step37 (PivotSteps.append 14872 mask 10 14895 z38 z39 step38 (PivotSteps.append 14872 mask 10 14885 z39 z40 step39 (PivotSteps.append 14872 mask 10 14875 z40 z41 step40 (PivotSteps.append 14872 mask 10 14865 z41 z42 step41 (PivotSteps.append 14872 mask 11 14854 z42 z43 step42 (PivotSteps.append 14872 mask 11 14843 z43 z44 step43 (PivotSteps.append 14872 mask 11 14832 z44 z45 step44 (PivotSteps.append 14872 mask 11 14821 z45 z46 step45 (PivotSteps.append 14872 mask 11 14810 z46 z47 step46 (PivotSteps.append 14872 mask 11 14799 z47 z48 step47 (PivotSteps.append 14872 mask 11 14788 z48 z49 step48 (PivotSteps.append 14872 mask 11 14777 z49 z50 step49 (PivotSteps.append 14872 mask 11 14766 z50 z51 step50 (PivotSteps.append 14872 mask 11 14755 z51 z52 step51 (PivotSteps.append 14872 mask 11 14744 z52 z53 step52 (PivotSteps.append 14872 mask 11 14733 z53 z54 step53 (PivotSteps.append 14872 mask 11 14722 z54 z55 step54 (PivotSteps.append 14872 mask 11 14711 z55 z56 step55 (PivotSteps.append 14872 mask 11 14700 z56 z57 step56 (PivotSteps.append 14872 mask 11 14689 z57 z58 step57 (PivotSteps.append 14872 mask 11 14678 z58 z59 step58 (PivotSteps.append 14872 mask 11 14667 z59 z60 step59 (PivotSteps.append 14872 mask 11 14656 z60 z61 step60 (PivotSteps.append 14872 mask 11 14645 z61 z62 step61 (PivotSteps.append 14872 mask 11 14634 z62 z63 step62 (PivotSteps.append 14872 mask 11 14623 z63 z64 step63 (PivotSteps.append 14872 mask 11 14612 z64 z65 step64 (PivotSteps.append 14872 mask 11 14601 z65 z66 step65 (PivotSteps.append 14872 mask 11 14590 z66 z67 step66 (PivotSteps.append 14872 mask 11 14579 z67 z68 step67 (PivotSteps.append 14872 mask 11 14568 z68 z69 step68 (PivotSteps.append 14872 mask 11 14557 z69 z70 step69 (PivotSteps.append 14872 mask 11 14546 z70 z71 step70 (PivotSteps.append 14872 mask 11 14535 z71 z72 step71 (PivotSteps.append 14872 mask 11 14524 z72 z73 step72 (PivotSteps.append 14872 mask 11 14513 z73 z74 step73 (PivotSteps.append 14872 mask 11 14502 z74 z75 step74 (PivotSteps.append 14872 mask 11 14491 z75 z76 step75 (PivotSteps.append 14872 mask 11 14480 z76 z77 step76 (PivotSteps.append 14872 mask 11 14469 z77 z78 step77 (PivotSteps.append 14872 mask 11 14458 z78 z79 step78 (PivotSteps.append 14872 mask 11 14447 z79 z80 step79 (PivotSteps.append 14872 mask 11 14436 z80 z81 step80 (PivotSteps.append 14872 mask 11 14425 z81 z82 step81 (PivotSteps.append 14872 mask 11 14414 z82 z83 step82 (PivotSteps.append 14872 mask 11 14403 z83 z84 step83 (PivotSteps.append 14872 mask 11 14392 z84 z85 step84 (PivotSteps.append 14872 mask 11 14381 z85 z86 step85 (PivotSteps.append 14872 mask 11 14370 z86 z87 step86 (PivotSteps.append 14872 mask 11 14359 z87 z88 step87 (PivotSteps.append 14872 mask 11 14348 z88 z89 step88 (PivotSteps.append 14872 mask 11 14337 z89 z90 step89 (PivotSteps.append 14872 mask 11 14326 z90 z91 step90 (PivotSteps.append 14872 mask 11 14315 z91 z92 step91 (PivotSteps.append 14872 mask 11 14304 z92 z93 step92 (PivotSteps.append 14872 mask 11 14293 z93 z94 step93 (PivotSteps.append 14872 mask 11 14282 z94 z95 step94 (PivotSteps.append 14872 mask 11 14271 z95 z96 step95 (PivotSteps.append 14872 mask 11 14260 z96 z97 step96 (PivotSteps.append 14872 mask 11 14249 z97 z98 step97 (PivotSteps.append 14872 mask 11 14238 z98 z99 step98 (PivotSteps.append 14872 mask 11 14227 z99 z100 step99 (PivotSteps.append 14872 mask 11 14216 z100 z101 step100 (PivotSteps.append 14872 mask 11 14205 z101 z102 step101 (PivotSteps.append 14872 mask 11 14194 z102 z103 step102 (PivotSteps.append 14872 mask 11 14183 z103 z104 step103 (PivotSteps.append 14872 mask 11 14172 z104 z105 step104 (PivotSteps.append 14872 mask 11 14161 z105 z106 step105 (PivotSteps.append 14872 mask 11 14150 z106 z107 step106 (PivotSteps.append 14872 mask 11 14139 z107 z108 step107 (PivotSteps.append 14872 mask 11 14128 z108 z109 step108 (PivotSteps.append 14872 mask 11 14117 z109 z110 step109 (PivotSteps.append 14872 mask 11 14106 z110 z111 step110 (PivotSteps.append 14872 mask 11 14095 z111 z112 step111 (PivotSteps.append 14872 mask 11 14084 z112 z113 step112 (PivotSteps.append 14872 mask 11 14073 z113 z114 step113 (PivotSteps.append 14872 mask 11 14062 z114 z115 step114 (PivotSteps.append 14872 mask 11 14051 z115 z116 step115 (PivotSteps.append 14872 mask 11 14040 z116 z117 step116 (PivotSteps.append 14872 mask 11 14029 z117 z118 step117 (PivotSteps.append 14872 mask 11 14018 z118 z119 step118 (PivotSteps.append 14872 mask 11 14007 z119 z120 step119 (PivotSteps.append 14872 mask 11 13996 z120 z121 step120 (PivotSteps.append 14872 mask 11 13985 z121 z122 step121 (PivotSteps.append 14872 mask 11 13974 z122 z123 step122 (PivotSteps.append 14872 mask 11 13963 z123 z124 step123 (PivotSteps.append 14872 mask 11 13952 z124 z125 step124 (PivotSteps.append 14872 mask 11 13941 z125 z126 step125 (PivotSteps.append 14872 mask 11 13930 z126 z127 step126 (PivotSteps.append 14872 mask 11 13919 z127 z128 step127 (PivotSteps.append 14872 mask 11 13908 z128 z129 step128 (PivotSteps.append 14872 mask 11 13897 z129 z130 step129 (PivotSteps.append 14872 mask 11 13886 z130 z131 step130 (PivotSteps.append 14872 mask 11 13875 z131 z132 step131 (PivotSteps.append 14872 mask 11 13864 z132 z133 step132 (PivotSteps.append 14872 mask 11 13853 z133 z134 step133 (PivotSteps.append 14872 mask 11 13842 z134 z135 step134 (PivotSteps.append 14872 mask 11 13831 z135 z136 step135 (PivotSteps.append 14872 mask 11 13820 z136 z137 step136 (PivotSteps.append 14872 mask 11 13809 z137 z138 step137 (PivotSteps.append 14872 mask 11 13798 z138 z139 step138 (PivotSteps.append 14872 mask 11 13787 z139 z140 step139 (PivotSteps.append 14872 mask 11 13776 z140 z141 step140 (PivotSteps.append 14872 mask 11 13765 z141 z142 step141 (PivotSteps.append 14872 mask 11 13754 z142 z143 step142 (PivotSteps.append 14872 mask 11 13743 z143 z144 step143 (PivotSteps.append 14872 mask 11 13732 z144 z145 step144 (PivotSteps.append 14872 mask 11 13721 z145 z146 step145 (PivotSteps.append 14872 mask 11 13710 z146 z147 step146 (PivotSteps.append 14872 mask 11 13699 z147 z148 step147 (PivotSteps.append 14872 mask 11 13688 z148 z149 step148 (PivotSteps.append 14872 mask 11 13677 z149 z150 step149 (PivotSteps.append 14872 mask 11 13666 z150 z151 step150 (PivotSteps.append 14872 mask 11 13655 z151 z152 step151 (PivotSteps.append 14872 mask 11 13644 z152 z153 step152 (PivotSteps.append 14872 mask 11 13633 z153 z154 step153 (PivotSteps.append 14872 mask 11 13622 z154 z155 step154 (PivotSteps.append 14872 mask 12 13610 z155 z156 step155 (PivotSteps.append 14872 mask 12 13598 z156 z157 step156 (PivotSteps.append 14872 mask 12 13586 z157 z158 step157 (PivotSteps.append 14872 mask 12 13574 z158 z159 step158 (PivotSteps.append 14872 mask 12 13562 z159 z160 step159 (PivotSteps.append 14872 mask 12 13550 z160 z161 step160 (PivotSteps.append 14872 mask 12 13538 z161 z162 step161 (PivotSteps.append 14872 mask 12 13526 z162 z163 step162 (PivotSteps.append 14872 mask 12 13514 z163 z164 step163 (PivotSteps.append 14872 mask 12 13502 z164 z165 step164 (PivotSteps.append 14872 mask 12 13490 z165 z166 step165 (PivotSteps.append 14872 mask 12 13478 z166 z167 step166 (PivotSteps.append 14872 mask 12 13466 z167 z168 step167 (PivotSteps.append 14872 mask 12 13454 z168 z169 step168 (PivotSteps.append 14872 mask 12 13442 z169 z170 step169 (PivotSteps.append 14872 mask 12 13430 z170 z171 step170 (PivotSteps.append 14872 mask 12 13418 z171 z172 step171 (PivotSteps.append 14872 mask 12 13406 z172 z173 step172 (PivotSteps.append 14872 mask 12 13394 z173 z174 step173 (PivotSteps.append 14872 mask 12 13382 z174 z175 step174 (PivotSteps.append 14872 mask 12 13370 z175 z176 step175 (PivotSteps.append 14872 mask 12 13358 z176 z177 step176 (PivotSteps.append 14872 mask 12 13346 z177 z178 step177 (PivotSteps.append 14872 mask 12 13334 z178 z179 step178 (PivotSteps.append 14872 mask 12 13322 z179 z180 step179 (PivotSteps.append 14872 mask 12 13310 z180 z181 step180 (PivotSteps.append 14872 mask 12 13298 z181 z182 step181 (PivotSteps.append 14872 mask 12 13286 z182 z183 step182 (PivotSteps.append 14872 mask 12 13274 z183 z184 step183 (PivotSteps.append 14872 mask 12 13262 z184 z185 step184 (PivotSteps.append 14872 mask 12 13250 z185 z186 step185 (PivotSteps.append 14872 mask 12 13238 z186 z187 step186 (PivotSteps.append 14872 mask 12 13226 z187 z188 step187 (PivotSteps.append 14872 mask 12 13214 z188 z189 step188 (PivotSteps.append 14872 mask 12 13202 z189 z190 step189 (PivotSteps.append 14872 mask 12 13190 z190 z191 step190 (PivotSteps.append 14872 mask 12 13178 z191 z192 step191 (PivotSteps.append 14872 mask 12 13166 z192 z193 step192 (PivotSteps.append 14872 mask 12 13154 z193 z194 step193 (PivotSteps.append 14872 mask 12 13142 z194 z195 step194 (PivotSteps.append 14872 mask 12 13130 z195 z196 step195 (PivotSteps.append 14872 mask 12 13118 z196 z197 step196 (PivotSteps.append 14872 mask 12 13106 z197 z198 step197 (PivotSteps.append 14872 mask 12 13094 z198 z199 step198 (PivotSteps.append 14872 mask 12 13082 z199 z200 step199 (PivotSteps.append 14872 mask 12 13070 z200 z201 step200 (PivotSteps.append 14872 mask 12 13058 z201 z202 step201 (PivotSteps.append 14872 mask 12 13046 z202 z203 step202 (PivotSteps.append 14872 mask 12 13034 z203 z204 step203 (PivotSteps.append 14872 mask 12 13022 z204 z205 step204 (PivotSteps.append 14872 mask 12 13010 z205 z206 step205 (PivotSteps.append 14872 mask 12 12998 z206 z207 step206 (PivotSteps.append 14872 mask 12 12986 z207 z208 step207 (PivotSteps.append 14872 mask 12 12974 z208 z209 step208 (PivotSteps.append 14872 mask 12 12962 z209 z210 step209 (PivotSteps.append 14872 mask 12 12950 z210 z211 step210 (PivotSteps.append 14872 mask 12 12938 z211 z212 step211 (PivotSteps.append 14872 mask 12 12926 z212 z213 step212 (PivotSteps.append 14872 mask 12 12914 z213 z214 step213 (PivotSteps.append 14872 mask 12 12902 z214 z215 step214 (PivotSteps.append 14872 mask 12 12890 z215 z216 step215 (PivotSteps.append 14872 mask 12 12878 z216 z217 step216 (PivotSteps.append 14872 mask 12 12866 z217 z218 step217 (PivotSteps.append 14872 mask 12 12854 z218 z219 step218 (PivotSteps.append 14872 mask 12 12842 z219 z220 step219 (PivotSteps.append 14872 mask 12 12830 z220 z221 step220 (PivotSteps.append 14872 mask 12 12818 z221 z222 step221 (PivotSteps.append 14872 mask 12 12806 z222 z223 step222 (PivotSteps.append 14872 mask 12 12794 z223 z224 step223 (PivotSteps.append 14872 mask 12 12782 z224 z225 step224 (PivotSteps.append 14872 mask 12 12770 z225 z226 step225 (PivotSteps.append 14872 mask 12 12758 z226 z227 step226 (PivotSteps.append 14872 mask 12 12746 z227 z228 step227 (PivotSteps.append 14872 mask 12 12734 z228 z229 step228 (PivotSteps.append 14872 mask 12 12722 z229 z230 step229 (PivotSteps.append 14872 mask 12 12710 z230 z231 step230 (PivotSteps.append 14872 mask 12 12698 z231 z232 step231 (PivotSteps.append 14872 mask 12 12686 z232 z233 step232 (PivotSteps.append 14872 mask 12 12674 z233 z234 step233 (PivotSteps.append 14872 mask 12 12662 z234 z235 step234 (PivotSteps.append 14872 mask 12 12650 z235 z236 step235 (PivotSteps.append 14872 mask 12 12638 z236 z237 step236 (PivotSteps.append 14872 mask 12 12626 z237 z238 step237 (PivotSteps.append 14872 mask 12 12614 z238 z239 step238 (PivotSteps.append 14872 mask 12 12602 z239 z240 step239 (PivotSteps.append 14872 mask 12 12590 z240 z241 step240 (PivotSteps.append 14872 mask 12 12578 z241 z242 step241 (PivotSteps.append 14872 mask 13 12565 z242 z243 step242 (PivotSteps.append 14872 mask 13 12552 z243 z244 step243 (PivotSteps.append 14872 mask 13 12539 z244 z245 step244 (PivotSteps.append 14872 mask 13 12526 z245 z246 step245 (PivotSteps.append 14872 mask 13 12513 z246 z247 step246 (PivotSteps.append 14872 mask 13 12500 z247 z248 step247 (PivotSteps.append 14872 mask 13 12487 z248 z249 step248 (PivotSteps.append 14872 mask 13 12474 z249 z250 step249 (PivotSteps.append 14872 mask 13 12461 z250 z251 step250 (PivotSteps.append 14872 mask 13 12448 z251 z252 step251 (PivotSteps.append 14872 mask 13 12435 z252 z253 step252 (PivotSteps.append 14872 mask 13 12422 z253 z254 step253 (PivotSteps.append 14872 mask 13 12409 z254 z255 step254 (PivotSteps.append 14872 mask 13 12396 z255 z256 step255 (PivotSteps.append 14872 mask 13 12383 z256 z257 step256 (PivotSteps.append 14872 mask 13 12370 z257 z258 step257 (PivotSteps.append 14872 mask 13 12357 z258 z259 step258 (PivotSteps.append 14872 mask 13 12344 z259 z260 step259 (PivotSteps.append 14872 mask 13 12331 z260 z261 step260 (PivotSteps.append 14872 mask 13 12318 z261 z262 step261 (PivotSteps.append 14872 mask 13 12305 z262 z263 step262 (PivotSteps.append 14872 mask 13 12292 z263 z264 step263 (PivotSteps.append 14872 mask 13 12279 z264 z265 step264 (PivotSteps.append 14872 mask 13 12266 z265 z266 step265 (PivotSteps.append 14872 mask 13 12253 z266 z267 step266 (PivotSteps.append 14872 mask 13 12240 z267 z268 step267 (PivotSteps.append 14872 mask 13 12227 z268 z269 step268 (PivotSteps.append 14872 mask 13 12214 z269 z270 step269 (PivotSteps.append 14872 mask 13 12201 z270 z271 step270 (PivotSteps.append 14872 mask 13 12188 z271 z272 step271 (PivotSteps.append 14872 mask 13 12175 z272 z273 step272 (PivotSteps.append 14872 mask 13 12162 z273 z274 step273 (PivotSteps.append 14872 mask 13 12149 z274 z275 step274 (PivotSteps.append 14872 mask 13 12136 z275 z276 step275 (PivotSteps.append 14872 mask 13 12123 z276 z277 step276 (PivotSteps.append 14872 mask 13 12110 z277 z278 step277 (PivotSteps.append 14872 mask 13 12097 z278 z279 step278 (PivotSteps.append 14872 mask 13 12084 z279 z280 step279 (PivotSteps.append 14872 mask 13 12071 z280 z281 step280 (PivotSteps.append 14872 mask 13 12058 z281 z282 step281 (PivotSteps.append 14872 mask 13 12045 z282 z283 step282 (PivotSteps.append 14872 mask 13 12032 z283 z284 step283 (PivotSteps.append 14872 mask 13 12019 z284 z285 step284 (PivotSteps.append 14872 mask 13 12006 z285 z286 step285 (PivotSteps.append 14872 mask 13 11993 z286 z287 step286 (PivotSteps.append 14872 mask 13 11980 z287 z288 step287 (PivotSteps.append 14872 mask 13 11967 z288 z289 step288 (PivotSteps.append 14872 mask 13 11954 z289 z290 step289 (PivotSteps.append 14872 mask 13 11941 z290 z291 step290 (PivotSteps.append 14872 mask 13 11928 z291 z292 step291 (PivotSteps.append 14872 mask 13 11915 z292 z293 step292 (PivotSteps.append 14872 mask 13 11902 z293 z294 step293 (PivotSteps.append 14872 mask 13 11889 z294 z295 step294 (PivotSteps.append 14872 mask 13 11876 z295 z296 step295 (PivotSteps.append 14872 mask 13 11863 z296 z297 step296 (PivotSteps.append 14872 mask 13 11850 z297 z298 step297 (PivotSteps.append 14872 mask 13 11837 z298 z299 step298 (PivotSteps.append 14872 mask 13 11824 z299 z300 step299 (PivotSteps.append 14872 mask 13 11811 z300 z301 step300 (PivotSteps.append 14872 mask 13 11798 z301 z302 step301 (PivotSteps.append 14872 mask 13 11785 z302 z303 step302 (PivotSteps.append 14872 mask 13 11772 z303 z304 step303 (PivotSteps.append 14872 mask 13 11759 z304 z305 step304 (PivotSteps.append 14872 mask 13 11746 z305 z306 step305 (PivotSteps.append 14872 mask 13 11733 z306 z307 step306 (PivotSteps.append 14872 mask 13 11720 z307 z308 step307 (PivotSteps.append 14872 mask 13 11707 z308 z309 step308 (PivotSteps.append 14872 mask 13 11694 z309 z310 step309 (PivotSteps.append 14872 mask 13 11681 z310 z311 step310 (PivotSteps.append 14872 mask 14 11667 z311 z312 step311 (PivotSteps.append 14872 mask 14 11653 z312 z313 step312 (PivotSteps.append 14872 mask 14 11639 z313 z314 step313 (PivotSteps.append 14872 mask 14 11625 z314 z315 step314 (PivotSteps.append 14872 mask 14 11611 z315 z316 step315 (PivotSteps.append 14872 mask 14 11597 z316 z317 step316 (PivotSteps.append 14872 mask 14 11583 z317 z318 step317 (PivotSteps.append 14872 mask 14 11569 z318 z319 step318 (PivotSteps.append 14872 mask 14 11555 z319 z320 step319 (PivotSteps.append 14872 mask 14 11541 z320 z321 step320 (PivotSteps.append 14872 mask 14 11527 z321 z322 step321 (PivotSteps.append 14872 mask 14 11513 z322 z323 step322 (PivotSteps.append 14872 mask 14 11499 z323 z324 step323 (PivotSteps.append 14872 mask 14 11485 z324 z325 step324 (PivotSteps.append 14872 mask 14 11471 z325 z326 step325 (PivotSteps.append 14872 mask 14 11457 z326 z327 step326 (PivotSteps.append 14872 mask 14 11443 z327 z328 step327 (PivotSteps.append 14872 mask 14 11429 z328 z329 step328 (PivotSteps.append 14872 mask 14 11415 z329 z330 step329 (PivotSteps.append 14872 mask 14 11401 z330 z331 step330 (PivotSteps.append 14872 mask 14 11387 z331 z332 step331 (PivotSteps.append 14872 mask 14 11373 z332 z333 step332 (PivotSteps.append 14872 mask 14 11359 z333 z334 step333 (PivotSteps.append 14872 mask 14 11345 z334 z335 step334 (PivotSteps.append 14872 mask 14 11331 z335 z336 step335 (PivotSteps.append 14872 mask 14 11317 z336 z337 step336 (PivotSteps.append 14872 mask 14 11303 z337 z338 step337 (PivotSteps.append 14872 mask 14 11289 z338 z339 step338 (PivotSteps.append 14872 mask 14 11275 z339 z340 step339 (PivotSteps.append 14872 mask 14 11261 z340 z341 step340 (PivotSteps.append 14872 mask 14 11247 z341 z342 step341 (PivotSteps.append 14872 mask 14 11233 z342 z343 step342 (PivotSteps.append 14872 mask 14 11219 z343 z344 step343 (PivotSteps.append 14872 mask 14 11205 z344 z345 step344 (PivotSteps.append 14872 mask 14 11191 z345 z346 step345 (PivotSteps.append 14872 mask 14 11177 z346 z347 step346 (PivotSteps.append 14872 mask 14 11163 z347 z348 step347 (PivotSteps.append 14872 mask 14 11149 z348 z349 step348 (PivotSteps.append 14872 mask 14 11135 z349 z350 step349 (PivotSteps.append 14872 mask 14 11121 z350 z351 step350 (PivotSteps.append 14872 mask 14 11107 z351 z352 step351 (PivotSteps.append 14872 mask 14 11093 z352 z353 step352 (PivotSteps.append 14872 mask 14 11079 z353 z354 step353 (PivotSteps.append 14872 mask 14 11065 z354 z355 step354 (PivotSteps.append 14872 mask 14 11051 z355 z356 step355 (PivotSteps.append 14872 mask 14 11037 z356 z357 step356 (PivotSteps.append 14872 mask 14 11023 z357 z358 step357 (PivotSteps.append 14872 mask 14 11009 z358 z359 step358 (PivotSteps.append 14872 mask 14 10995 z359 z360 step359 (PivotSteps.append 14872 mask 14 10981 z360 z361 step360 (PivotSteps.append 14872 mask 14 10967 z361 z362 step361 (PivotSteps.append 14872 mask 14 10953 z362 z363 step362 (PivotSteps.append 14872 mask 14 10939 z363 z364 step363 (PivotSteps.append 14872 mask 14 10925 z364 z365 step364 (PivotSteps.append 14872 mask 14 10911 z365 z366 step365 (PivotSteps.append 14872 mask 14 10897 z366 z367 step366 (PivotSteps.append 14872 mask 15 10882 z367 z368 step367 (PivotSteps.append 14872 mask 15 10867 z368 z369 step368 (PivotSteps.append 14872 mask 15 10852 z369 z370 step369 (PivotSteps.append 14872 mask 15 10837 z370 z371 step370 (PivotSteps.append 14872 mask 15 10822 z371 z372 step371 (PivotSteps.append 14872 mask 15 10807 z372 z373 step372 (PivotSteps.append 14872 mask 15 10792 z373 z374 step373 (PivotSteps.append 14872 mask 15 10777 z374 z375 step374 (PivotSteps.append 14872 mask 15 10762 z375 z376 step375 (PivotSteps.append 14872 mask 15 10747 z376 z377 step376 (PivotSteps.append 14872 mask 15 10732 z377 z378 step377 (PivotSteps.append 14872 mask 15 10717 z378 z379 step378 (PivotSteps.append 14872 mask 15 10702 z379 z380 step379 (PivotSteps.append 14872 mask 15 10687 z380 z381 step380 (PivotSteps.append 14872 mask 15 10672 z381 z382 step381 (PivotSteps.append 14872 mask 15 10657 z382 z383 step382 (PivotSteps.append 14872 mask 15 10642 z383 z384 step383 (PivotSteps.append 14872 mask 15 10627 z384 z385 step384 (PivotSteps.append 14872 mask 15 10612 z385 z386 step385 (PivotSteps.append 14872 mask 15 10597 z386 z387 step386 (PivotSteps.append 14872 mask 15 10582 z387 z388 step387 (PivotSteps.append 14872 mask 15 10567 z388 z389 step388 (PivotSteps.append 14872 mask 15 10552 z389 z390 step389 (PivotSteps.append 14872 mask 15 10537 z390 z391 step390 (PivotSteps.append 14872 mask 15 10522 z391 z392 step391 (PivotSteps.append 14872 mask 15 10507 z392 z393 step392 (PivotSteps.append 14872 mask 15 10492 z393 z394 step393 (PivotSteps.append 14872 mask 15 10477 z394 z395 step394 (PivotSteps.append 14872 mask 15 10462 z395 z396 step395 (PivotSteps.append 14872 mask 15 10447 z396 z397 step396 (PivotSteps.append 14872 mask 15 10432 z397 z398 step397 (PivotSteps.append 14872 mask 15 10417 z398 z399 step398 (PivotSteps.append 14872 mask 15 10402 z399 z400 step399 (PivotSteps.append 14872 mask 15 10387 z400 z401 step400 (PivotSteps.append 14872 mask 15 10372 z401 z402 step401 (PivotSteps.append 14872 mask 15 10357 z402 z403 step402 (PivotSteps.append 14872 mask 15 10342 z403 z404 step403 (PivotSteps.append 14872 mask 15 10327 z404 z405 step404 (PivotSteps.append 14872 mask 15 10312 z405 z406 step405 (PivotSteps.append 14872 mask 15 10297 z406 z407 step406 (PivotSteps.append 14872 mask 15 10282 z407 z408 step407 (PivotSteps.append 14872 mask 15 10267 z408 z409 step408 (PivotSteps.append 14872 mask 15 10252 z409 z410 step409 (PivotSteps.append 14872 mask 15 10237 z410 z411 step410 (PivotSteps.append 14872 mask 15 10222 z411 z412 step411 (PivotSteps.append 14872 mask 16 10206 z412 z413 step412 (PivotSteps.append 14872 mask 16 10190 z413 z414 step413 (PivotSteps.append 14872 mask 16 10174 z414 z415 step414 (PivotSteps.append 14872 mask 16 10158 z415 z416 step415 (PivotSteps.append 14872 mask 16 10142 z416 z417 step416 (PivotSteps.append 14872 mask 16 10126 z417 z418 step417 (PivotSteps.append 14872 mask 16 10110 z418 z419 step418 (PivotSteps.append 14872 mask 16 10094 z419 z420 step419 (PivotSteps.append 14872 mask 16 10078 z420 z421 step420 (PivotSteps.append 14872 mask 16 10062 z421 z422 step421 (PivotSteps.append 14872 mask 16 10046 z422 z423 step422 (PivotSteps.append 14872 mask 16 10030 z423 z424 step423 (PivotSteps.append 14872 mask 16 10014 z424 z425 step424 (PivotSteps.append 14872 mask 16 9998 z425 z426 step425 (PivotSteps.append 14872 mask 16 9982 z426 z427 step426 (PivotSteps.append 14872 mask 16 9966 z427 z428 step427 (PivotSteps.append 14872 mask 16 9950 z428 z429 step428 (PivotSteps.append 14872 mask 16 9934 z429 z430 step429 (PivotSteps.append 14872 mask 16 9918 z430 z431 step430 (PivotSteps.append 14872 mask 16 9902 z431 z432 step431 (PivotSteps.append 14872 mask 16 9886 z432 z433 step432 (PivotSteps.append 14872 mask 16 9870 z433 z434 step433 (PivotSteps.append 14872 mask 16 9854 z434 z435 step434 (PivotSteps.append 14872 mask 16 9838 z435 z436 step435 (PivotSteps.append 14872 mask 16 9822 z436 z437 step436 (PivotSteps.append 14872 mask 16 9806 z437 z438 step437 (PivotSteps.append 14872 mask 16 9790 z438 z439 step438 (PivotSteps.append 14872 mask 16 9774 z439 z440 step439 (PivotSteps.append 14872 mask 16 9758 z440 z441 step440 (PivotSteps.append 14872 mask 16 9742 z441 z442 step441 (PivotSteps.append 14872 mask 16 9726 z442 z443 step442 (PivotSteps.append 14872 mask 16 9710 z443 z444 step443 (PivotSteps.append 14872 mask 16 9694 z444 z445 step444 (PivotSteps.append 14872 mask 16 9678 z445 z446 step445 (PivotSteps.append 14872 mask 16 9662 z446 z447 step446 (PivotSteps.append 14872 mask 16 9646 z447 z448 step447 (PivotSteps.append 14872 mask 16 9630 z448 z449 step448 (PivotSteps.append 14872 mask 16 9614 z449 z450 step449 (PivotSteps.append 14872 mask 17 9597 z450 z451 step450 (PivotSteps.append 14872 mask 17 9580 z451 z452 step451 (PivotSteps.append 14872 mask 17 9563 z452 z453 step452 (PivotSteps.append 14872 mask 17 9546 z453 z454 step453 (PivotSteps.append 14872 mask 17 9529 z454 z455 step454 (PivotSteps.append 14872 mask 17 9512 z455 z456 step455 (PivotSteps.append 14872 mask 17 9495 z456 z457 step456 (PivotSteps.append 14872 mask 17 9478 z457 z458 step457 (PivotSteps.append 14872 mask 17 9461 z458 z459 step458 (PivotSteps.append 14872 mask 17 9444 z459 z460 step459 (PivotSteps.append 14872 mask 17 9427 z460 z461 step460 (PivotSteps.append 14872 mask 17 9410 z461 z462 step461 (PivotSteps.append 14872 mask 17 9393 z462 z463 step462 (PivotSteps.append 14872 mask 17 9376 z463 z464 step463 (PivotSteps.append 14872 mask 17 9359 z464 z465 step464 (PivotSteps.append 14872 mask 17 9342 z465 z466 step465 (PivotSteps.append 14872 mask 17 9325 z466 z467 step466 (PivotSteps.append 14872 mask 17 9308 z467 z468 step467 (PivotSteps.append 14872 mask 17 9291 z468 z469 step468 (PivotSteps.append 14872 mask 17 9274 z469 z470 step469 (PivotSteps.append 14872 mask 17 9257 z470 z471 step470 (PivotSteps.append 14872 mask 17 9240 z471 z472 step471 (PivotSteps.append 14872 mask 17 9223 z472 z473 step472 (PivotSteps.append 14872 mask 17 9206 z473 z474 step473 (PivotSteps.append 14872 mask 17 9189 z474 z475 step474 (PivotSteps.append 14872 mask 17 9172 z475 z476 step475 (PivotSteps.append 14872 mask 17 9155 z476 z477 step476 (PivotSteps.append 14872 mask 17 9138 z477 z478 step477 (PivotSteps.append 14872 mask 17 9121 z478 z479 step478 (PivotSteps.append 14872 mask 17 9104 z479 z480 step479 (PivotSteps.append 14872 mask 17 9087 z480 z481 step480 (PivotSteps.append 14872 mask 18 9069 z481 z482 step481 (PivotSteps.append 14872 mask 18 9051 z482 z483 step482 (PivotSteps.append 14872 mask 18 9033 z483 z484 step483 (PivotSteps.append 14872 mask 18 9015 z484 z485 step484 (PivotSteps.append 14872 mask 18 8997 z485 z486 step485 (PivotSteps.append 14872 mask 18 8979 z486 z487 step486 (PivotSteps.append 14872 mask 18 8961 z487 z488 step487 (PivotSteps.append 14872 mask 18 8943 z488 z489 step488 (PivotSteps.append 14872 mask 18 8925 z489 z490 step489 (PivotSteps.append 14872 mask 18 8907 z490 z491 step490 (PivotSteps.append 14872 mask 18 8889 z491 z492 step491 (PivotSteps.append 14872 mask 18 8871 z492 z493 step492 (PivotSteps.append 14872 mask 18 8853 z493 z494 step493 (PivotSteps.append 14872 mask 18 8835 z494 z495 step494 (PivotSteps.append 14872 mask 18 8817 z495 z496 step495 (PivotSteps.append 14872 mask 18 8799 z496 z497 step496 (PivotSteps.append 14872 mask 18 8781 z497 z498 step497 (PivotSteps.append 14872 mask 18 8763 z498 z499 step498 (PivotSteps.append 14872 mask 18 8745 z499 z500 step499 (PivotSteps.append 14872 mask 18 8727 z500 z501 step500 (PivotSteps.append 14872 mask 18 8709 z501 z502 step501 (PivotSteps.append 14872 mask 18 8691 z502 z503 step502 (PivotSteps.append 14872 mask 18 8673 z503 z504 step503 (PivotSteps.append 14872 mask 18 8655 z504 z505 step504 (PivotSteps.append 14872 mask 18 8637 z505 z506 step505 (PivotSteps.append 14872 mask 18 8619 z506 z507 step506 (PivotSteps.append 14872 mask 18 8601 z507 z508 step507 (PivotSteps.append 14872 mask 19 8582 z508 z509 step508 (PivotSteps.append 14872 mask 19 8563 z509 z510 step509 (PivotSteps.append 14872 mask 19 8544 z510 z511 step510 (PivotSteps.append 14872 mask 19 8525 z511 z512 step511 (PivotSteps.append 14872 mask 19 8506 z512 z513 step512 (PivotSteps.append 14872 mask 19 8487 z513 z514 step513 (PivotSteps.append 14872 mask 19 8468 z514 z515 step514 (PivotSteps.append 14872 mask 19 8449 z515 z516 step515 (PivotSteps.append 14872 mask 19 8430 z516 z517 step516 (PivotSteps.append 14872 mask 19 8411 z517 z518 step517 (PivotSteps.append 14872 mask 19 8392 z518 z519 step518 (PivotSteps.append 14872 mask 19 8373 z519 z520 step519 (PivotSteps.append 14872 mask 19 8354 z520 z521 step520 (PivotSteps.append 14872 mask 19 8335 z521 z522 step521 (PivotSteps.append 14872 mask 19 8316 z522 z523 step522 (PivotSteps.append 14872 mask 19 8297 z523 z524 step523 (PivotSteps.append 14872 mask 19 8278 z524 z525 step524 (PivotSteps.append 14872 mask 19 8259 z525 z526 step525 (PivotSteps.append 14872 mask 19 8240 z526 z527 step526 (PivotSteps.append 14872 mask 19 8221 z527 z528 step527 (PivotSteps.append 14872 mask 19 8202 z528 z529 step528 (PivotSteps.append 14872 mask 19 8183 z529 z530 step529 (PivotSteps.append 14872 mask 19 8164 z530 z531 step530 (PivotSteps.append 14872 mask 20 8144 z531 z532 step531 (PivotSteps.append 14872 mask 20 8124 z532 z533 step532 (PivotSteps.append 14872 mask 20 8104 z533 z534 step533 (PivotSteps.append 14872 mask 20 8084 z534 z535 step534 (PivotSteps.append 14872 mask 20 8064 z535 z536 step535 (PivotSteps.append 14872 mask 20 8044 z536 z537 step536 (PivotSteps.append 14872 mask 20 8024 z537 z538 step537 (PivotSteps.append 14872 mask 20 8004 z538 z539 step538 (PivotSteps.append 14872 mask 20 7984 z539 z540 step539 (PivotSteps.append 14872 mask 20 7964 z540 z541 step540 (PivotSteps.append 14872 mask 20 7944 z541 z542 step541 (PivotSteps.append 14872 mask 20 7924 z542 z543 step542 (PivotSteps.append 14872 mask 20 7904 z543 z544 step543 (PivotSteps.append 14872 mask 20 7884 z544 z545 step544 (PivotSteps.append 14872 mask 20 7864 z545 z546 step545 (PivotSteps.append 14872 mask 20 7844 z546 z547 step546 (PivotSteps.append 14872 mask 20 7824 z547 z548 step547 (PivotSteps.append 14872 mask 20 7804 z548 z549 step548 (PivotSteps.append 14872 mask 20 7784 z549 z550 step549 (PivotSteps.append 14872 mask 21 7763 z550 z551 step550 (PivotSteps.append 14872 mask 21 7742 z551 z552 step551 (PivotSteps.append 14872 mask 21 7721 z552 z553 step552 (PivotSteps.append 14872 mask 21 7700 z553 z554 step553 (PivotSteps.append 14872 mask 21 7679 z554 z555 step554 (PivotSteps.append 14872 mask 21 7658 z555 z556 step555 (PivotSteps.append 14872 mask 21 7637 z556 z557 step556 (PivotSteps.append 14872 mask 21 7616 z557 z558 step557 (PivotSteps.append 14872 mask 21 7595 z558 z559 step558 (PivotSteps.append 14872 mask 21 7574 z559 z560 step559 (PivotSteps.append 14872 mask 21 7553 z560 z561 step560 (PivotSteps.append 14872 mask 21 7532 z561 z562 step561 (PivotSteps.append 14872 mask 21 7511 z562 z563 step562 (PivotSteps.append 14872 mask 21 7490 z563 z564 step563 (PivotSteps.append 14872 mask 21 7469 z564 z565 step564 (PivotSteps.append 14872 mask 21 7448 z565 z566 step565 (PivotSteps.append 14872 mask 21 7427 z566 z567 step566 (PivotSteps.append 14872 mask 22 7405 z567 z568 step567 (PivotSteps.append 14872 mask 22 7383 z568 z569 step568 (PivotSteps.append 14872 mask 22 7361 z569 z570 step569 (PivotSteps.append 14872 mask 22 7339 z570 z571 step570 (PivotSteps.append 14872 mask 22 7317 z571 z572 step571 (PivotSteps.append 14872 mask 22 7295 z572 z573 step572 (PivotSteps.append 14872 mask 22 7273 z573 z574 step573 (PivotSteps.append 14872 mask 22 7251 z574 z575 step574 (PivotSteps.append 14872 mask 22 7229 z575 z576 step575 (PivotSteps.append 14872 mask 22 7207 z576 z577 step576 (PivotSteps.append 14872 mask 22 7185 z577 z578 step577 (PivotSteps.append 14872 mask 22 7163 z578 z579 step578 (PivotSteps.append 14872 mask 22 7141 z579 z580 step579 (PivotSteps.append 14872 mask 22 7119 z580 z581 step580 (PivotSteps.append 14872 mask 22 7097 z581 z582 step581 (PivotSteps.append 14872 mask 23 7074 z582 z583 step582 (PivotSteps.append 14872 mask 23 7051 z583 z584 step583 (PivotSteps.append 14872 mask 23 7028 z584 z585 step584 (PivotSteps.append 14872 mask 23 7005 z585 z586 step585 (PivotSteps.append 14872 mask 23 6982 z586 z587 step586 (PivotSteps.append 14872 mask 23 6959 z587 z588 step587 (PivotSteps.append 14872 mask 23 6936 z588 z589 step588 (PivotSteps.append 14872 mask 23 6913 z589 z590 step589 (PivotSteps.append 14872 mask 23 6890 z590 z591 step590 (PivotSteps.append 14872 mask 23 6867 z591 z592 step591 (PivotSteps.append 14872 mask 23 6844 z592 z593 step592 (PivotSteps.append 14872 mask 23 6821 z593 z594 step593 (PivotSteps.append 14872 mask 23 6798 z594 z595 step594 (PivotSteps.append 14872 mask 24 6774 z595 z596 step595 (PivotSteps.append 14872 mask 24 6750 z596 z597 step596 (PivotSteps.append 14872 mask 24 6726 z597 z598 step597 (PivotSteps.append 14872 mask 24 6702 z598 z599 step598 (PivotSteps.append 14872 mask 24 6678 z599 z600 step599 (PivotSteps.append 14872 mask 24 6654 z600 z601 step600 (PivotSteps.append 14872 mask 24 6630 z601 z602 step601 (PivotSteps.append 14872 mask 24 6606 z602 z603 step602 (PivotSteps.append 14872 mask 24 6582 z603 z604 step603 (PivotSteps.append 14872 mask 24 6558 z604 z605 step604 (PivotSteps.append 14872 mask 24 6534 z605 z606 step605 (PivotSteps.append 14872 mask 25 6509 z606 z607 step606 (PivotSteps.append 14872 mask 25 6484 z607 z608 step607 (PivotSteps.append 14872 mask 25 6459 z608 z609 step608 (PivotSteps.append 14872 mask 25 6434 z609 z610 step609 (PivotSteps.append 14872 mask 25 6409 z610 z611 step610 (PivotSteps.append 14872 mask 25 6384 z611 z612 step611 (PivotSteps.append 14872 mask 25 6359 z612 z613 step612 (PivotSteps.append 14872 mask 25 6334 z613 z614 step613 (PivotSteps.append 14872 mask 25 6309 z614 z615 step614 (PivotSteps.append 14872 mask 25 6284 z615 z616 step615 (PivotSteps.append 14872 mask 26 6258 z616 z617 step616 (PivotSteps.append 14872 mask 26 6232 z617 z618 step617 (PivotSteps.append 14872 mask 26 6206 z618 z619 step618 (PivotSteps.append 14872 mask 26 6180 z619 z620 step619 (PivotSteps.append 14872 mask 26 6154 z620 z621 step620 (PivotSteps.append 14872 mask 26 6128 z621 z622 step621 (PivotSteps.append 14872 mask 26 6102 z622 z623 step622 (PivotSteps.append 14872 mask 26 6076 z623 z624 step623 (PivotSteps.append 14872 mask 26 6050 z624 z625 step624 (PivotSteps.append 14872 mask 27 6023 z625 z626 step625 (PivotSteps.append 14872 mask 27 5996 z626 z627 step626 (PivotSteps.append 14872 mask 27 5969 z627 z628 step627 (PivotSteps.append 14872 mask 27 5942 z628 z629 step628 (PivotSteps.append 14872 mask 27 5915 z629 z630 step629 (PivotSteps.append 14872 mask 27 5888 z630 z631 step630 (PivotSteps.append 14872 mask 27 5861 z631 z632 step631 (PivotSteps.append 14872 mask 27 5834 z632 z633 step632 (PivotSteps.append 14872 mask 28 5806 z633 z634 step633 (PivotSteps.append 14872 mask 28 5778 z634 z635 step634 (PivotSteps.append 14872 mask 28 5750 z635 z636 step635 (PivotSteps.append 14872 mask 28 5722 z636 z637 step636 (PivotSteps.append 14872 mask 28 5694 z637 z638 step637 (PivotSteps.append 14872 mask 28 5666 z638 z639 step638 (PivotSteps.append 14872 mask 28 5638 z639 z640 step639 (PivotSteps.append 14872 mask 29 5609 z640 z641 step640 (PivotSteps.append 14872 mask 29 5580 z641 z642 step641 (PivotSteps.append 14872 mask 29 5551 z642 z643 step642 (PivotSteps.append 14872 mask 29 5522 z643 z644 step643 (PivotSteps.append 14872 mask 29 5493 z644 z645 step644 (PivotSteps.append 14872 mask 29 5464 z645 z646 step645 (PivotSteps.append 14872 mask 29 5435 z646 z647 step646 (PivotSteps.append 14872 mask 30 5405 z647 z648 step647 (PivotSteps.append 14872 mask 30 5375 z648 z649 step648 (PivotSteps.append 14872 mask 30 5345 z649 z650 step649 (PivotSteps.append 14872 mask 30 5315 z650 z651 step650 (PivotSteps.append 14872 mask 30 5285 z651 z652 step651 (PivotSteps.append 14872 mask 30 5255 z652 z653 step652 (PivotSteps.append 14872 mask 31 5224 z653 z654 step653 (PivotSteps.append 14872 mask 31 5193 z654 z655 step654 (PivotSteps.append 14872 mask 31 5162 z655 z656 step655 (PivotSteps.append 14872 mask 31 5131 z656 z657 step656 (PivotSteps.append 14872 mask 31 5100 z657 z658 step657 (PivotSteps.append 14872 mask 32 5068 z658 z659 step658 (PivotSteps.append 14872 mask 32 5036 z659 z660 step659 (PivotSteps.append 14872 mask 32 5004 z660 z661 step660 (PivotSteps.append 14872 mask 32 4972 z661 z662 step661 (PivotSteps.append 14872 mask 32 4940 z662 z663 step662 (PivotSteps.append 14872 mask 33 4907 z663 z664 step663 (PivotSteps.append 14872 mask 33 4874 z664 z665 step664 (PivotSteps.append 14872 mask 33 4841 z665 z666 step665 (PivotSteps.append 14872 mask 33 4808 z666 z667 step666 (PivotSteps.append 14872 mask 34 4774 z667 z668 step667 (PivotSteps.append 14872 mask 34 4740 z668 z669 step668 (PivotSteps.append 14872 mask 34 4706 z669 z670 step669 (PivotSteps.append 14872 mask 34 4672 z670 z671 step670 (PivotSteps.append 14872 mask 35 4637 z671 z672 step671 (PivotSteps.append 14872 mask 35 4602 z672 z673 step672 (PivotSteps.append 14872 mask 35 4567 z673 z674 step673 (PivotSteps.append 14872 mask 35 4532 z674 z675 step674 (PivotSteps.append 14872 mask 36 4496 z675 z676 step675 (PivotSteps.append 14872 mask 36 4460 z676 z677 step676 (PivotSteps.append 14872 mask 36 4424 z677 z678 step677 (PivotSteps.append 14872 mask 36 4388 z678 z679 step678 (PivotSteps.append 14872 mask 37 4351 z679 z680 step679 (PivotSteps.append 14872 mask 37 4314 z680 z681 step680 (PivotSteps.append 14872 mask 37 4277 z681 z682 step681 (PivotSteps.append 14872 mask 38 4239 z682 z683 step682 (PivotSteps.append 14872 mask 38 4201 z683 z684 step683 (PivotSteps.append 14872 mask 38 4163 z684 z685 step684 (PivotSteps.append 14872 mask 39 4124 z685 z686 step685 (PivotSteps.append 14872 mask 39 4085 z686 z687 step686 (PivotSteps.append 14872 mask 40 4045 z687 z688 step687 (PivotSteps.append 14872 mask 40 4005 z688 z689 step688 (PivotSteps.append 14872 mask 40 3965 z689 z690 step689 (PivotSteps.append 14872 mask 41 3924 z690 z691 step690 (PivotSteps.append 14872 mask 41 3883 z691 z692 step691 (PivotSteps.append 14872 mask 42 3841 z692 z693 step692 (PivotSteps.append 14872 mask 42 3799 z693 z694 step693 (PivotSteps.append 14872 mask 43 3756 z694 z695 step694 (PivotSteps.append 14872 mask 43 3713 z695 z696 step695 (PivotSteps.append 14872 mask 44 3669 z696 z697 step696 (PivotSteps.append 14872 mask 44 3625 z697 z698 step697 (PivotSteps.append 14872 mask 45 3580 z698 z699 step698 (PivotSteps.append 14872 mask 45 3535 z699 z700 step699 (PivotSteps.append 14872 mask 46 3489 z700 z701 step700 (PivotSteps.append 14872 mask 46 3443 z701 z702 step701 (PivotSteps.append 14872 mask 47 3396 z702 z703 step702 (PivotSteps.append 14872 mask 48 3348 z703 z704 step703 (PivotSteps.append 14872 mask 48 3300 z704 z705 step704 (PivotSteps.append 14872 mask 49 3251 z705 z706 step705 (PivotSteps.append 14872 mask 50 3201 z706 z707 step706 (PivotSteps.append 14872 mask 51 3150 z707 z708 step707 (PivotSteps.append 14872 mask 51 3099 z708 z709 step708 (PivotSteps.append 14872 mask 52 3047 z709 z710 step709 (PivotSteps.append 14872 mask 53 2994 z710 z711 step710 (PivotSteps.append 14872 mask 54 2940 z711 z712 step711 (PivotSteps.append 14872 mask 55 2885 z712 z713 step712 (PivotSteps.append 14872 mask 56 2829 z713 z714 step713 (PivotSteps.append 14872 mask 57 2772 z714 z715 step714 (PivotSteps.append 14872 mask 59 2713 z715 z716 step715 (PivotSteps.append 14872 mask 60 2653 z716 z717 step716 (PivotSteps.append 14872 mask 61 2592 z717 z718 step717 (PivotSteps.append 14872 mask 63 2529 z718 z719 step718 (PivotSteps.append 14872 mask 64 2465 z719 z720 step719 (PivotSteps.append 14872 mask 66 2399 z720 z721 step720 (PivotSteps.append 14872 mask 68 2331 z721 z722 step721 (PivotSteps.append 14872 mask 70 2261 z722 z723 step722 (PivotSteps.append 14872 mask 72 2189 z723 z724 step723 (PivotSteps.append 14872 mask 74 2115 z724 z725 step724 (PivotSteps.append 14872 mask 77 2038 z725 z726 step725 (PivotSteps.append 14872 mask 80 1958 z726 z727 step726 (PivotSteps.append 14872 mask 83 1875 z727 z728 step727 (PivotSteps.append 14872 mask 87 1788 z728 z729 step728 (PivotSteps.append 14872 mask 91 1697 z729 z730 step729 (PivotSteps.append 14872 mask 96 1601 z730 z731 step730 (PivotSteps.append 14872 mask 102 1499 z731 z732 step731 (PivotSteps.append 14872 mask 109 1390 z732 z733 step732 (PivotSteps.append 14872 mask 117 1273 z733 z734 step733 (PivotSteps.append 14872 mask 128 1145 z734 z735 step734 (PivotSteps.append 14872 mask 142 1003 z735 z736 step735 (PivotSteps.append 14872 mask 163 840 z736 z737 step736 (PivotSteps.append 14872 mask 194 646 z737 z738 step737 (PivotSteps.append 14872 mask 253 393 z738 z739 step738 (PivotSteps.append 14872 mask 392 1 z739 z740 step739 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex14872

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness14872 : BoundedSquare 22 26 :=
  LiftTwo.bounded 22 26 Ex14872.P 15285 Ex14872.ops (by decide) (by decide) Ex14872.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness14872
