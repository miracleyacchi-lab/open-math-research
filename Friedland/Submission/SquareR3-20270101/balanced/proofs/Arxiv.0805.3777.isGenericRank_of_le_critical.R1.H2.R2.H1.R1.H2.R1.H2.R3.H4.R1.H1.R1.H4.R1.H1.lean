import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1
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

def blocks (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, s => catRows w f n s
  | k+1, n, s =>
    let u := n / 2
    blocks w f k u s + (blocks w f k (n-u) (s+u) <<< (w*u))

theorem blocks_eq (w : ℕ) (f : ℕ → ℕ) (k n s : ℕ) :
    blocks w f k n s = catRows w f n s := by
  induction k generalizing n s with
  | zero => rfl
  | succ k ih =>
    simp only [blocks,ih]
    rw [← cat_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]

def fast (a b c r : ℕ) (P : Array Point) (m op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  decide (m ≤ r*d) && sweep w (line w (r*d)) m
    (blocks w (row a b c P) 10 (r*d) 0) op 0

theorem of_fast (a b c r : ℕ) (P : Array Point) (m op : ℕ) :
    fast a b c r P m op = verify a b c r P m op := by
  simp only [fast,verify,blocks_eq]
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
    (blocks w (row a b c P) 10 (r*d) 0) op 0

theorem of_short (a b c r : ℕ) (P : Array Point) (m op : ℕ) (h : 0 < a*(b*c)) :
    short a b c r P m op = verify a b c r P m op := by
  simp only [short,verify,blocks_eq,geo_eq _ _ h]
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

theorem verify_of_pass (a b c r : ℕ) (P : Array Point) (m op : ℕ)
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c)))
    (hp : pass (a*(b*c)) (geometric (a*(b*c)) (r*(a+(b+c)))) m
      (blocks (a*(b*c)) (row a b c P) 10 (r*(a+(b+c))) 0,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex9464
def P : Array Point := #[(13836,4636233,38236520),(6312,6028011,11369893),(12419,45548394,46821658),(14586,50841939,45140145),(6891,8739215,13650929),(664,58839064,64863999),(4243,10036153,51495876),(15819,61967052,3895733),(8377,2593192,52925291),(7962,56536549,45379134),(6635,5385374,10617202),(15045,60275378,56735485),(12842,46930759,10868554),(13597,61947014,22972206),(4970,55657466,35532414),(15857,36279047,16823343),(7809,45868801,7866021),(5867,26259434,40049993),(9559,56228184,61835342),(14609,47330768,29683193),(14879,35203562,44668051),(3579,18497493,11731938),(8269,35016741,886090),(2282,54467481,31650246),(4618,15804254,45719973),(2290,57008039,27508286),(12384,14441915,60404558),(1554,60065049,38192510),(10132,45598753,58707150),(13098,39580888,34131577),(4105,55382483,61573130),(16176,63737642,20900788),(14906,28147018,43549190),(8726,38902674,23968044),(16102,18469086,26081340),(11554,30236779,56214490),(13275,33061544,44131877),(9862,44308318,16839807),(14782,43029991,10295357),(2408,66857732,37621244),(5082,46991340,46360331),(1619,61534884,834588),(11958,65931801,30732787),(1209,53239146,49766215),(14727,23982531,5306553),(13935,5527958,22542979),(11207,21765072,49594533),(5410,41123179,3066640),(7736,7740991,36528664),(9172,32644718,18849751),(1650,39397917,9048799),(5797,42288473,16114879),(7114,22499621,51148139),(5181,56712197,63963428),(10009,12776109,32334869),(10493,16309845,23637458),(14959,1087770,40945511),(3351,49089411,19319160),(15837,18189050,45191342),(9053,7860750,24105585),(7816,47334105,39612865),(7254,14794857,63545775),(14178,24968537,59857318),(8542,53323561,42530099),(4268,11440839,57295829),(1021,22316124,41679762),(13190,28597177,8881475),(15049,54755002,48024402),(8990,4173666,20823719),(15008,6751657,26039396),(231,52554194,50230038),(1529,9821952,27811121),(11792,57399730,55626724),(13765,46819885,43676655),(6535,14681646,5417237),(11637,3035607,102289),(13515,54836016,39901383),(12863,38511498,12905675),(10948,42560872,46881091),(10245,61070141,22441318),(19,62848775,10742773),(10026,35849419,16066934),(8087,40410978,14971842),(13567,45673564,42775150),(14215,4965848,30073853),(5459,1791592,25410642),(3997,8351277,47670780),(11965,42614123,58748670),(5329,12651405,45216289),(11529,40690683,38127997),(14262,55706138,58689229),(1032,38651549,27810343),(3131,8032628,2116982),(15025,26253620,26995687),(9299,6142599,58498005),(3633,24839671,47098989),(3910,55958353,38082425),(13163,65801359,28066709),(15853,7787725,51820507),(2335,2442229,44439214),(13160,40634698,47580590),(8897,1452002,3139332),(7340,13058778,11118260),(1495,64493718,29887080),(1319,65142032,4287338),(16273,12413257,17396425),(5244,48191770,47077954),(14338,8314464,10582167),(8323,32160827,29955029),(16351,14131551,35404834),(15284,48798562,59387688),(8017,53737195,32699841),(1787,4099338,60937524),(4939,62878936,37675247),(9032,45590219,40532237),(4770,1528913,50699725),(11577,36523021,4642),(2045,28562797,59315858),(8970,41647760,2611219),(5452,6811565,33190882),(13345,56096478,21873726),(15111,17442929,20941875),(8853,4697910,56219568),(3330,14819602,31332608),(15792,4829939,3345847),(9883,43414451,54294149),(8966,20203898,55211800),(9628,23507831,58721352),(4713,29264072,65375904),(7291,12100930,54520244),(1502,4096489,27859401),(9770,33798474,12616554),(13074,31348647,36813377),(6307,2642661,67069965),(5195,40029426,64628371),(9432,6772710,42485868),(3967,46930781,65670839),(4757,66319339,5601379),(3013,26258102,56200211),(3103,13378541,48691129),(13459,17457248,8759167),(3060,24062239,66224469),(541,60693165,988466),(10040,49096732,26965471),(16078,31555673,63723057),(10759,56259144,45534372),(4261,60552612,28016950),(7808,61638288,21218289)]
def ops : ℕ := 0x10000002000c0080018005002400a0010007002c00c003400f0038010fffc0110048013005c016005401a0050019006c0180074021007801c008001f008c024009c0220098029009402a00a002b00b402c00bc02e00cc03000c403500d803400c803700e3fff00e403a00f803b00f003d00fc0410108040010c044011c04801140490138046012804c012c051013c050fffc05301340520158054015c0550164058017805c0168060019005b01740630184065018806701a0069019805f01a806b01b006f01b406e01c007701c407201cc07401d4079fffc07601e007d01e807c01ec082020c07e022407f020008402040870220085021808a024408c024008f023808bfffc0930234094024809702580950260099026809e027009b02740a1027c0a002880a302940a602a40a4029c0a802ac0aa02b40ac02b80af02cc0b002c40b202d00b502e40b6fffc0ba02ec0b702f00b802f40be03040c303000c202fc0c603100c703140c903200cf03280cb03340cc03480ce0343fff03440d303540d403640dc03580d703680d8036c0dd03800df03840e303940e203780e4039c0e603ac0e803bc0e903b00f003a80f103b40ee03c80f303d40f703e00f403dbfff03e80fc03ec0f903f40fe04080ff0400101040c10604101070424108041410b0430111042810f0434110fffc11204501160438115044c119046811c045c118047411f046c11e049012004881210498123049412704a012904ac12a04b012d04b812f04cc13104c013904d013504dc13204e813604e013d04fc13bfffc14204f013e0504140050c146051014a052414c05201450544153051c150052c14dfffc14f05501520538156055c1550568158056415b058815f057015d0584163059016805a415e058016505ac167059816a05b416c05b816f05c017205c417405cc17805d8175fffc17905e817705f017f05ec17d0600181060817e061c184060c188062418f0614186062818b063018d06381900647fff0654192064c19606501970660199067019b066819e06881a5067c1a406741a006841a7068c1a806a41ac06981ab06a81ad06b81b306bc1b706c01b506c41bb06e41b806c81bffffc1b406e81bc06f81c007041c306f41b607081c407181c707141c807241ca072c1cc07401cd07481cf073bfff07441d307541d707501d607601db07681d907801de077c1dc07741e107881e307941e707901e607a01ea07a41ec07b41eb07b81ef07c81f007c41f607cc1f707e41f4fffc1f507e01fa07f41fe07f01ff07ec2020804200080c20408142070824206082020d083020a0838210083c20b0844212fffc2140854213086c2160a942a60a902a80a9c2a90ab42ae0aa82ab0abc2b00ab02b10ac82b40ad42b60adc2b90af02bb0acc2bd0ae82bf0b082b80af82c50b04217fffc2c00b102c60b302c70b0c2c90b2c2c80b342ca0b3c2d00b542d10b6c2d30b482ce0b502dc0b582d70b602dd0b67fff0b882e30b682e00b902e10b942e60b7c2e70b782e80ba82eb0bb02e90bb42ee0bbc2f00bc82f10bcc2f50bd02f60bdc2f90bec2f80bf82fa0bf42fc0bfc3000c042180c083050c0ffff0c203040c183070c2430a0c2c30d0c303100c3c3110c383120c583170c4c3180c503190c5431cfffc31a0c843200c6c31d0c8831f0c783250c8c3260c903270ca432b0ca83280cb032f0cb432e0cc43330cc83300cd83370cd03350ce033c0ce83390cf433b0cf833f0d0c219fffc3400d043440d1c3420d2c3450d203460d303510d2834d0d2434f0d383500d483540d543530d603560d5c35afffc3590d7835f0d7435b0d8435c0d883600d903630d983680d943670dac3690db436a0dbc36c0db83700dc43720dcc3740de83750dd83780de43770dec37e0dfc37c0e0821afffc3810df43840e003860e1c38f0e203830e143890e2838b0e3038d0e4838e0e403910e4c3950e503960e5c3980e6439b0e6bfff0e7039d0e7c39e0e803a10e8c3a20e903a50e983a80ea43a70eac3b10eb03ae0ea83af0ec83b00eb43b40ed83b30edc3b80ed43bb0ee43ba0ef03c00ef4222fffc3bf0ef83c20f103c30f143c10f203c90f1c3c60f2c3ca0f303cd0f443ce0f503cf0f483d90f403d70f4c3d6fffc3d50f603da0f703de0f6c3e00f743e10f7c3e80f903e30fa43e50f883e60fa83eb0fb43e70fbc3ec0fb83f20fd43f30fc03f40fc43f80fdc3f90fe83f60fec3fe100021cfffc3fc100c4010ff440510283ff10084041018408101c409102c40d103840f1030412104c411104041410604161054419105c41bfffc41a107c420107041d1084422109041e108c428109442610b042b109c42910bc42d10a842e10c043210d043610c443710e0439111443510cc43c10f4224fffc43a10f843b110043f110c44611044441108448111c44a1134449114444b113844c114844f11404531154454115ffff1158459116045b117445e116845c117c4601184462118c46411a046a119c469119846f119446d11ac46c11c046e11c447211cc47411d447611dc47811e447b11e821e11f0482fffc47d11f84811200485120c486121047f121c488122c48a1238489123048f12344911240496124c492fffc4941254498125c49b127c499126849e128449c12744a0128c4a612944a712a04a412884ab12a84ac12a44ae12b44b112c84af12c04b312d44b412e44b612ec4b712f022312fbfff12e84b812fc4bd153454913204c21300548152c54a153854f1544550153055315485581550556155c5551574559156c55afffc55f158855e158055c15845661594563159056715a456b15a056a15b056e15bc56d15c457015c857315d057915d857c15d457715ec57e15e05801318229fffc57f15e857d16105821604585162c583161858c162858816245871634590165058f16385911648593165c598166859cfffc5951674596166459f166c59e16845a316905a016a05a216945aa16985a916b05b016ac5a716b45af16c85ae16c45b416cc5b516d85b716e05b916f45bc1324225fffc5ba16f85bf17045c017085bb170c5c717145c417185cb17245ca17305c817345ce17405d1174c5cf17645d5175bfff17505d717485d817685de17705dd177c5db17905e017845e217945e717a05e317985e917b85ea17ac5ec17b45f017c85f317bc5f117d85f417d45f717e05fc1330228fffc5fa17ec5f917f45fe180060118085ff180c6041818605182460a181c60b183060d182060e183c6101848614184ffff18446151860617185861d186861918706201878621186c623189061f188862518a0626189c62918ac62a18b062d18bc62e18c063418c463218d463318e8636131c226fffc63718e063b18f463918f8640190863c190c641191863f19106471920645192464a194064b193064d19386511953fff193c652194c65519606571968656196465e197065b198065f198465d198c6691994664198866b19a866619a066719b066d19b867019cc67219bc67119d0675132822afffc67619e867819ec67c19dc67e19f46791a0c6801a0868119fc6841a286851a2468b1a1c68e1a186911a30688fffc68f1a346901a506971a4c6921a606951a646961a6869b1a7069d1a7c69e1a806a31a906a11aa06a61a886a71a946a91aa86ad1aac6ac1ac06ae1acc6af1ac46b4132c2271ac86b61adc6b8fffc6b91ad46bb1ae86bc1af86bd1b006bf1b0c6c11b086c41b146c71b186c91b286cb1b206d01b306cd1b3bfff1b3c6d21b446d41b586d31b5c6d51b686d81b646dc1b786db1b806e11b746df1b946e61b8c6e41b886e71ba46e81bac6ea1bb06ed1bbc6f31bc06f1133c22b1bd3fff1bc86f61bdc6f51be46ee1be86fd1be06fc1bf86fb1bfc7021c007031c147041c307061c047071c2470a1c2070dfffc70b1c3c7111c487101c387141c4c7161c5c71b1c607191c6871c1c5471d1c7c7201c8471e1c887241c8c7251c9c72b1ca072c1c987291cbc72d1cc0731133422dfffc7351ca87321ccc72e1cd87371cd07381ce473a1cec73c1cf873d1d087401d0c73f1d1074c1d047451d247461d2874b1d3bfff1d3c7471d347501d207521d507511d4c7591d5c7551d6075d1d687561d6c75c1d787611d7c7601d887661db076a1dbc7631d9076b1db476e1dc477013382301dcbfff1dcc7751fb07781fbc7ed1fb87f01fc47f21fcc7f41fd47f61fe07f71fe47fa1ff07ff1fec7fd20007fe2007fff2010802200c8052018807202880f2024808203480e2030811204c814202c8102048815205881b206081a205c819207081f207881d2080822208c8242084777134c22f209bfff2094829209c82a20ac82820b082d20b882f20c883020c483420d883320e083520e483a20f083e20f483ffffc8402114837210c84120ec844211884a211c842212084b2134849213085221448532138850213c856215c8552160854216885b216485c2178860218485d219477c1344234218bfff217c866218c86721a486821b086b21a886d21d086421b887021c487321bc87521c887621e887921f087721ec88121fffff220087821f487e220888322148862210888221c88c222488a222c88d224488f224088e2258892225089322548972260899226889c226c89d227c776134822e22788a022888a3fffc8a122908a522a48a6229c8aa22a08ae22b08ab22c48ad22bc8b022cc8b422d48b922c88bbfffc8b722d88bd22e08ba22f08be22fc8c223008c123108c523288c323188c9231c8c823388cc23408cf23448cb23488cd234c8d523508d6235c8d823648da23747791350231fffc8dc23788db237c8e023848e223908e323a08e523988eb23b08e723a48ed23b88ea23bc8f123c08f223cc8f523d3fff23dc8fa23d88ff23e08f923ec8fd23f0900240490323f8902241890524109072420909242890b243490c2438910244490f244891624549132464914246c774134022c245c91a247091e246091d247c9202488921248c924249bfff249c92924a092524b492e24ac92c24bc92a24c0932fffc93324c493424d893524e893724ec93924e093c24f493f24f894325049422510946251c945252094b2524950252894d250094e253c951254c94c2550952255477d1360235fffc9562564957256095a257095b257895d258095f2588961258c964259496725ac96625a896825a496d25b897025b097125c896f25d3fff25d497625cc97725e497b25f497825e897f261497c260097e260898326049872610986262c988263c989262898c264098e26449922634767130c21ffffc99326549942660997265899a2674999266c99c26789a5268899f26809a326849a726909a926b09a626b49aafffc9ab26bc9a826c09b326c49ae26c89b426d49b626e09ba26dc9b926f49bc26ec9be26fc9c027049c227149c3271c9c427189ca27249c8272c9ce27489cc273c77b135c233fffc9d027449d527349d327509db275c9dd27609d627649dc277c9de27849e227689e0278c9e427949ea279c9e8fffc9ed27989e927ac9f027bc9f127b89f627b09f227cc9f427d49f727f49f827f89f927e89fb27f0a01282c9ff2800a02280ca042814a0a2840a06281ca08283877e1354236fffca13283ca112848a152864a16285ca18287ca1a2a4ca142a40a912a50a922a54a962a64a982a5ca9b2a68a9c2a74a9e2a84aa0fffcaa22a7caa42a98aa32aa4aa82a94aaa2aacaaf2ab0aad2ac8ab72ac4ab02accab42ad8ab52ae0abd2ab8ab92aecabc2af8ac22afcac3287477f13642372b1bfff2b14aba2b00ac42b28acb2b1cac82b34acc2b24ace2b40acf2b48ad32b54ad12b50ad62b7cad72b60ad9fffcada2b80add2b70ade2b88ae12b90ae32b98ae52b9cae92ba0aec2bb4aeb2bbcaea2bb8af42bc0af12bc8af62bccafc2bdcaf82be4afb2be8afd2c00afe286c7801370238fffcb052c10aff2c04b022c0cb062c28b092c1cb0c2c20b102c2cb0e2c34b132c44b142c48b172c58b182c68b15fffcb1b2c74b192c84b1e2c88b1f2c80b242c70b272c98b232ca0b252cb0b2a2cb8b2b2cb4b302cccb312cbcb322cd0b352ce0b362ce4b3a2cecb372cf0b3d288c785136823dfffcb3e2cfcb402d14b442d08b412d20b492d18b472d2cb512d38b4c2d34b4a2d3cb522d40b532d50b552d5cb592d60b5efffcb562d84b5c2d68b5b2d88b642d7cb602d94b662d8cb682d9cb6a2da4b6b2db0b722db4b6f2db8b732dc0b712de0b742de8b7e2decb762e00b752880784138023c2df3fff2e08b792df4b812e0cb7f2e18b842e28b882e14b872e24b8b2e40b8f2e34b8c2e38b932e50b922e54b962e5ffff2e64b982e68b9b2e74ba02e70b9f2e78ba12e94ba32e90ba72e88ba82e98ba92eb0baa2eb8baf2eb4bb32ec0bb12ed0bb72ec8bb52ee0bb62ee4bba2870786138423e2ef0bbbfffcbbd2ef8bbf2f04bc42f00bc32f3cbc22f24bc62f1cbca2f20bd12f2cbcc2f34bd02f48bd42f54bce2f58bd92f63fff2f4cbda2f74bde2f80bd72f70be12f6cbe22f90be32fa4be72f98be52fa0beb2fa8bec2fb4bef2fb8bf22fccbf02fd0bfa2fd4bf12fd8bf82884787138823ffffcbfc2fecbf72ffcbfe3008bfd3000c08300cc043004c063024c053028c07302cc0c3034c0e3058c11303cc10fffcc123054c1a3050c19306cc173060c1c3078c1f3074c203084c223090c263094c2330a4c2730a0c2a30acc2f30b0c2e30c0c3130d0c3230ccc3630d4c372888788136c24030e3fff30ecc3930f0c3e30f4c3a30fcc413100c433114c463108c443130c483128c4b3124c4d3138c55313cc513140c52fffcc543158c5b315cc583168c5f3174c5c3164c533180c623194c633178c6431acc68319cc6a31a4c6d31bcc6631c0c6c31c4c7331b8c7531d8c74289078a139024231e0c7931cbfff31dcc7a31f0c7d3204c7f31f8c82320cc863200c843214c873220c8a3224c8b323cc913234c8cfffcc903248c8e3250c983268c9e3264c9b3270ca3327cca23274ca03290ca13294d3434d4d3734d8d3a34e0d3e34f4d3b34e4d3c3508d4434fcd403504ca728a4789138c241351bfff3514d43351cd483524d4b3528d4d3544d4c3540d4f3554d543538d5a354cd523558d573560d59356cd5dfffcd5c3578d60357cd693588d613590d6d35c0d65358cd673598d6a35b8d6835acd6c35c4d7335bcd7235d0d7635e4d7835d4d7c35dcd7a35f8d7b35fcca828a078b139c24335f4d81fffcd803608d883618d85360cd843624d8a362cd8e3630d8f361cd913640d923654d933634d983658d94365cd9bfffcd993668d9c3674d9e368cda4367cda23680da13698da8369cdaa3694dac36c8da936b4dab36b8db736bcdb836d4db036c4db336d0db636f0ca628a878d13a424536ecdb936e8dbdfffcdbe36fcdc23700dc13710dc33728dc53718dc93720dcb371cdcc3738dcd3748dcf3750dd13740dd33754dd6376bfff3760ddb375cddc3778de53764ddd3780de1377cde33788dea3790de73798de937acde837b4df037c8dee37c4def37b0df337d4caa2824765130421dfffc4e537d8df737d0df937e0dfc37ecdfa37f4dff380ce0137f8e003818e043814e02381ce083824e0b3828e0dfffc4e63830e113838e10383ce12384ce153860e143858e173864e1a3870e1d387ce1e3884e23386ce223880e253898e24389ce2938a0e2a38ace2d38b0cad28b078c13a0244fffce2e38c4e3238c0e2f38dce3638d0e3338d4e3838e4e3e3900e3a38f0e3d3918e3b3904e4538fce443908e473924e48392ce43fffce4d3928e4f3930e4e3948e533940e513954e563950e59395ce5b3968e583970e5d397ce5e3984e633988e603998e653990e6939a0cac28947811374239fffccb239ace6a39b0e6739bce7139b4e7039b8e7439c8e7839cce7639e4e7a39f4e7539ece7e39dce7c39fce8132d0e803a0bfff3a0ce843a18e873a14e8a3a20e8d3a24e943a38e8b3a54e8f3a30e913a40e923a4ce963a5ce993a6ce9c3a78ea03a60ea13a98e9a3a7cca928b878f13ac2473a77fff3a88ea43a8cea53aa8ea83aa4ea73ab0eb03ab4eab3abceae3ac4eb53ac8eb73acceb83ad0eb93ad8ebbfffcebc3ae8ebe3b00ec13af4ebf3b10ec23b1cec83b0cec93b14ec63b28ed43b30ecd3b2cece3b3ced13b40ed23b58ed33b68ed73b60ed53b64edb3b74cb528ac79213b824afffcedc3b84ee23b80ede3b8cee63b7cee43b9cee53ba4eea3bb0ee83bb4eee3baceef3bc0ef13bccef23bd0ef5fffcef63bdcef83be4efb3be8efd3bf8f033bfcefc3c18f013c08f053c10f003c1cf083c2cf113c24f0a3c34f163c40f123c3cf0c3c38f153c50f1a3c60cbc28bc78e13a8246fffcf173c4cf1c3c6cf193c74f1e3c7cf203c84f223c90f253c8cf263ca0f2b3ca8f2e3cbcf273ca4f303cb4f313ccffff3cc8f373cb0f343cd4f363cf4f393cecf3a3ce0f3c3cf8f413d00f423cfcf473d0cf443d20f463d24f4a3d14f4b3d38f4c3d34f4f3d40f513d5ccb328b479f13ec257fffcf533d60f563d6cf593d48f5d3d68f5c3d78f5f3d88f603f68f653d8cf613f64fdb3da4fde3d9cfd83f70fdf3f80fdd3f87fff3f88fe43f98fe53f8cfe73fa4fe83fa8feb3fb4fec3fccfee3fc0fef3fc8ff13fd0ff63fe8ff53fdcff83ff8ff93ff0ffb4000fff3d90cb728c079413c024c3ff7fff40050044008cb840150034025006401d008402d00c402900d4039010403d0164045012404d01840510154067fff405ccba407d01a406d01d407101e40810224085025408d02640a5028409102a409d02d40b102e40ad02f40c103140cd03240d103540dd0363da8cb628c87a4140025c40e504340ed038fffd03c40f903a410904040fd03d41190414111045411d049412104c412904f414104b413904d4145053414bfff4151056415d0554165058416905b417505c417905f418106441890654185063419906a41a106741ad06941b906c41b506f41c10713da0cb928d479113b424941cbfff41d107841d507341dd07641e507a41ed07c41f507e41fd081420d0804211085421d086422d08a4209088fffd089423108d4239091424108f4259092424d094425d0954261099426909b427109d42810a142790a242990a4427d0a342a90a5429d0af42a50ac3dc0cbb28c479013b0248fffcf7142ad0a842b90b042b50b142cd0b442d50b742c90b642e10b942ed0be42e90c342f10c142f50c043110bffffd0c74314f6d43090c643210ca43410c943310cb433d0d343450ce43350d4435d0d243550d843590dc43650da436d0dd43790df43810e343850e73dc8cbd28d079e13e8256fffcf7843990e543a10e443890e943b50ea43ad0ef43b10f043b90f143c90f343e50f543dd0f643e10fc43e90f4fffcf7543ed10143fd0fe440110343f510544111024429106442d108442510c4435107443d110444910e44591114451113445d1184465115446911e3dcccbf28d879313bc24bfffd11b4471121447d120448912344911274475126449512944a912844b112b44b513044b912f44d513244c513444cd13dfffd13644dd13944e113a44ed13f44f913c450d14145011424519147452d144451514e452114c4529149454114f4535152454d15145511583dd0cc528cc7a013f0258fffca43455d15d4559155456d15a457115e457d15945811614589164458d169459516745a116a459916d45ad16efffca4245b117045bd17145d517245cd17445d917845e517e45e917c460517f45dd17b460118445f51834621182461d18a4615186462518d462d18c3dd8cbe29147a113f4259fffd18f464118e464d19146491964651195465d198466519b466919d46851a2467919c468119f468d1a446991a546b51ab469ffff46a51a846b11af46a91b146b91b246c11b446d91b346d51b846e91b946dd1bc46ed1bd46f91bf47051c047091c647151c7470d1c43ddccc028e479513c424d4723fff47251cc472d1cd47291ce47451d047511d747491d347551db47651cf47591d847711dd47691de47811e247911df47851e3479ffff47991e847a51e547a91ed47b11eb47bd1f047c51f647b91fe47d11fb47f11fa48011fd480d1ff48052024815204481d1f33d50cae28307681310220481bfff4825208485120c4839211485d2154875218485921949f127d49fd27e4a052834a012844a092864a1d2854a2128a4a2ffff4a2528c4a392904a352924a452944a3d2934a612974a6929c4a6d2994a8929d4a5929f4a792a04a852a34a992a54a912a74aa121b3deccc128e079613c824efffd2a93de52aa4aad2ae4ab52ac4ac92b04ac52b44ad52b34add2ba4ad92b84ae52bb4afd2bc4b052bd4b012c2fffcf7a4af92cc4b112c54b0d2ca4b2d2c64b212ce4b1d2d54b352cf4b412d34b452d44b5d2d64b492da4b652db4b612dc4b752de4b7d2e04b8521a3df0cc329187a213f825a4b952e4fffd2e24b992e94b9d2e84bad2ed4ba92ee4bc52ec4bc92f04bbd2f54bd12f64bcd2f94bdd2f84bf12fffffd2fa4bed3004bf93014c0d3064c113024c153094c213124c313074c2930b4c3930f4c4130d4c453144c553184c4d3194c6d3164c6931e4c7521f3df8cc7291c7a313fc25b4c70f7dfffd3224c8d3204c7d3214c913254c993274ca532a4ca132d4cb13324cad32e4cbd3304cd93354ccd337fffd3393e013384cd133c4ce933b4cf93404cf533f4d053444d193424d153434d253474d293484d3934c4d5534d4d453504d3d3524d593534d5121c3e34ccf29107a5140425d325cc96fffccc4324ccc632accb03334cc83338cd13348ccc3340cd5334ccd73350cd83358cda336cce63374cebfffcce733a0cd93324caf3254c7b3184c4730b4c132fe4bdf2f14bab2e44b772d74b432ca4b0f2bd4adb2b04aa74d5d35a4d713594d6d35e4d7522e3e04ce929247a7140c25f4d83fff4d6135f4d8536b4d893634d913664da13674da536d4da936c4db93714dbd3704dcd3744dc93764dd5377fffd37a4de53784df537b4df937c4e053834e093844e013874e153864e2538d4e2138a4e2d38e4e313904e453924e513954e6938f4e4d39b4e5921e3dfccec292c7a91414261fffd39c4e5d39e4e7539f4e853a04e8d3a24e913984e953a64ea93a74eb13a84ea53ab4ec13ae4eb53b44ebd3b6fffd3b24ec53b54edd3b84ee93bb4efd3bc4f013bd4ee53be4f093c14f113c54f193c34f213c94f1d3ca4f313cf4f2d3d04f393d14f553d24f4d22f3e08ced29307a814102604f753d6fffccea4f613d44f653d74f713da4f6d3e04f793e14f913df4f893e54f8d3e64fa53e84fb13eb4fa93edfffd3f033bd3ef4fb93f44fc93f34fc53f54ff93f64fdd3f84fe93fb4fe53fd4ffd400500d4064ff14045009407501540a5021409502d40d50312203e28cee29287a6140825efffd40f503941050454135055412505941850654145069420505d422509141c5075425508d41e507d4215099428fffd42750a942950ad42c50b543150c142e50bd43250d143750cd43650e143b50e543d50f944150e943f50f144251014435115444511944751212303e2cd0129747b91454271483d449513144e514144a5135451514ffff516144b5155456515d4525151459517145a516d45f517545e518946151912325181463fffd46c51a946e51a146b51bd47051c547251b547551cd47651dd47451e147951e947b51f947c51fd4815211486521d482521520a3d98cc2287877a1358232548152148dbfff549d5235491525548952654a152b54a552a54b152e54b553054bd53354c953454c553554d953954e9537fffd22354f554054e153b54f954454f153f5505542551d545550d5465529548552554b553154d553d552554d5505539557554555452212313e40cf229207aa1418262fffd48a55615555559559556955e557555c556d5605589563557d5645585565559956755ad56855bd56955b156afffd48955b556e55c557455cd57055d557255d957755ed57855e557a55f957d55f157f5601584560d5815615582561958b561d58a5621589522d2333e30cf129387ad1424265fffd48c563158d563958f564559056495935659594565d598566959c5655599567559b567959f56855a356915a0fffd5a252355a856955a956995ad569d5aa56ad5ac56c15b156b95af56c95b356d15b556d95b856dd5ba56ed5b956f15c057095bf57055bd52392343e38cf429407ac14202645713fff570d5c857155c656f95c757255ca57315cb57395cf57415cd57595d2574d5d157555d457615d957695d7576d5ddfffd5e057795e157895e3577d5dc57995e557915e757a55e857a95eb57b15ee57bd5ed57c95f157d15f057d95f357e55fb57f95f752412373e44cf3293c7ab141c263fffd492519d466519548051f548f5245496524d494527d497527949552814a152954a252914a8528d4a6529d4adfffd4a952a94af52b9498520d469513d435506d4014f9d3cd4ecd3994dfd3654d2d3314c5d2fd4b8d2c94abd29557e95fd57d55f857fd5fc52c12393e3ccf029447ae14282664893fff52ad4ac4895602580560558014b25811606581d608580d60a583160b582560e583560f5851611584161248d54b848e3fff52e94995855616584d617586561a587561b5871618587961f588562058916275895622588d629589962d58a162f58a963352e52213e10cdc28dc79813d025058c3fff58c520b52cd62b58b963258b163858e563558d163658dd63b58e963c58f963d590563f590d6405911642591d4bb5915222fffd646592564a593d64b5931648593564e594565059496535951655595965a595d659596165c597d65e596d65d598166152d92103db8cca2898782137823afffca4d52f14bd52f9663599d6625995664599966959a966859ad66c59b566e59c567059c967359bd67459e9676fffd4bf2949678530549b59d567e59dd67b59f168159f56795a0167f5a116825a0d6865a1568b5a296895a1d68c5a356885a3968f5a45693530123a3e48cf5297c7bb145c2734899690fffd692531d6945a656955a5d69b5a696965a6169e5a716a35a9969d5a8169f5a856a25a956a75a916a9530ffff5aa12285aad6ae5aa96ac5ab56af5ac16b15ac96b45acd6b65ad56b75ae56b85af16bf5ae96bb5b016bd5af96c15b0d6c65b096c4531123c3e4cd0329807bc1460274fffd6c55b256c75b2d6cc5b216cd5b396ca5b3d6d25b456d05b516d35b556d65b656da5b5d6d85b716db5b7d6dd5b7bfff5b816e15b8d6e55b896e45b9d6e85b996ea5ba56f05bad6f35bb16ef5bb56f15bb96f25bd56f45bd96f85bdd6f95be96fb5bf16ff531923b3e54d0029707b81450270fffd6fe52d4f6b5bf57005c057035c097095c157045c197075c297085c2d70d5c397145c4570f5c317155c417125325716fffd7133db17175c6d7185c6571e5c6971c5c7d7235c817295c757225c917265c9d7335cb17285ca97315cad72d5cc972f5cd172e53512433e50cfb295c7b3143c26bfffd7305cd57375ce173a5cf97365ce573c5d097435d117465d217455d2d7475d2574c5d2974d5d4974e5d4174ffffd7545d457555d4d7565d5d7585d757595d7975f5f1175a5d717c65f1d7c55f217c95f297cb5f317cd5f397d05f457cf5f497d45f4d761534923d3e58cf7294c7af142c267fffd7625d8d7d55f697d65f5d7d85f6d7d95f817de5f717df5f857e35f897e45f957e85f997e75fa97e95fad7ed5fbffff5fb17605fb973d5fc97f15fc17f65fd57f35fe17f45fe57fa5fed7fd5ffd7fc60097fe600180560058036019804601d8086025765535923f3e60d0229787ba1458272fffd80a603580b6031812603980f60418136055814605d8196059818606981b607181d607981f609182260858206099827fffd828608d82560a582c60a982e60d982f60b583060dd83360c583460c983960d583a60e183d60ed83c60fd84061098446105769534d2403e5ccf829507b01430268fffd83e5cfca3a610d84752698466121849612d84d6131856612984f614184e614985761458596151855614d858fffd764616ca3c61754c56169860617985c61898666191861618d865619d86861a986b61b186961b986f61c586d61c187261d187661cd76853612483e68cf629847bd146427561dffff61d54c261e987b61e187d5d9987c61fd87e6201882620588362118856219888621d889622d88c622988f5d9d4d56237fff6239891625589262658906259894626d897627d898626989e627189d62818a162918a362898a762958a662a98a862a576a53292293e14cde28f479913d4251fffcf9962ad8ac34118ae62bd8b162c18b362ed8b762c98b662d18b862d58ba62e58bc62f98bf62f58c363018c23417fff3e718c163258c663298c463158c863318cd63458cb633d8ce63418d463698d2634d8d6635d8dc63618d5636d8d963798e2638176b535d23e3e6cd0629887be1468276637ffff53658dd638d8e563918e663b98e863a58ea63ad8e763b58f263b18f063c58ef63cd8f563d98f463dd8f8fffd4da63e58fc63e98fe640190664098fd64058ff6411905642990364319076425908644590b64359126439916644190f644d918645d76d536d24a3e94d0929947c11474279fffd49c47dd91447c9919646991f647591c6479921646d922648d9206495924649992764a192964a992b64c192c493124964b99365373fff64c593464cd93264e192d64d593764f193b64e593a64f593f651593e6509940650d9446505947651994b652173b52751f53d54cb1283476913142216533fff653994d653d953655194a65419576549951655595c6559958656595a656d95e6575960657d9646585969659d968fffd966658996565a996b65b197165b996f65b597065d197265cd97865d597665e597765ed97c65fd97e65e99816601982661577653752413e74cf929547b11434269537bfff5db198366119866631987662998f6621989662d990664d9926635996665198e665599866719916675999538599efffd99a666d777667d9a1668d9a066899a566919a666a19a766b19a966ad9aa66c99ad66b99b569a1a6969a9a6d69ada6e66d177953812423e78cfa29587b2143826afffd9b766d9a6c5de1a6f69c1a7169d1a7269cda7569d9a7969dda8069e1a7a69f9a7c6a09a836a11a856a25a86fffd77b66e59b36a21a8a6a2da876a31a8d6a3da916a39a906a4da926a61a9c6a51a9d6a69a966a7daa06a95a9e6a89aa76aa1aa966e177a538924f3e7cd07298c7bf146c277fffdaa15df19bf6a99aa36701aa46aa9aac6ab5ab26aadab06ad9ab46ae1ab76ab9ab96af1abd6ae9abb6b05abe6b03fff5e019bd6afdac366e9ac26b15ac46b21ac66b1dacc6b39ad56b29ad16b49ad06b4dad66b5dad46b65ad86b6dada6b79adc66ed77e537d24b3ea0d0a29987c2147827a4935adffffdadd670dae46b85ae06ba1ae66b89aeb6ba9aed6bb9aec6bbdaf26bc5af56bd1af06bd9af36bddaf8fffd24e66f9af96bedafc6be9afe6c09b046c01b066c15b086c1db096c29b0b6c31b0e6c41b126c3db0d6c45b136c51b166c55b1a66f177f53b52513e90d0d29a47c5148427d4955b1cfffdb1e6705b183eadb206c89b216c9db1f6c91b286c95b236c99b2c6ca5b2a6cadb2e6cb5b2f6cd1b36fffcfaa6709b304949b386cc9b3a6ce5b3c6cedb3e6cfdb416d01b446d15b466ccdb196bfdae56b2dab16a5da7d6d0db486d09b4a671577d53912543e9cd0c29a07c4148027c66bffff6cf57866d1db496719b4d6d31b546d39b536d41b526d55b576d69b566d61b596d6db5d6d71b606d7db615e0bfff6d799cc6711b686d89b636d91b666da9b6c6d9db6f6db5b6e6dc9b766dc1b746dddb716dcdb756de1b7d6de5b7a6e1db7b671d78153b92503e98d0829907c01470278fffdb7c5db94cc6df9b846e01b826e05b866e2db886e25b8a6e31b8f6e41b8d6e49b916e51b8e6e4db966e5db9853957906e6bfff6e6db956e89b9c6e81ba16e8dba46e9dba86ea5ba66e95baa6eadbad6ec5bac6eb9baf7ed1fb16ec1fb06ec9bb46721770533922a3e18ce128f879a13d82526739bb86ed5bb6fffdbbe6ee9bc26eedbbd6ef1bc16f01bc36efdbc46f29bcc6f15bc77ecdbce6f19bc87ed5fcafffd9cd6f3dbd06f25bd56f51bd26f2dbd66f61bd96f71bd76f69bdd6f79bdb6f7dbe17499be274a9fcb7f31fb26f81fcd6f91be3674179353b12533ea4d0b299c7c3147c27bfffdbe86fa5bee6fbdbf06f99bf16fc9bf36fd1bf57439d0f7435d107431d137455d117f3dfe47f9dfe67fa60186fdffff6fe1d147459d12745dd197461d1a7475d1b747dd2774add2c74bdfce750201b750dd287ff9fe87f41fb674ca01d7509bf6674979253bd2563eb8d0e29a87c6148827e47e7fff6fe9bfe7021d1c673dbfb7481bf97479d3074a5d2d74b9d3174d1d3574cdd377569d417511d477515d5b6751c046fabfff6ff51f87025d217009d3a74d9c0c74e1d3b7519d48752dd497529d5d75d1d5c7579d5174e5d4d754dd4c75d9c0a675d774532122c3e20ce0290079c13e02545e0d4e33eb7fff66c19d1674dbfc6ffdd4e7001c03753dd507549d54757dd607555d627585d637591d667595d673eb3fff5e514f067599e76755c0b7049c0d75a1c0e75a9d6975b9d6b75b5d6f75ddd7975d5d6c75e1d7a75fdd7c7601fe575edc0f676179153c525b3ec0d1329bc7cb149c283fffdb9e6769c067041c14676dc157059c13705dc117061c197081c1a708dc1e7071c227091c25709dc287099c29fffdc2b6771c2a6799c3070b1c3e70b5c1f7015be56f45bb76e75b836da5b4f6cd5b1b6c05ae76b35ab36a65a7f75f9fff760dc2f67a579553cd2583ebcd1029b07c8149028067a3fff75f5d847615d817609d877619d887625d8f7641d917639d947649d937655fea80020508006019800e01cfffd9ea7659d977661da17665d9b7671d9a7675d9f7679da0768dda976a2080768a04c76b201a8011feb7f45fb776ae00576b5c31680179753d12593ec4d1129b47c914942814849beb70f5c387075c3ffffdc3370b9c3270f1c407105c42710dc44711dc467115c497121c4d7139c507129c57fffdc56712dc5b4835c597169c4f70d5c1b7005be76f35bb36e65b7f6d95b4b6cc5b176bf5ae36b25aaf6a55a7b76be04d76a9c5867b979b53dd2573eccd0f29ac7c7148c27ffffda0153d579876b9a3476c1c5f76cddb176c9db476d9e2a76e5ddc7775e2b807a052814600281a604e819e066fffd4f25e15a0676d59ec7179db776f1db876e9dbb76f5dc47779ddf8206082770e04f770a01f801dfed7f4dfb9771a06878c1c5c680979953d925c3ee0d1429c07cc14a0284fffd78871817847721dc57729dc77725dcb7731dce773ddd07735dd37745dd27751dd5775ddd67789de37785de0fffdc5d5e257717795de47799deb779ddea77a1de977b1e4478b1dee77ddded776ddc1769dd8d75cdd5974fdd2577c206a78bdc6167ad79e53e92623ef8d1a29d87d214b828a5dc94d0fffdc6a67bd9ca680dc647189def718ddf177d5c6577d9df877eddfa77f9e0777fddf977f1e007805e02fffd796677d4cd67b5a04719dc6b71b9e0477f5c68780de057825e067821e0a784de0b7851e11783de1089ca25b7856021785dc6968d979a53e12633ec8d1b29dc7d314bc28b5d07fff6765c7071c5e1b71c9e167861e197849e1f7871e1d7879e1a80ede2080e603880de03680d603480ce032fffda1b71cdc7471d97407889e217895e2378b5e2478b9e317f5dfbd826a08481ce0597982025802dff1895a25578ce03f78c9c7a68d579d53e52643f00d1c29e07d414c028cfffd9f053f59f17131e295e85e3578d1c5378d9e3778e9e3978f9e3b78e1e468b75e4778f625878f1e3f8a25e455403fff5ea9a1a6775c797229e487929e497939e4b7931e4d793de527941e51794de547955e56796226f89c22578a2a0867965c77681d7a353ed25d3ed4d1529c47cd14a4285fffde617989e5f7999e5e798de677995e648155e69820e06b81b5e6a81b206f821609c834a28c8a2e28f8a8e0ce79a3fff79ede7979b5e6b79e9ec879f5e787a4a03a7fb1fd281b9fb882760888a920548b62020801a29089c625c8a9a09e7a4dc7568e179f53f125a3ed0d1229b87ca149828271effff5e71c526871c7871f1a3772f9e5d79b1e6e79f1e9479bde9779c630b8c45e7e7b262da8b663268c35ec75eaffff68799f270e5c7d7a65c5471f9e9a79c1c8d7a61ec67a05e957ef9ecb8c29e9c8b59fbb8a8a28889ba2548c920897b29c7f68e97a053fd2603ed8d1829d07d014b028868f3fff7201c817a79eac6815e80814e08d827e0b5826e0a082d20b782862a58aa60ba82e230e8c9e3128b5e33efffdc8b7239a0867d1e968029ff07b31fbc7ab603e81c9fd682e608c828a3258c4e0588b7a0248aaa29189d625d8cfe0b67ab9c9168e57ac53f92663efcd1e29e87d614c828efffd4b47219e573edd9f567cdc517231e727a7dea07a6dea27a75ecd8b162c48b0dece7f562c08afe2be8af62bc3f0bfff6875a095419c827ac9c907abdeb079fdca57a8decf7b45fc08ca23298c31ed08b6dfd88a9e28d89ce2598b060877ac5c9268ed7a5540525e3ee8d1629c87ce14a8286729ffff724de846829ca472a5a0c79dde827a0de867a15fc57fd1fda8d0232c8cadff28c3e3458d063438dce372fffda3e72ad9fa70d1caa7b4de877b81ed47a85bec7f7ded27fbe0138d0a32d8c5defa8b8e2c98aae29589da2618dd60cf7b55cac682d7ad54212653f04d1d29e47d514c428dfffd9de541dc837fe59f6790de737ace0a77bee0bb828e0bd82fded683020d682f20d1834e0ec83ae0d083a60e8fffdcd853999f77a919e17ad9ee185adefc83be0c47bf60ea83520c1829a09081da05c810a0288039ff87f79fc48b7e0f87c55cbf687d7af54292673f0cd1f29ec7d714cc28ffffda0e5e1da227199eab7215ed77b61eb47b95ee38abe00c802605789de3318d1a0618d1e34b8d6e35a8d66358fffdc8f5e29a2367f1eb57299ed97b89f007d8a0ee8369ee68dd21378d2a3308c5a1048b8a2c88aba29489ea2608d7216c7c51cad68fd7ae542d2683f10d2029f07d814d0290fffe0aa68f5cda830a0d772ba0f083b60f1835616a89ee35f83d216d8d7637a8d8616e8dde3768dee38e8dfe38cfffda20730e071725203d808e08b81820a5836e0d983ce11d8de63628d2232e8c521038b822c68ab229289e225e8e3e1707d8dca869197b154352693f14d2129f47d914d4291fffdc3a721dc8870ddc367259c95726dc84725dc987275c9972bdcc17309cc07315cc4731dcc6736dcc87365cc9fffdcdc7329cb07269c8971b5c5570edc21701dbed6f4dbb96e7db856dadb516cddb1d6c0dae96b3dab56a6da818e561387c59cf267897b0543926a3f18d2229f87da14d8292fffd4e76895ee87331f01732df027bf9eff7c0e05a8bf62fc81ea2fa8be62f88bde07b8bd62f48bce2f28bc62f05425cf5fffda4972c5e897c5dee47cc1eba7c1a11f84ea3908df23608d323328c621068b922ca8ac229689f22628bfa1717d95cce688578b53a12443e80cfc29607b4144026c7a47fff72ccce27a35e8c7a2de8a7adde887aedebd7ae5eb87af1ebe7afdec07c11f2e7cbdf327cc5f4a7d25f48fffdcdf7d90ce47cddf1d7c15ee97b71ec17aa1e8e79d1e5a7901e267831df27761dbe7691d8a75c1d5674f1d228e361397d2dcf368917b3543d26b3f1cd2329fc7db14dc293fffd9f95e31cb580b602c7b9dec27bae1127bb2026841610e8435eea842e10a8426108841e120854e11e85461025ec9cddfffda0d7ccdeed7c29f1b85bdf4f84da11c84420f683720c382a208e81d205b81020278035ff37f65fbf8e461507da5ccd68a578e53a92463e88cfe29687b6144826e7b17fff73d9edf7b69ea67bb9eef7bc1f077c25f347c65f187cd5f4d7d45f387d39f687d9df667e65f6b7e5df96fffdcde7da9f4c7ce5f1a7c21ef17b6dec47a95e9079d9e5c7909e287839df47769dc07699d8c75c9d5874f9d248e5a1547e69cf768bd7b4544126c3f20d242a007dc14e0294543213b738613e850a13ffffe14384f614685123948e4e3b285063b08ebe3ae8eb613c8eae3aa8ea63a88e9e3a6fffdce481060a952c608f844607585ca0dd83de152848a3928de235e8d1232a8c422f68b722c28aa228e89d225a8eb21457e61cf469017b6544926e3f28d262a087de14e82967bc9edefffdef67bd5ef47bcdf1c7c95ef87c31f227c85f207c7df1e7e15f237e0df367cedf807dfdf7e7df5f7c7e73fff7db9f507ce9f247c39ef77b75ec37aa5e8f79d5e5b7905e277835df37765dbf7695d8b75c5d5774f5d238ed210f7e09ce069117a4540925f3eecd1729cc7cf14ac287fffd5047271f0d72e1a43689df297ca20477c9e3668dfa398804a3998e6a3c88ece3c68f163c48f0e3c28f063c0fffd5036899a107279ce37cf1f537dda0c87e061558ed639b8e063658d363338c662ff8b962cb8ac629789f62638f321217e6dcf869057b954552713f34d292a147e114f42995e8bfff72c9f26739da427c3df567d4a0de8d9e3ca8f1e3cf811a4328f2643090be42e90b642c90ae42a90a6428fffd7a86781cd273b1f2c7d51f3e855a0f57e123ce8eda39c8e0a3648d3a3348c6a3008b9a2cc8aca29889fa26490c61237e79cf969157b854512703f30d282a107e014f0298fffe0e373ea158855e15c856615d857e3689076380906e41a856e418905e4169056414904e4129046410903e40efffe09482ba0fc72860e2849643385ce116852a3cb8ec63978df63638d2632f8c562fb8b862c78ab629389e625f906615e7e75cfb68a17b5544526d3f24d252a047dd14e4295fffdce57e1dce282561307e25f577e2212c84ae12a84a6128849df86876e12487661d8875e1d687561d4874e1d273f3fff733df587cf5f6c7c2df9f85d215a850212684320f283620be829208a81c205680f20228021fee7f51fba90d61dc7e2dce9691d7a754152613ef4d1929d47d114b42895ea5f8c739bfff832623473a1cea7e3a17585e622e85da22c88ae22a88a6228889e2268896224888e2228886220fffd7a67345cb48769f7271b1f8a85de161851e12d844e0f9837e0c582ae09181de05d810e029803dff57f6dfc190722307e89cfe69297b7544d26f3f2cd272a0c7df14ec29773affff73b5f103ee5f907d6a0af7e363d090de41e8f3644e90d244c912e44a9126448911e4469116444910e442fffcfbc7351f5573b9f417db643690861dd7e3e3d38ee639f8e1636b8d463378c763038ba62cf8ad629b8a06267913622d7e85cfd69217ba54592723f38d2a2a187e214f829afffda0f7c45fa084c61987e91fa38656194864e1928646190863e18e863618c862e18a8626188861e1868616184fffe22f6845f598779f6f7c49ef985ea160852212e84520fa83820c682b209281e205e811202a8041ff67f71fc2914a1967e99d0168a97bb545d2733f3cd2b2a1c7e314fc29b67e3fff73bdf2a73c5ea78fb61177dc23ea8fa63e88f9e3e68f963e48f8e3e28f863e08f7e3de8f763dc8f6e3dafffdcf07dc5a1472f1f3f9142438907e17e7aaa3d18ede39d8e0e3698d3e3358c6e3018b9e2cd8ace29989fe2658fae1e17e9dcff67f97bd54652753f44d2d2a247e5150429d6855f40fffdf447289f4290ee19990e645191ae453913e468919e4669196464918e4629186460917e45e917645cfffdf937dd1a1272d9f43915a43c908a1df8fba3d48eea3a08e1a36c8d4a3388c7a3048baa2d08ada29c8a0a26891a62327ea9d00692d7be54692763f48d2e2a287e6150829efffd9e47d15f46727e408901e14b9016404900e40290064008ffe3fe8ff63fc8fee3fa8fe63f88fde3f68fd63f4fffdf9468adf5c728246a915243a90821e08fb23d28ee239e8e1236a8d423368c723028ba22ce8ad229a8a02266901a1787ea5d02678d7c154752793f54d312a347e915142a171bdf13fffd9c983f61b25c861b085ee1ae86b61ac86ae1aa86a61a8869e1a686961a4868e1a286861a0867e19e741623368b7fff8789f755c9619785f6162852612f84560fb83860c782b609381e605f811602b8045ff77f75fc391b21af7d6dcb7684d76f532d2273e0ccdf28ec79713cc24ffffdfa57419d0385fe16386c617c88c624a8926248891e2468916244890e242890624088fe23e88f623c88ee23afffe2387341cba878df7386da19c860a164853a134846a100839a0cc82ca09881fa064812a0308059ffc7f89fc891b624b7ea1d0468b17bc54612743f40d2c2a207e4150029cfffe1ea879a1e4879646e9156488921e48691be484920e482920648091fe47e91f647c91ee47a91e647891de476893623586ce165fffe474916a440909a40c8fca3d88efa3a48e2a3708d5a33c8c8a3088bba2d48aea2a08a1a26c92261e77d1dca367f575b52dd2133dbcccb289c783137c23b735a48e7dddf7afffe48a92f64bc92ee4ba92164b892de4b692d64b492ce4b292c64b092be4ae92b64ac92ae4aafffdf91734df5d922e470915e43d908e4098fbe3d58eee3a18e1e36d8d4e3398c7e3058bae2d18ade29d8a0e26992e624f7eadd0767ed7bf546d2773f4cd2f2a2c7e7150c29ffffe1687cadf7887361cc872e1ca87261c8871e1c687161c4870e1c287061c086fe1be86f61bc86ee1ba86e61b8893a239fffdf6087adf2d86de19d860e169853e135846e101839e0cd82ce09981fe065812e031805dffd7f8dfc992fa1d07dedcd768b978f53ad2473e8ccff296c7b7144c26ffffda326995a4c698da626985a60697da5e6975a5c696da5a6965a58695da566955a54694da526945a50693da4efffda4d68cda1867fd9e5672d9b1665d97d658d94964bd91563ed8e1631d8ad624d879617d84560ad8115fdd7dd930a2527eb9d0a69997c2547927a3f58d322a387ea15182a2887e21efffda30886e21a8866218885e2168856214884e2128846210883e20e883620c882e20a8826208881e2068932236fffda1687a21ce86d219a8602166853213284620fe83920ca82c209681f2062812202e8051ffa7f81fc692fe21c7de5cd568c578d53a52453e84cfd29647b5144426dfffe4dc7eb5f9293664d8935e4d693564d4934e4d293464d0933e4ce93364cc932e4ca93264c8931e4c693164c4fffdf959301f5e9232472916243e909240a8fc23d68ef23a28e2236e8d5233a8c823068bb22d28ae229e8a1226a936a2507eb1d0869917c054712783f50d302a307e815102a0fffe4f674264f493ce4f293c64f093be4ee93b64ec93ae4ea93a64e8939e4e693964e4938e4e293864e0937e4defffe4db9305cb99236471916643f909640b8fc63d78ef63a38e2636f8d5633b8c863078bb62d38ae629f8a1626b93d62537ebdd0b699d7c3547d27b3f5cd332a3c7eb151c2a38746204fffe202880620087fe1fe87f61fc87ee1fa87e61f887de1f687d61f487ce1f287c61f087be1ee87b61ec89462378877fff87a61cf86d619b8606167853613384660ff83960cb82c609781f6063812602f8055ffb7f85fc791ce2037d7dcbb685d773533d22b3e1cce328fc79b13dc253fffe4a8929e4a692964a4928e4a292864a0927e49e927649c926e49a9266498925e4969256494924e492924649093de4dd930ffff923e475916e441909e40d8fce3d98efe3a58e2e3718d5e33d8c8e3098bbe2d58aee2a18a1e26d92a62057d85cbd6865775534522d3e24ce5290479d13e4255
open Friedland.Binary.PivotSteps
def mask := geometric 9464 9768
def z0 : State := (blocks 9464 (row 14 26 26 P) 10 9768 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 9464 mask 14 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 9464 mask 14 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 9464 mask 14 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 9464 mask 14 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 9464 mask 14 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 9464 mask 14 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 9464 mask 14 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 9464 mask 14 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 9464 mask 14 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 9464 mask 14 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 9464 mask 14 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 9464 mask 14 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 9464 mask 14 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 9464 mask 14 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 9464 mask 14 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 9464 mask 14 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 9464 mask 14 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 9464 mask 14 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 9464 mask 14 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 9464 mask 14 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 9464 mask 14 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 9464 mask 14 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 9464 mask 14 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 9464 mask 14 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 9464 mask 14 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 9464 mask 14 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 9464 mask 14 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 9464 mask 14 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 9464 mask 14 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 9464 mask 14 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 9464 mask 14 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 9464 mask 14 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 9464 mask 14 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 9464 mask 14 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 9464 mask 14 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 9464 mask 14 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 9464 mask 14 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 9464 mask 14 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 9464 mask 14 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 9464 mask 14 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 9464 mask 14 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 9464 mask 14 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 9464 mask 14 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 9464 mask 14 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 9464 mask 15 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 9464 mask 15 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 9464 mask 15 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 9464 mask 15 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 9464 mask 15 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 9464 mask 15 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 9464 mask 15 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 9464 mask 15 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 9464 mask 15 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 9464 mask 15 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 9464 mask 15 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 9464 mask 15 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 9464 mask 15 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 9464 mask 15 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 9464 mask 15 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 9464 mask 15 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 9464 mask 15 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 9464 mask 15 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 9464 mask 15 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 9464 mask 15 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 9464 mask 15 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 9464 mask 15 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 9464 mask 15 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 9464 mask 15 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 9464 mask 15 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 9464 mask 15 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 9464 mask 15 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 9464 mask 15 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 9464 mask 15 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 9464 mask 15 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 9464 mask 15 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 9464 mask 15 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 9464 mask 15 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 9464 mask 15 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 9464 mask 15 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 9464 mask 15 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 9464 mask 15 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 9464 mask 15 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 9464 mask 15 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 9464 mask 15 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 9464 mask 15 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 9464 mask 15 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 9464 mask 15 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 9464 mask 15 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 9464 mask 15 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 9464 mask 15 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 9464 mask 15 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 9464 mask 15 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 9464 mask 15 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 9464 mask 15 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 9464 mask 15 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 9464 mask 15 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 9464 mask 15 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 9464 mask 15 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 9464 mask 15 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 9464 mask 15 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 9464 mask 15 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 9464 mask 15 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 9464 mask 15 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 9464 mask 15 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 9464 mask 15 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 9464 mask 15 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 9464 mask 15 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 9464 mask 15 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 9464 mask 15 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 9464 mask 15 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 9464 mask 15 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 9464 mask 15 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 9464 mask 15 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 9464 mask 15 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 9464 mask 15 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 9464 mask 15 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 9464 mask 15 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 9464 mask 15 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 9464 mask 15 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 9464 mask 15 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 9464 mask 15 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 9464 mask 15 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 9464 mask 16 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 9464 mask 16 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 9464 mask 16 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 9464 mask 16 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 9464 mask 16 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 9464 mask 16 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 9464 mask 16 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 9464 mask 16 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 9464 mask 16 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 9464 mask 16 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 9464 mask 16 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 9464 mask 16 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 9464 mask 16 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 9464 mask 16 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 9464 mask 16 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 9464 mask 16 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 9464 mask 16 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 9464 mask 16 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 9464 mask 16 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 9464 mask 16 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 9464 mask 16 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 9464 mask 16 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 9464 mask 16 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 9464 mask 16 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 9464 mask 16 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 9464 mask 16 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 9464 mask 16 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 9464 mask 16 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 9464 mask 16 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 9464 mask 16 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 9464 mask 16 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 9464 mask 16 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 9464 mask 16 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 9464 mask 16 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 9464 mask 16 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 9464 mask 16 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 9464 mask 16 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 9464 mask 16 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 9464 mask 16 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 9464 mask 16 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 9464 mask 16 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 9464 mask 16 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 9464 mask 16 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 9464 mask 16 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 9464 mask 16 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 9464 mask 16 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 9464 mask 16 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 9464 mask 16 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 9464 mask 16 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 9464 mask 16 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 9464 mask 16 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 9464 mask 16 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 9464 mask 16 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 9464 mask 16 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 9464 mask 16 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 9464 mask 16 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 9464 mask 16 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 9464 mask 16 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 9464 mask 16 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 9464 mask 16 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 9464 mask 16 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 9464 mask 16 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 9464 mask 16 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 9464 mask 16 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 9464 mask 16 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 9464 mask 16 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 9464 mask 17 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 9464 mask 17 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 9464 mask 17 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 9464 mask 17 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 9464 mask 17 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 9464 mask 17 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 9464 mask 17 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 9464 mask 17 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 9464 mask 17 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 9464 mask 17 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 9464 mask 17 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 9464 mask 17 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 9464 mask 17 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 9464 mask 17 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 9464 mask 17 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 9464 mask 17 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 9464 mask 17 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 9464 mask 17 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 9464 mask 17 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 9464 mask 17 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 9464 mask 17 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 9464 mask 17 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 9464 mask 17 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 9464 mask 17 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 9464 mask 17 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 9464 mask 17 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 9464 mask 17 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 9464 mask 17 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 9464 mask 17 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 9464 mask 17 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 9464 mask 17 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 9464 mask 17 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 9464 mask 17 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 9464 mask 17 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 9464 mask 17 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 9464 mask 17 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 9464 mask 17 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 9464 mask 17 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 9464 mask 17 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 9464 mask 17 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 9464 mask 17 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 9464 mask 17 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 9464 mask 17 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 9464 mask 17 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 9464 mask 17 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 9464 mask 17 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 9464 mask 17 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 9464 mask 17 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 9464 mask 17 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 9464 mask 17 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 9464 mask 17 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 9464 mask 17 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 9464 mask 17 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 9464 mask 17 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 9464 mask 18 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 9464 mask 18 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 9464 mask 18 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 9464 mask 18 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 9464 mask 18 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 9464 mask 18 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 9464 mask 18 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 9464 mask 18 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 9464 mask 18 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 9464 mask 18 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 9464 mask 18 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 9464 mask 18 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 9464 mask 18 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 9464 mask 18 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 9464 mask 18 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 9464 mask 18 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 9464 mask 18 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 9464 mask 18 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 9464 mask 18 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 9464 mask 18 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 9464 mask 18 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 9464 mask 18 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 9464 mask 18 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 9464 mask 18 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 9464 mask 18 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 9464 mask 18 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 9464 mask 18 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 9464 mask 18 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 9464 mask 18 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 9464 mask 18 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 9464 mask 18 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 9464 mask 18 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 9464 mask 18 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 9464 mask 18 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 9464 mask 18 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 9464 mask 18 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 9464 mask 18 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 9464 mask 18 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 9464 mask 18 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 9464 mask 18 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 9464 mask 18 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 9464 mask 18 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 9464 mask 18 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 9464 mask 18 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 9464 mask 18 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 9464 mask 18 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 9464 mask 19 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 9464 mask 19 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 9464 mask 19 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 9464 mask 19 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 9464 mask 19 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 9464 mask 19 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 9464 mask 19 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 9464 mask 19 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 9464 mask 19 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 9464 mask 19 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 9464 mask 19 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 9464 mask 19 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 9464 mask 19 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 9464 mask 19 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 9464 mask 19 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 9464 mask 19 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 9464 mask 19 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 9464 mask 19 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 9464 mask 19 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 9464 mask 19 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 9464 mask 19 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 9464 mask 19 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 9464 mask 19 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 9464 mask 19 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 9464 mask 19 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 9464 mask 19 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 9464 mask 19 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 9464 mask 19 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 9464 mask 19 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 9464 mask 19 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 9464 mask 19 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 9464 mask 19 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 9464 mask 19 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 9464 mask 19 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 9464 mask 19 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 9464 mask 19 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 9464 mask 19 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 9464 mask 19 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 9464 mask 19 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 9464 mask 19 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 9464 mask 20 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 9464 mask 20 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 9464 mask 20 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 9464 mask 20 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 9464 mask 20 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 9464 mask 20 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 9464 mask 20 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 9464 mask 20 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 9464 mask 20 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 9464 mask 20 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 9464 mask 20 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 9464 mask 20 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 9464 mask 20 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 9464 mask 20 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 9464 mask 20 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 9464 mask 20 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 9464 mask 20 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 9464 mask 20 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 9464 mask 20 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 9464 mask 20 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 9464 mask 20 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 9464 mask 20 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 9464 mask 20 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 9464 mask 20 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 9464 mask 20 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 9464 mask 20 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 9464 mask 20 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 9464 mask 20 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 9464 mask 20 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 9464 mask 20 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 9464 mask 20 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 9464 mask 20 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 9464 mask 20 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 9464 mask 20 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 9464 mask 21 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 9464 mask 21 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 9464 mask 21 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 9464 mask 21 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 9464 mask 21 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 9464 mask 21 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 9464 mask 21 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 9464 mask 21 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 9464 mask 21 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 9464 mask 21 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 9464 mask 21 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 9464 mask 21 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 9464 mask 21 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 9464 mask 21 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 9464 mask 21 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 9464 mask 21 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 9464 mask 21 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 9464 mask 21 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 9464 mask 21 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 9464 mask 21 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 9464 mask 21 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 9464 mask 21 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 9464 mask 21 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 9464 mask 21 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 9464 mask 21 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 9464 mask 21 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 9464 mask 21 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 9464 mask 21 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 9464 mask 22 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 9464 mask 22 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 9464 mask 22 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 9464 mask 22 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 9464 mask 22 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 9464 mask 22 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 9464 mask 22 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 9464 mask 22 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 9464 mask 22 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 9464 mask 22 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 9464 mask 22 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 9464 mask 22 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 9464 mask 22 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 9464 mask 22 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 9464 mask 22 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 9464 mask 22 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 9464 mask 22 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 9464 mask 22 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 9464 mask 22 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 9464 mask 22 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 9464 mask 22 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 9464 mask 22 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 9464 mask 22 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 9464 mask 22 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 9464 mask 22 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 9464 mask 22 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 9464 mask 23 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 9464 mask 23 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 9464 mask 23 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 9464 mask 23 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 9464 mask 23 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 9464 mask 23 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 9464 mask 23 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 9464 mask 23 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 9464 mask 23 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 9464 mask 23 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 9464 mask 23 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 9464 mask 23 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 9464 mask 23 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 9464 mask 23 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 9464 mask 23 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 9464 mask 23 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 9464 mask 23 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 9464 mask 23 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 9464 mask 23 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 9464 mask 23 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 9464 mask 23 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 9464 mask 23 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 9464 mask 24 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 9464 mask 24 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 9464 mask 24 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 9464 mask 24 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 9464 mask 24 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 9464 mask 24 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 9464 mask 24 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 9464 mask 24 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 9464 mask 24 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 9464 mask 24 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 9464 mask 24 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 9464 mask 24 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 9464 mask 24 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 9464 mask 24 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 9464 mask 24 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 9464 mask 24 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 9464 mask 24 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 9464 mask 24 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 9464 mask 24 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 9464 mask 24 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 9464 mask 25 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 9464 mask 25 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 9464 mask 25 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 9464 mask 25 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 9464 mask 25 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 9464 mask 25 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 9464 mask 25 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 9464 mask 25 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 9464 mask 25 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 9464 mask 25 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 9464 mask 25 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 9464 mask 25 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 9464 mask 25 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 9464 mask 25 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 9464 mask 25 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 9464 mask 25 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 9464 mask 25 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 9464 mask 25 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 9464 mask 26 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 9464 mask 26 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 9464 mask 26 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 9464 mask 26 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 9464 mask 26 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 9464 mask 26 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 9464 mask 26 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 9464 mask 26 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 9464 mask 26 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 9464 mask 26 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 9464 mask 26 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 9464 mask 26 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 9464 mask 26 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 9464 mask 26 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 9464 mask 26 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 9464 mask 26 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 9464 mask 27 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 9464 mask 27 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 9464 mask 27 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 9464 mask 27 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 9464 mask 27 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 9464 mask 27 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 9464 mask 27 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 9464 mask 27 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 9464 mask 27 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 9464 mask 27 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 9464 mask 27 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 9464 mask 27 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 9464 mask 27 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 9464 mask 27 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 9464 mask 28 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 9464 mask 28 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 9464 mask 28 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 9464 mask 28 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 9464 mask 28 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 9464 mask 28 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 9464 mask 28 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 9464 mask 28 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 9464 mask 28 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 9464 mask 28 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 9464 mask 28 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 9464 mask 28 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 9464 mask 29 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 9464 mask 29 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 9464 mask 29 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 9464 mask 29 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 9464 mask 29 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 9464 mask 29 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 9464 mask 29 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 9464 mask 29 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 9464 mask 29 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 9464 mask 29 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 9464 mask 29 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 9464 mask 29 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 9464 mask 30 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 9464 mask 30 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 9464 mask 30 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 9464 mask 30 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 9464 mask 30 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 9464 mask 30 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 9464 mask 30 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 9464 mask 30 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 9464 mask 30 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 9464 mask 30 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 9464 mask 31 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 9464 mask 31 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 9464 mask 31 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 9464 mask 31 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 9464 mask 31 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 9464 mask 31 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 9464 mask 31 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 9464 mask 31 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 9464 mask 32 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 9464 mask 32 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 9464 mask 32 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 9464 mask 32 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 9464 mask 32 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 9464 mask 32 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 9464 mask 32 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 9464 mask 32 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 9464 mask 32 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 9464 mask 32 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 9464 mask 33 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 9464 mask 33 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 9464 mask 33 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 9464 mask 33 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 9464 mask 33 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 9464 mask 33 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 9464 mask 34 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 9464 mask 34 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 9464 mask 34 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 9464 mask 34 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 9464 mask 34 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 9464 mask 34 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 9464 mask 34 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 9464 mask 34 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 9464 mask 35 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 9464 mask 35 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 9464 mask 35 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 9464 mask 35 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 9464 mask 35 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 9464 mask 35 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 9464 mask 36 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 9464 mask 36 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 9464 mask 36 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 9464 mask 36 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 9464 mask 36 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 9464 mask 36 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 9464 mask 37 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 9464 mask 37 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 9464 mask 37 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 9464 mask 37 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 9464 mask 37 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 9464 mask 37 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 9464 mask 38 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 9464 mask 38 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 9464 mask 38 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 9464 mask 38 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 9464 mask 39 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 9464 mask 39 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 9464 mask 39 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 9464 mask 39 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 9464 mask 39 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 9464 mask 39 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 9464 mask 40 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 9464 mask 40 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 9464 mask 40 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 9464 mask 40 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 9464 mask 41 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 9464 mask 41 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 9464 mask 41 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 9464 mask 41 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 9464 mask 42 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 9464 mask 42 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 9464 mask 42 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 9464 mask 42 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 9464 mask 43 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 9464 mask 43 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 9464 mask 43 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 9464 mask 43 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 9464 mask 44 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 9464 mask 44 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 9464 mask 45 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 9464 mask 45 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 9464 mask 45 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 9464 mask 45 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 9464 mask 46 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 9464 mask 46 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 9464 mask 47 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 9464 mask 47 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 9464 mask 47 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 9464 mask 47 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 9464 mask 48 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 9464 mask 48 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 9464 mask 49 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 9464 mask 49 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 9464 mask 50 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 9464 mask 50 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 9464 mask 51 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 9464 mask 51 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 9464 mask 52 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 9464 mask 52 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 9464 mask 53 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 9464 mask 53 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 9464 mask 54 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 9464 mask 54 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 9464 mask 55 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 9464 mask 55 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 9464 mask 56 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 9464 mask 56 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 9464 mask 57 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 9464 mask 57 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 9464 mask 59 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 9464 mask 59 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 9464 mask 60 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 9464 mask 60 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 9464 mask 62 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 9464 mask 62 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 9464 mask 64 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 9464 mask 64 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 9464 mask 66 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 9464 mask 66 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 9464 mask 68 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 9464 mask 68 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 9464 mask 70 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 9464 mask 70 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 9464 mask 73 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 9464 mask 73 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 9464 mask 75 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 9464 mask 75 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 9464 mask 79 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 9464 mask 79 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 9464 mask 82 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 9464 mask 82 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 9464 mask 86 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 9464 mask 86 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 9464 mask 91 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 9464 mask 91 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 9464 mask 97 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 9464 mask 97 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 9464 mask 104 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 9464 mask 104 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 9464 mask 113 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 9464 mask 113 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 9464 mask 124 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 9464 mask 124 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 9464 mask 139 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 9464 mask 139 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 9464 mask 161 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 9464 mask 161 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 9464 mask 197 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 9464 mask 197 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 9464 mask 272 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 9464 mask 272 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 9464 mask 248 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 9464 mask 248 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 9464 mask 1 z346 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 26 26 148 P 9759 ops=true :=
  PivotSteps.verify_of_pass 14 26 26 148 P 9759 ops (by decide) (by decide)
    (PivotSteps.append 9464 mask 14 9745 z0 z1 step0 (PivotSteps.append 9464 mask 14 9731 z1 z2 step1 (PivotSteps.append 9464 mask 14 9717 z2 z3 step2 (PivotSteps.append 9464 mask 14 9703 z3 z4 step3 (PivotSteps.append 9464 mask 14 9689 z4 z5 step4 (PivotSteps.append 9464 mask 14 9675 z5 z6 step5 (PivotSteps.append 9464 mask 14 9661 z6 z7 step6 (PivotSteps.append 9464 mask 14 9647 z7 z8 step7 (PivotSteps.append 9464 mask 14 9633 z8 z9 step8 (PivotSteps.append 9464 mask 14 9619 z9 z10 step9 (PivotSteps.append 9464 mask 14 9605 z10 z11 step10 (PivotSteps.append 9464 mask 14 9591 z11 z12 step11 (PivotSteps.append 9464 mask 14 9577 z12 z13 step12 (PivotSteps.append 9464 mask 14 9563 z13 z14 step13 (PivotSteps.append 9464 mask 14 9549 z14 z15 step14 (PivotSteps.append 9464 mask 14 9535 z15 z16 step15 (PivotSteps.append 9464 mask 14 9521 z16 z17 step16 (PivotSteps.append 9464 mask 14 9507 z17 z18 step17 (PivotSteps.append 9464 mask 14 9493 z18 z19 step18 (PivotSteps.append 9464 mask 14 9479 z19 z20 step19 (PivotSteps.append 9464 mask 14 9465 z20 z21 step20 (PivotSteps.append 9464 mask 14 9451 z21 z22 step21 (PivotSteps.append 9464 mask 15 9436 z22 z23 step22 (PivotSteps.append 9464 mask 15 9421 z23 z24 step23 (PivotSteps.append 9464 mask 15 9406 z24 z25 step24 (PivotSteps.append 9464 mask 15 9391 z25 z26 step25 (PivotSteps.append 9464 mask 15 9376 z26 z27 step26 (PivotSteps.append 9464 mask 15 9361 z27 z28 step27 (PivotSteps.append 9464 mask 15 9346 z28 z29 step28 (PivotSteps.append 9464 mask 15 9331 z29 z30 step29 (PivotSteps.append 9464 mask 15 9316 z30 z31 step30 (PivotSteps.append 9464 mask 15 9301 z31 z32 step31 (PivotSteps.append 9464 mask 15 9286 z32 z33 step32 (PivotSteps.append 9464 mask 15 9271 z33 z34 step33 (PivotSteps.append 9464 mask 15 9256 z34 z35 step34 (PivotSteps.append 9464 mask 15 9241 z35 z36 step35 (PivotSteps.append 9464 mask 15 9226 z36 z37 step36 (PivotSteps.append 9464 mask 15 9211 z37 z38 step37 (PivotSteps.append 9464 mask 15 9196 z38 z39 step38 (PivotSteps.append 9464 mask 15 9181 z39 z40 step39 (PivotSteps.append 9464 mask 15 9166 z40 z41 step40 (PivotSteps.append 9464 mask 15 9151 z41 z42 step41 (PivotSteps.append 9464 mask 15 9136 z42 z43 step42 (PivotSteps.append 9464 mask 15 9121 z43 z44 step43 (PivotSteps.append 9464 mask 15 9106 z44 z45 step44 (PivotSteps.append 9464 mask 15 9091 z45 z46 step45 (PivotSteps.append 9464 mask 15 9076 z46 z47 step46 (PivotSteps.append 9464 mask 15 9061 z47 z48 step47 (PivotSteps.append 9464 mask 15 9046 z48 z49 step48 (PivotSteps.append 9464 mask 15 9031 z49 z50 step49 (PivotSteps.append 9464 mask 15 9016 z50 z51 step50 (PivotSteps.append 9464 mask 15 9001 z51 z52 step51 (PivotSteps.append 9464 mask 15 8986 z52 z53 step52 (PivotSteps.append 9464 mask 15 8971 z53 z54 step53 (PivotSteps.append 9464 mask 15 8956 z54 z55 step54 (PivotSteps.append 9464 mask 15 8941 z55 z56 step55 (PivotSteps.append 9464 mask 15 8926 z56 z57 step56 (PivotSteps.append 9464 mask 15 8911 z57 z58 step57 (PivotSteps.append 9464 mask 15 8896 z58 z59 step58 (PivotSteps.append 9464 mask 15 8881 z59 z60 step59 (PivotSteps.append 9464 mask 15 8866 z60 z61 step60 (PivotSteps.append 9464 mask 16 8850 z61 z62 step61 (PivotSteps.append 9464 mask 16 8834 z62 z63 step62 (PivotSteps.append 9464 mask 16 8818 z63 z64 step63 (PivotSteps.append 9464 mask 16 8802 z64 z65 step64 (PivotSteps.append 9464 mask 16 8786 z65 z66 step65 (PivotSteps.append 9464 mask 16 8770 z66 z67 step66 (PivotSteps.append 9464 mask 16 8754 z67 z68 step67 (PivotSteps.append 9464 mask 16 8738 z68 z69 step68 (PivotSteps.append 9464 mask 16 8722 z69 z70 step69 (PivotSteps.append 9464 mask 16 8706 z70 z71 step70 (PivotSteps.append 9464 mask 16 8690 z71 z72 step71 (PivotSteps.append 9464 mask 16 8674 z72 z73 step72 (PivotSteps.append 9464 mask 16 8658 z73 z74 step73 (PivotSteps.append 9464 mask 16 8642 z74 z75 step74 (PivotSteps.append 9464 mask 16 8626 z75 z76 step75 (PivotSteps.append 9464 mask 16 8610 z76 z77 step76 (PivotSteps.append 9464 mask 16 8594 z77 z78 step77 (PivotSteps.append 9464 mask 16 8578 z78 z79 step78 (PivotSteps.append 9464 mask 16 8562 z79 z80 step79 (PivotSteps.append 9464 mask 16 8546 z80 z81 step80 (PivotSteps.append 9464 mask 16 8530 z81 z82 step81 (PivotSteps.append 9464 mask 16 8514 z82 z83 step82 (PivotSteps.append 9464 mask 16 8498 z83 z84 step83 (PivotSteps.append 9464 mask 16 8482 z84 z85 step84 (PivotSteps.append 9464 mask 16 8466 z85 z86 step85 (PivotSteps.append 9464 mask 16 8450 z86 z87 step86 (PivotSteps.append 9464 mask 16 8434 z87 z88 step87 (PivotSteps.append 9464 mask 16 8418 z88 z89 step88 (PivotSteps.append 9464 mask 16 8402 z89 z90 step89 (PivotSteps.append 9464 mask 16 8386 z90 z91 step90 (PivotSteps.append 9464 mask 16 8370 z91 z92 step91 (PivotSteps.append 9464 mask 16 8354 z92 z93 step92 (PivotSteps.append 9464 mask 16 8338 z93 z94 step93 (PivotSteps.append 9464 mask 17 8321 z94 z95 step94 (PivotSteps.append 9464 mask 17 8304 z95 z96 step95 (PivotSteps.append 9464 mask 17 8287 z96 z97 step96 (PivotSteps.append 9464 mask 17 8270 z97 z98 step97 (PivotSteps.append 9464 mask 17 8253 z98 z99 step98 (PivotSteps.append 9464 mask 17 8236 z99 z100 step99 (PivotSteps.append 9464 mask 17 8219 z100 z101 step100 (PivotSteps.append 9464 mask 17 8202 z101 z102 step101 (PivotSteps.append 9464 mask 17 8185 z102 z103 step102 (PivotSteps.append 9464 mask 17 8168 z103 z104 step103 (PivotSteps.append 9464 mask 17 8151 z104 z105 step104 (PivotSteps.append 9464 mask 17 8134 z105 z106 step105 (PivotSteps.append 9464 mask 17 8117 z106 z107 step106 (PivotSteps.append 9464 mask 17 8100 z107 z108 step107 (PivotSteps.append 9464 mask 17 8083 z108 z109 step108 (PivotSteps.append 9464 mask 17 8066 z109 z110 step109 (PivotSteps.append 9464 mask 17 8049 z110 z111 step110 (PivotSteps.append 9464 mask 17 8032 z111 z112 step111 (PivotSteps.append 9464 mask 17 8015 z112 z113 step112 (PivotSteps.append 9464 mask 17 7998 z113 z114 step113 (PivotSteps.append 9464 mask 17 7981 z114 z115 step114 (PivotSteps.append 9464 mask 17 7964 z115 z116 step115 (PivotSteps.append 9464 mask 17 7947 z116 z117 step116 (PivotSteps.append 9464 mask 17 7930 z117 z118 step117 (PivotSteps.append 9464 mask 17 7913 z118 z119 step118 (PivotSteps.append 9464 mask 17 7896 z119 z120 step119 (PivotSteps.append 9464 mask 17 7879 z120 z121 step120 (PivotSteps.append 9464 mask 18 7861 z121 z122 step121 (PivotSteps.append 9464 mask 18 7843 z122 z123 step122 (PivotSteps.append 9464 mask 18 7825 z123 z124 step123 (PivotSteps.append 9464 mask 18 7807 z124 z125 step124 (PivotSteps.append 9464 mask 18 7789 z125 z126 step125 (PivotSteps.append 9464 mask 18 7771 z126 z127 step126 (PivotSteps.append 9464 mask 18 7753 z127 z128 step127 (PivotSteps.append 9464 mask 18 7735 z128 z129 step128 (PivotSteps.append 9464 mask 18 7717 z129 z130 step129 (PivotSteps.append 9464 mask 18 7699 z130 z131 step130 (PivotSteps.append 9464 mask 18 7681 z131 z132 step131 (PivotSteps.append 9464 mask 18 7663 z132 z133 step132 (PivotSteps.append 9464 mask 18 7645 z133 z134 step133 (PivotSteps.append 9464 mask 18 7627 z134 z135 step134 (PivotSteps.append 9464 mask 18 7609 z135 z136 step135 (PivotSteps.append 9464 mask 18 7591 z136 z137 step136 (PivotSteps.append 9464 mask 18 7573 z137 z138 step137 (PivotSteps.append 9464 mask 18 7555 z138 z139 step138 (PivotSteps.append 9464 mask 18 7537 z139 z140 step139 (PivotSteps.append 9464 mask 18 7519 z140 z141 step140 (PivotSteps.append 9464 mask 18 7501 z141 z142 step141 (PivotSteps.append 9464 mask 18 7483 z142 z143 step142 (PivotSteps.append 9464 mask 18 7465 z143 z144 step143 (PivotSteps.append 9464 mask 19 7446 z144 z145 step144 (PivotSteps.append 9464 mask 19 7427 z145 z146 step145 (PivotSteps.append 9464 mask 19 7408 z146 z147 step146 (PivotSteps.append 9464 mask 19 7389 z147 z148 step147 (PivotSteps.append 9464 mask 19 7370 z148 z149 step148 (PivotSteps.append 9464 mask 19 7351 z149 z150 step149 (PivotSteps.append 9464 mask 19 7332 z150 z151 step150 (PivotSteps.append 9464 mask 19 7313 z151 z152 step151 (PivotSteps.append 9464 mask 19 7294 z152 z153 step152 (PivotSteps.append 9464 mask 19 7275 z153 z154 step153 (PivotSteps.append 9464 mask 19 7256 z154 z155 step154 (PivotSteps.append 9464 mask 19 7237 z155 z156 step155 (PivotSteps.append 9464 mask 19 7218 z156 z157 step156 (PivotSteps.append 9464 mask 19 7199 z157 z158 step157 (PivotSteps.append 9464 mask 19 7180 z158 z159 step158 (PivotSteps.append 9464 mask 19 7161 z159 z160 step159 (PivotSteps.append 9464 mask 19 7142 z160 z161 step160 (PivotSteps.append 9464 mask 19 7123 z161 z162 step161 (PivotSteps.append 9464 mask 19 7104 z162 z163 step162 (PivotSteps.append 9464 mask 19 7085 z163 z164 step163 (PivotSteps.append 9464 mask 20 7065 z164 z165 step164 (PivotSteps.append 9464 mask 20 7045 z165 z166 step165 (PivotSteps.append 9464 mask 20 7025 z166 z167 step166 (PivotSteps.append 9464 mask 20 7005 z167 z168 step167 (PivotSteps.append 9464 mask 20 6985 z168 z169 step168 (PivotSteps.append 9464 mask 20 6965 z169 z170 step169 (PivotSteps.append 9464 mask 20 6945 z170 z171 step170 (PivotSteps.append 9464 mask 20 6925 z171 z172 step171 (PivotSteps.append 9464 mask 20 6905 z172 z173 step172 (PivotSteps.append 9464 mask 20 6885 z173 z174 step173 (PivotSteps.append 9464 mask 20 6865 z174 z175 step174 (PivotSteps.append 9464 mask 20 6845 z175 z176 step175 (PivotSteps.append 9464 mask 20 6825 z176 z177 step176 (PivotSteps.append 9464 mask 20 6805 z177 z178 step177 (PivotSteps.append 9464 mask 20 6785 z178 z179 step178 (PivotSteps.append 9464 mask 20 6765 z179 z180 step179 (PivotSteps.append 9464 mask 20 6745 z180 z181 step180 (PivotSteps.append 9464 mask 21 6724 z181 z182 step181 (PivotSteps.append 9464 mask 21 6703 z182 z183 step182 (PivotSteps.append 9464 mask 21 6682 z183 z184 step183 (PivotSteps.append 9464 mask 21 6661 z184 z185 step184 (PivotSteps.append 9464 mask 21 6640 z185 z186 step185 (PivotSteps.append 9464 mask 21 6619 z186 z187 step186 (PivotSteps.append 9464 mask 21 6598 z187 z188 step187 (PivotSteps.append 9464 mask 21 6577 z188 z189 step188 (PivotSteps.append 9464 mask 21 6556 z189 z190 step189 (PivotSteps.append 9464 mask 21 6535 z190 z191 step190 (PivotSteps.append 9464 mask 21 6514 z191 z192 step191 (PivotSteps.append 9464 mask 21 6493 z192 z193 step192 (PivotSteps.append 9464 mask 21 6472 z193 z194 step193 (PivotSteps.append 9464 mask 21 6451 z194 z195 step194 (PivotSteps.append 9464 mask 22 6429 z195 z196 step195 (PivotSteps.append 9464 mask 22 6407 z196 z197 step196 (PivotSteps.append 9464 mask 22 6385 z197 z198 step197 (PivotSteps.append 9464 mask 22 6363 z198 z199 step198 (PivotSteps.append 9464 mask 22 6341 z199 z200 step199 (PivotSteps.append 9464 mask 22 6319 z200 z201 step200 (PivotSteps.append 9464 mask 22 6297 z201 z202 step201 (PivotSteps.append 9464 mask 22 6275 z202 z203 step202 (PivotSteps.append 9464 mask 22 6253 z203 z204 step203 (PivotSteps.append 9464 mask 22 6231 z204 z205 step204 (PivotSteps.append 9464 mask 22 6209 z205 z206 step205 (PivotSteps.append 9464 mask 22 6187 z206 z207 step206 (PivotSteps.append 9464 mask 22 6165 z207 z208 step207 (PivotSteps.append 9464 mask 23 6142 z208 z209 step208 (PivotSteps.append 9464 mask 23 6119 z209 z210 step209 (PivotSteps.append 9464 mask 23 6096 z210 z211 step210 (PivotSteps.append 9464 mask 23 6073 z211 z212 step211 (PivotSteps.append 9464 mask 23 6050 z212 z213 step212 (PivotSteps.append 9464 mask 23 6027 z213 z214 step213 (PivotSteps.append 9464 mask 23 6004 z214 z215 step214 (PivotSteps.append 9464 mask 23 5981 z215 z216 step215 (PivotSteps.append 9464 mask 23 5958 z216 z217 step216 (PivotSteps.append 9464 mask 23 5935 z217 z218 step217 (PivotSteps.append 9464 mask 23 5912 z218 z219 step218 (PivotSteps.append 9464 mask 24 5888 z219 z220 step219 (PivotSteps.append 9464 mask 24 5864 z220 z221 step220 (PivotSteps.append 9464 mask 24 5840 z221 z222 step221 (PivotSteps.append 9464 mask 24 5816 z222 z223 step222 (PivotSteps.append 9464 mask 24 5792 z223 z224 step223 (PivotSteps.append 9464 mask 24 5768 z224 z225 step224 (PivotSteps.append 9464 mask 24 5744 z225 z226 step225 (PivotSteps.append 9464 mask 24 5720 z226 z227 step226 (PivotSteps.append 9464 mask 24 5696 z227 z228 step227 (PivotSteps.append 9464 mask 24 5672 z228 z229 step228 (PivotSteps.append 9464 mask 25 5647 z229 z230 step229 (PivotSteps.append 9464 mask 25 5622 z230 z231 step230 (PivotSteps.append 9464 mask 25 5597 z231 z232 step231 (PivotSteps.append 9464 mask 25 5572 z232 z233 step232 (PivotSteps.append 9464 mask 25 5547 z233 z234 step233 (PivotSteps.append 9464 mask 25 5522 z234 z235 step234 (PivotSteps.append 9464 mask 25 5497 z235 z236 step235 (PivotSteps.append 9464 mask 25 5472 z236 z237 step236 (PivotSteps.append 9464 mask 25 5447 z237 z238 step237 (PivotSteps.append 9464 mask 26 5421 z238 z239 step238 (PivotSteps.append 9464 mask 26 5395 z239 z240 step239 (PivotSteps.append 9464 mask 26 5369 z240 z241 step240 (PivotSteps.append 9464 mask 26 5343 z241 z242 step241 (PivotSteps.append 9464 mask 26 5317 z242 z243 step242 (PivotSteps.append 9464 mask 26 5291 z243 z244 step243 (PivotSteps.append 9464 mask 26 5265 z244 z245 step244 (PivotSteps.append 9464 mask 26 5239 z245 z246 step245 (PivotSteps.append 9464 mask 27 5212 z246 z247 step246 (PivotSteps.append 9464 mask 27 5185 z247 z248 step247 (PivotSteps.append 9464 mask 27 5158 z248 z249 step248 (PivotSteps.append 9464 mask 27 5131 z249 z250 step249 (PivotSteps.append 9464 mask 27 5104 z250 z251 step250 (PivotSteps.append 9464 mask 27 5077 z251 z252 step251 (PivotSteps.append 9464 mask 27 5050 z252 z253 step252 (PivotSteps.append 9464 mask 28 5022 z253 z254 step253 (PivotSteps.append 9464 mask 28 4994 z254 z255 step254 (PivotSteps.append 9464 mask 28 4966 z255 z256 step255 (PivotSteps.append 9464 mask 28 4938 z256 z257 step256 (PivotSteps.append 9464 mask 28 4910 z257 z258 step257 (PivotSteps.append 9464 mask 28 4882 z258 z259 step258 (PivotSteps.append 9464 mask 29 4853 z259 z260 step259 (PivotSteps.append 9464 mask 29 4824 z260 z261 step260 (PivotSteps.append 9464 mask 29 4795 z261 z262 step261 (PivotSteps.append 9464 mask 29 4766 z262 z263 step262 (PivotSteps.append 9464 mask 29 4737 z263 z264 step263 (PivotSteps.append 9464 mask 29 4708 z264 z265 step264 (PivotSteps.append 9464 mask 30 4678 z265 z266 step265 (PivotSteps.append 9464 mask 30 4648 z266 z267 step266 (PivotSteps.append 9464 mask 30 4618 z267 z268 step267 (PivotSteps.append 9464 mask 30 4588 z268 z269 step268 (PivotSteps.append 9464 mask 30 4558 z269 z270 step269 (PivotSteps.append 9464 mask 31 4527 z270 z271 step270 (PivotSteps.append 9464 mask 31 4496 z271 z272 step271 (PivotSteps.append 9464 mask 31 4465 z272 z273 step272 (PivotSteps.append 9464 mask 31 4434 z273 z274 step273 (PivotSteps.append 9464 mask 32 4402 z274 z275 step274 (PivotSteps.append 9464 mask 32 4370 z275 z276 step275 (PivotSteps.append 9464 mask 32 4338 z276 z277 step276 (PivotSteps.append 9464 mask 32 4306 z277 z278 step277 (PivotSteps.append 9464 mask 32 4274 z278 z279 step278 (PivotSteps.append 9464 mask 33 4241 z279 z280 step279 (PivotSteps.append 9464 mask 33 4208 z280 z281 step280 (PivotSteps.append 9464 mask 33 4175 z281 z282 step281 (PivotSteps.append 9464 mask 34 4141 z282 z283 step282 (PivotSteps.append 9464 mask 34 4107 z283 z284 step283 (PivotSteps.append 9464 mask 34 4073 z284 z285 step284 (PivotSteps.append 9464 mask 34 4039 z285 z286 step285 (PivotSteps.append 9464 mask 35 4004 z286 z287 step286 (PivotSteps.append 9464 mask 35 3969 z287 z288 step287 (PivotSteps.append 9464 mask 35 3934 z288 z289 step288 (PivotSteps.append 9464 mask 36 3898 z289 z290 step289 (PivotSteps.append 9464 mask 36 3862 z290 z291 step290 (PivotSteps.append 9464 mask 36 3826 z291 z292 step291 (PivotSteps.append 9464 mask 37 3789 z292 z293 step292 (PivotSteps.append 9464 mask 37 3752 z293 z294 step293 (PivotSteps.append 9464 mask 37 3715 z294 z295 step294 (PivotSteps.append 9464 mask 38 3677 z295 z296 step295 (PivotSteps.append 9464 mask 38 3639 z296 z297 step296 (PivotSteps.append 9464 mask 39 3600 z297 z298 step297 (PivotSteps.append 9464 mask 39 3561 z298 z299 step298 (PivotSteps.append 9464 mask 39 3522 z299 z300 step299 (PivotSteps.append 9464 mask 40 3482 z300 z301 step300 (PivotSteps.append 9464 mask 40 3442 z301 z302 step301 (PivotSteps.append 9464 mask 41 3401 z302 z303 step302 (PivotSteps.append 9464 mask 41 3360 z303 z304 step303 (PivotSteps.append 9464 mask 42 3318 z304 z305 step304 (PivotSteps.append 9464 mask 42 3276 z305 z306 step305 (PivotSteps.append 9464 mask 43 3233 z306 z307 step306 (PivotSteps.append 9464 mask 43 3190 z307 z308 step307 (PivotSteps.append 9464 mask 44 3146 z308 z309 step308 (PivotSteps.append 9464 mask 45 3101 z309 z310 step309 (PivotSteps.append 9464 mask 45 3056 z310 z311 step310 (PivotSteps.append 9464 mask 46 3010 z311 z312 step311 (PivotSteps.append 9464 mask 47 2963 z312 z313 step312 (PivotSteps.append 9464 mask 47 2916 z313 z314 step313 (PivotSteps.append 9464 mask 48 2868 z314 z315 step314 (PivotSteps.append 9464 mask 49 2819 z315 z316 step315 (PivotSteps.append 9464 mask 50 2769 z316 z317 step316 (PivotSteps.append 9464 mask 51 2718 z317 z318 step317 (PivotSteps.append 9464 mask 52 2666 z318 z319 step318 (PivotSteps.append 9464 mask 53 2613 z319 z320 step319 (PivotSteps.append 9464 mask 54 2559 z320 z321 step320 (PivotSteps.append 9464 mask 55 2504 z321 z322 step321 (PivotSteps.append 9464 mask 56 2448 z322 z323 step322 (PivotSteps.append 9464 mask 57 2391 z323 z324 step323 (PivotSteps.append 9464 mask 59 2332 z324 z325 step324 (PivotSteps.append 9464 mask 60 2272 z325 z326 step325 (PivotSteps.append 9464 mask 62 2210 z326 z327 step326 (PivotSteps.append 9464 mask 64 2146 z327 z328 step327 (PivotSteps.append 9464 mask 66 2080 z328 z329 step328 (PivotSteps.append 9464 mask 68 2012 z329 z330 step329 (PivotSteps.append 9464 mask 70 1942 z330 z331 step330 (PivotSteps.append 9464 mask 73 1869 z331 z332 step331 (PivotSteps.append 9464 mask 75 1794 z332 z333 step332 (PivotSteps.append 9464 mask 79 1715 z333 z334 step333 (PivotSteps.append 9464 mask 82 1633 z334 z335 step334 (PivotSteps.append 9464 mask 86 1547 z335 z336 step335 (PivotSteps.append 9464 mask 91 1456 z336 z337 step336 (PivotSteps.append 9464 mask 97 1359 z337 z338 step337 (PivotSteps.append 9464 mask 104 1255 z338 z339 step338 (PivotSteps.append 9464 mask 113 1142 z339 z340 step339 (PivotSteps.append 9464 mask 124 1018 z340 z341 step340 (PivotSteps.append 9464 mask 139 879 z341 z342 step341 (PivotSteps.append 9464 mask 161 718 z342 z343 step342 (PivotSteps.append 9464 mask 197 521 z343 z344 step343 (PivotSteps.append 9464 mask 272 249 z344 z345 step344 (PivotSteps.append 9464 mask 248 1 z345 z346 step345 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex9464

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness9464 : BoundedSquare 14 26 :=
  LiftTwo.bounded 14 26 Ex9464.P 9759 Ex9464.ops (by decide) (by decide) Ex9464.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness9464
