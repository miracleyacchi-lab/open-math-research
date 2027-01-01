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
namespace Friedland.Binary.Ex8820
def P : Array Point := #[(885441,545378,1892270),(403959,999358,1926197),(794773,144883,1194892),(933489,188376,355310),(441002,1423388,1463177),(42451,1588811,1410630),(271494,273101,426592),(1012364,1838721,2027000),(536111,313630,1609247),(509533,1936471,121742),(424605,81038,1653916),(962839,1766768,1418098),(821873,168293,331788),(870164,1883606,1772984),(318047,1466587,339643),(1014812,1935845,717882),(499749,1739296,1110388),(375442,1133721,525730),(611721,1433401,245814),(934974,820608,1251563),(952226,1757131,1932355),(229054,1479087,927600),(529203,1100112,1395877),(146040,578047,366624),(295529,1094274,27691),(146535,1702109,989071),(792519,493883,1428750),(99438,1781502,859634),(648407,451310,1887643),(838235,1877033,1193516),(262675,1424962,1834599),(1035217,1236903,1066612),(953939,1730703,1924161),(558434,1991802,653150),(1030526,879595,1360913),(739427,1215709,749002),(849575,577159,815042),(631141,944900,1756703),(945990,1033174,1379122),(154101,1384635,526244),(325214,1344688,321730),(103561,2089305,1175664),(765285,1468480,1448761),(77325,1922966,26081),(942501,2060369,960400),(891787,1663724,1555195),(717210,749455,165830),(346237,172749,704469),(495078,680159,1549830),(587008,1285100,95833),(105593,241906,1141521),(370978,1020148,589055),(455263,1231185,282775),(331557,1321515,503590),(640562,703114,1598380),(671533,1772257,1998858),(957362,399254,1010465),(214411,509683,738671),(1013561,33993,1279548),(579364,1534045,603724),(500182,568408,1412230),(464198,245649,753300),(907344,1479191,1237903),(546679,462340,1985806),(273146,780267,1870542),(65305,1666362,1329066),(844133,357527,1790495),(963081,697379,1302493),(575353,893662,277547),(960490,1711094,1500763),(14724,130428,650742),(97803,210990,813732),(754666,1642319,1569689),(880900,306936,869098),(418197,1793742,1738336),(744755,1463122,1364896),(864913,458802,169289),(823183,94863,3197),(700610,1713626,1246919),(655639,1203485,403303),(1199,1330028,1465035),(641621,1908442,701292),(517554,1964025,335712),(868288,1120295,502092),(909748,1262844,467871),(349318,1427299,1336724),(255760,155183,939808),(765753,55988,794083),(341002,260978,1489712),(737823,1331692,1835896),(912756,395357,1413010),(66044,1271584,1191500),(200349,1740817,1834039),(961565,1207861,869074),(595079,251020,66156),(232474,820426,843616),(250207,191957,1828063),(842369,776240,1471844),(1014540,1748699,1190076),(149417,2056293,877085),(842195,243367,1619391),(569367,76320,1388726),(469731,1269835,1486894),(95647,45376,98105),(84354,408087,347446),(1041469,2015429,933972),(335602,2035689,133980),(917596,387915,543639),(532615,1505993,1471187),(1046450,259827,330693),(978148,1005026,936095),(513055,441611,1106402),(114356,1524956,1855866),(316090,1679288,1021871),(578046,128105,1904298),(305231,1964967,1177352),(740884,1424695,1266633),(130874,47779,1584367),(574034,1141345,146),(348915,892588,1853621),(854031,1301493,81601),(967049,212862,1037216),(566529,1753015,683554),(213073,545092,654434),(1010658,146810,1756862),(838261,463113,979144),(632486,150936,104558),(573813,1356702,1696693),(616162,631372,1725369),(301631,734620,1835043),(466605,914503,2042997),(96084,378155,1703758),(625253,128016,870607),(836696,1056203,394268),(403599,979646,1150419),(332448,82584,2095937),(603614,1250920,2019637),(253868,211648,1327684),(304433,2072480,2052214),(192801,820566,175044),(198592,418080,1756257),(861371,545539,1521598),(195801,751945,273724),(34575,1896662,2069515),(642540,1534273,30890),(1028968,986115,842671),(688558,1758099,1991346)]
def ops : ℕ := 0x8001000c00400140060020007002400a002c00c004000d0038011005000f004bfff007c01300540170058019006801c006c018008001d007802100880230090026009402700a002c00a802900b402e00ac02f00cc03100c003200d003600d403700e003900e803b00f3fff00f403e010804700fc043011004101140400118048012c049012804d01380510150055fffc04c013c0500158059014c052015c058016805e017005b018005d0184062019c063019006501a406601a005f01a806b01b406c01bc07001c806e01d007301d407101d807901dc07b01e007d01fc07afffc07e01f0081020008302080850228084021808802380890233fff022c08d023c08702400930244092025409402580970264098027409a026c09e02900a5028409f02700a202800a6029c0a302a00a902b00aa02b40b002c40af02b80b402d80b3fffc0ab02c80b802d40b702e80b902ec0bc02f40bf02f80c003040c2030c0c403140c9031bfff031c0c803280cc03340cb03380d0033c0d103540d203500d3036c0d603640d8035c0da03780dc037c0e103740e203800e303940e803900e703a40ea03b80e603b00ed03cc0eb03bc0f2fffc0f503c00f403e40f103d80f803dc0fc03ec0fa03fc0fd03f81000404102040c104fffc10504201070418109042810d042c10c044010e044410f0450116044c112045c11a0460115047011b046411e0484122047c11d0490120049c126049412304a01b904ac12dfffc1bb06e81be06f01bd07001c407041bf07081c5070c1c907181c7072c1ca07201cc07381cdfffc1d007481d4073c1d1074c1d607601d5075c1d907681dc07801de07741db078c1e4077c1e907841e507881e6079c1e807b41ea07b01ee07bc1eb07c01f407c41f307c812efffc1f507d81f807dc1fb07e81f907f01fd08001fe07fc2040804203082020208142060824207082bfff083820d082c2100830214083c211084c2120854216085c218086421a088021b087421e087c21c08882250884223089822408a022a08ac22708b422c08a423308b812a08bc23008d3fff08c423208dc23508d823b08e423a08f023d08e024008fc241091024208f8243fffc2460914248092c247092424c093424a093c25009382510948256094c2570950255096025e0968259096c25c097425f098026109942680988266098c26709a426a09b0129fffc26409ac26e09d426d09c826f09d027009e827309dc27109d827809e427b09f027e09f7fff0a002870a0428309fc2840a0828b0a142890a1828c0a342880a3828f0a282930a402910a482950a502970a782960a602990a8829b0a7029a0a7429f0a842a50a8c2a40a8012cfffc2a60a9c2a80aa82a90aac2ad0ab02b10abc2ae0ac82b00ad42b60af82b70ae02b30ae42ba0af02bbfffc2bd0afc2b40b002c10b082c30b102c50b182c70b202c90b282cc0b2c2cd0b4c2d50b382cf0b402d10b502d60b682d70b482dc0b602d90b6c2dd0b782e40b7c12ffffc2e00b8c2e10b882e70dc82e60b942e80dcc3750dd83740de03770de83790df037b0df7fff0df837f0e0c3800e083840e043860e2438a0e1438b0e1c38d0e2038c0e3c3900e383930e443920e543940e5839a0e6039c0e5c3990e6c39e0e7439f0e843a40e803a20ba4130fffc3a50e8c3a80ea43a60e9c3aa0ebc3ab0eb03b00eb43b10ec83ae0ecc3b60ed03b70ee83b50ee43b80ef3fff0eec3c10ef43be0efc3c00f0c3c40f083c50f1c3c90f203c60f283cf0f2c3d10f303cd0f383d60f503d00f483d30f5c3d80f543db0f643da0f783df0bac132fffc3dc0f743e10f883e00f8c3e40f943e60fa43e70fa83eb0fb83ec0fc03e80fb43ef0fc43f3fffc3f40fc83f50fd83f70fe83f90ff03f80fec3ff100c40210003fd0ff84011014409101040b101c40a1018408103440f1030410103841410444151048416105c4180bb4134104c41afffc41b106441e107c420107441c1088421108c425109842410a042710a442a10affff10b042d10cc42e10bc43510d843010d043110c843810dc43910e843c10ec43d10f843f110044111084431110445111c4461128448112444d113044b113c44e11404510bbc136114ffff1148457115045b115845811684591194455117445c1178461117c462118c464118046a11a046611a7fff119c46d11b046f11ac47011cc46e11d447111d847211e047911e847711d047b11f847d120847c121447f1204480120c486121c489122848812304840bb0133fffc490122c492123448f1238491124c494125449912604961278497127449a127049b127c4a01287fff12904a212944a612a053014ac52c14b852f14b453114c853314d053614d453c14dc53814f453a14fc53914f854014ec5421504543151054a151454915184a30ba8131fffc54d151c54b152054c153854f1544550154c552155855715505551560559156c55e1568560fffc55d1570563157c561159056e15a05661594562159c56b15a856915c056c15b457515bc57415c457215e857315d857715ec57915e057c15f857d160058115fc4a70bb8135fffc582161058316185871614589162058a163058b164058e16345921644593163c594165459bfffc599165859f165c59a166059c16785a416745a516845a0168c5a216985a716a05aa16a45ab16b05ad16b85af16c45b016c85b316d85b416dc5b916d45ba16e04a90bc0137fffc5bb16f05bd170c5be17045c517005c917085c616fc5c717105c817285cb17345cf17385d0fffc5cc17445d317485d417545d617605d7176c5da17645dd17705e217785e1178c5e017905df17945e6179c5e817ac5e917a85f217b45ef17b05ee17c05f117cc4ab0bc8139fffc5f517e05f717d85f917ec5f417e85fd17f05fe17fc600180860118186031810605181ffff1820609182c60a183060f183860d1840611184861318586141854618185c61b186461a187461c187c61e18846201888625188c624189862718a062c18a462d18a84aa0bc413818ac62f18b8631fffc63318c063218d463418d863718f0638190063918f463a18ec63f18f86441904642fffc64319146461920649191c64c193464a192c652193c650193865319446551950656195c65a1964658196c65c197865f197466419806e41988661199c4ae0bd413c1b97fff1b9c6631ba06e91ba86ed1bac6e61bb06ee1bc06f11bc86f31bbc6f51bd86f41bdc6fa1bf3fff1bec6f91be06ff1bf47001bf87021c047051c0c7041c1c7091c2070b1c1870a1c4070c1c4470f1c3470e1c4c7181c487171c547141c6c7161c7471919984ad0bd013bfffc71a1c7071e1c7c7201c847261c8c7221c907281ca47251ca872b1cb07271cb472f1cc072e1cc4735fffc7331cd07361ce07371cec7321cf873a1cf47421ce473f1cf07411d0c7441d147461d007471d2074d1d2474b1d3074a1d387511d3c7541d4875319944ac0bcc13a1d57fff1d5875a1d407571d6075b1d707591d787611d747621d907681d8075f1d8c7661d9c769fffc7651da876b1db076d1dc076e1dcc7751ddc7721dc477a1de07741dd87791dbc77b1df077f1df877d1e047801e147821e0c7841e187871e2478a1e2078c19b44b40bec1421e3bfff1e2c78f1e347921e407931e447941e547961e5c7981e6c79c1e6879d1e6479e1e8bfff1e7c7a01e847a31e947ad1e987a41e9c7a91ea07ac1ea87ab1eb87af1ed07b21ecc7b11ee87b01ed87b51ee07b91eec7be1edc7bc1f007bf1f147bd1f087c119a44b00bdc13e1f13fff1f207c31f307c91f1c7ca1f387cf1f347d01f2c7d11f547d21f187d61f4c7db1f5c7d81f507d9fffc7da1f707dd1f7c7de1f807e11f8c7e21f907e51f987e71fa47eb1fbc7e81fb87ed1fc07ec1fa87f11fcc7f61fc87f71fe07f51fd07f91fe87fb19ac4b20be41401ff07fd1ff8802fffc8001ffc80320108052018801201c80a2020810203080b2034809204ffff203c814203881620548122044818205c819206c81c206881d208081e207c822209082622808a1227489e228889f228c8a4229c8a522a48a622a08ab22a882719b84b50bf0143fffc8ac22b88ad22bc8b122c88b022cc8b522e08b622e48b422dc8ba22f08bd22f88bf23088c1fffc8c623008bb230c8c423148c8231c8ca23388cf23248cb23408cd23308d123588d2235c8d5234c8d923608dc23508e023748de23688db237c8e4239882319a84b10be013f239c8e223848e323948eb23a08e923b48ea23b88ef23b3fff23c48f223c08f423d88f323d7fff23dc8f823e48fb23f090124008fa24108fe23f490323fc90224189082424905241c90b243090d243890a243c914244c91024449122454916246091c246482c19cc4ba0c04148fffc91a246c921245c91d2480922247891f248c92424a0925249c929249892a24ac93224b493424b092f24c092efffc93324d493d24c493624e093724e493a24ec93e24f093f25009412508943252094425149472518949252c94a253494c254494f254082519b04b30be8141fffc94e254c9562548959255095a2554957256c95e256095c257c960257496325889652587fff2598964259c96825a896b25a496d25bc96e25c097225c496c25d097325d497625e097725ec97a25e497e25f097d25fc98026109812608985261c983261882119a04af0bd813dfffc98a262c988264098d262498c263898f264c9922644994265899926549972668998266ffff26709a226789a0268499d268c99f26989a426949a8269c9a926ac9aa26b09ad26bc9ae26c09b226c49b326d09b626dc9b926f49ba26d49b826fc9bc26f882d19d04bb0c08149fffc9bb27049c027089c8270c9c6272c9c427289c727149cd27249cf27309ce27489d0274c9d427609d6275ffff27689d127709d527749d927789df27989e5276ca562780a572964a5b2974a58297ca5a2978a602970a62299ca64298ca652984a69278882919c04b70bf8145299bfff29a0a6c29b4a6a29aca6f29c4a7729b8a7429cca7529c0a7229e0a7a29eca7929dbfff29f0a7f29f4a8129f8a802a0ca822a14a842a24a8c2a38a872a18a882a28a8b2a34a922a40a8f2a54a912a5ca982a4ca942a58a9b2a64a9a2a70a9f278482819bc4b60bf4144fffcaa12a8ca9d2a78aa52a80aa42a88aa62aa0aa72aa8aa92aacaac2ab8ab02ab4aaf2ad7fff2ac4ab32ac8ab62ad0abb2adcab92af0abd2ae8ac12ae0ac32af8abf2b00ac52b18ac42b34ac22b1caca2b20ac92b2cacc2b38ad02b3cad22b44ad4279082b19c84b90c00147fffcad32b54ad82b58ad92b68add2b5cade2b70adb2b7cae22b84ae82b94ae42ba8ae02b9cae32b9bfff2bb8ae92bacaec2bc0aef2bb4af12bd8af32be0af42bc8af92bdcaf52be8afb2bf8afc2bfcafd2c00b032c04b022c14b042c18b072c2cb0827b483419ec4c20c241502c27fff2c28b0c2c34b102c3cb112c48b0e2c4cb142c54b182c58b1a2c64b1f2c5cb212c6cb1cfffcb1d2c78b202c88b232c90b272ca0b292c94b262ca8b2c2cacb2d2cc0b2e2cc4b332cbcb322cd4b392cd0b362cdcb382ce8b3b2cf4b402cf8b3f279c82e19d44bc0c0c14a2d08b41fffcb432d14b442d18b492cf0b4a2d1cb482d30b4b2d34b4f2d38b502d4cb542d44b572d54b56fffcb522d64b582d6cb5a2d70b5e2d74b5f2d84b622d80b6c2dacb642d9cb652d8cb662db8b692da0b6a2dbcb772db4b732dc0b722dc4b74278c82a19c44b80bfc146fffcb752dd8b782de8b792df0b7d2df8b7b2dfcb812e08b802e18b832e14b842e1cb882e27fff2e30b8e2e2cb8d2e28b912e40b942e3cb922e54b932e58b992e6cb972e60b9a2e70ba62e74b9e2e7cba0303cc113058c103048c133050c173054ba227a483019dc4be0c1414c3063fff3074c1a3070c19306cc213078c1f308cc203090c2730a0c293088c2630b0c2d3094c2b30abfff30c0c2e30c4c2f30c8c3430d8c3530dcc3930e0c3a30f4c3c30ccc3b30f8c3f3100c463108c45310cc413110c49311cc4a3134c483130ba827bc83619f44c40c2c152312cc4e3143fff3144c53313cc543160c523154c563168c573170c5d316cc5e3164c61317ffff3188c60318cc65319cc6631a4c6431a0c6a31acc6c31c0c6e31d4c6d31c4c6f31dcc7231ccc7931d0c7a31ecc7e31f4c7831d8c7c31fcc813214ba727b883519f04c30c28151320ffff321cc803208c843224c883218c8a322cc8c3234c8e323cc903244c943248c933267fff325cc953260c9a326cc9c3258c9d3278ca33280c9f3288ca63284ca4329cca532a0ca932a8cab32b4cae32c8cac32c0caf32c4cb532cccb432d8ba327a883119e04bf0c1814d32dccbbfffccbe32e0cb93304cba32f4cc032f0cbf3318cc33308cc43314cc73320ccd3324cca3333fff3338ccb333ccd03344cd43348cd6334ccd53370cd73364cd8337ccde3368cdb3374ce1338cce03398ce43394ce733a8ce833a4cec33acba927c083719f84c50c301533388cee33b4ceffffccf133c0cf233cccf933d0cf633d4cf733e0cff33e8cfc33f4d0133eccfe3400d043408d03fffcd053418d073420d0a342cd0c343cd093438d0d3440d133450d153448d16345cd183464d113468d1c3474d1b3480d1e347cba127a082f19d84bd0c1014bfffcd21348cd243494d223498d2734acd2834a8d2934b4d2c34b8d3134bcd3334c0d3234d3fff34dcd3834e4d3534d8d3a34f4d3b350cd3c34fcd4034f8d413514d463508d44351cd4b3520d493528d4d3530d4e3544d543554d50353cd533558baa27c483819fc4c60c34154fffcd52355cd5b3560d5a3720d5f3580d593584d5c358cd623724dca3730dcd3748dce3744dcf3740dcb3753fff374cdd53758dd8375cddb3778dda3770ddd3784ddf3764de23780de43794de3379cde637a4dea37a0ded37acdec37c8def3590bab27c88391a004c70c38155fffcdee37c4df037ccdf437dcdf537d8df837e4dfa37f8dfc37ecdfd3804e003808e033814e0437fce06fffce073820e093830e0b3828e133834e0e3840e0f3848e153844e193850e173858e1c3860e1b3868e1d387ce213878e22388ce263594bac27cc83a1a044c80c3c1563893fff3880e2538a8e2838ace2738a4e2c38bce2d38b8e3038d0e3138cce3238dce3538e7fff38f8e3638e0e3a38f0e3d38ece423904e40390ce4438fce453928e4e3918e473920e4b3934e4c3940e49393ce52394ce553950e513958e5b35a0baf27d883d1a104cb0c48159fffce573964e5d3968e583970e5e3980e64398ce613988e5f399ce653998e6b39a0e6939abfff39c0e6c39bce7139b4e7439b8e7339d8e7239dce7539e0e7939fce7b39e8e7e3a00e7c39f4e813a20e843a08e853a0ce873a18e893a28e8b35b0bb327e88411a204cf0c5815dfffce8c3a34e8e3a3ce913a4ce903a48e973a58e983a50e9b3a54e993a68e9c3a74e9e3a98e9ffffcea13a80ea33a88ea43aa0eaa3a9cea53aa4eac3ac0eab3ab4eae3abceb13ad4eb23acceb43ad8eb83adceb93b0ceba3af4ebb3af0ec23598bad27d083b1a084c90c40157fffcebe3b00ebf3b1cec43b14ec63b24ecb3b28ec13b38ec83b30ecf3b34ed13b4ced03b50ed63b54ed7fffced93b60ed23b70eda3b74edb3b88ede3b80edf3b8cee13b98eea3b90ee53b9ceec3ba0ee93bacef13bd4eed3bbcef33bb8ef035acbb227e48401a1c4ce0c5415c3bcbfff3bd8ef83bd0ef93be8efb3bf8ef73c04f033bf0efd3bfcf003c14f043c1cf023c20f0bfffcf093c28f0d3c18f0c3c38f0f3c50f103c70f183c44f123c54f133c64f1b3c68f1d3c78f1f3c90f833e08f813e1cf843e28f893e3cf2235a4bb027dc83e1a144cc0c4c15a3e20f8b3e30f91fffcf863e14f8e3e4cf943e34f963e40f9a3e48f983e5cf953e64f9b3e74f9e3e70f9ffffcfa13e8cfa03e90fa53e88fa73e98fa83ea4fab3eb4faa3ec0fb73eb8fac3ec4faf3eccfb23ed4fb63ee0fb93eecfb43ef0f20359cbae27d483c1a0c4ca0c441583ef7fff3ee8fbe3efcfc03f08fc13f0cfc43f14fc63f1cfc83f2cfca3f24fcc3f34fd03f3ffff3f38fd43f44fd33f54fd73f48fd93f58fd83f70fda3f7cfdd3f6cfde3f88fe03f84fe33f90fe83f94fe73f98fea3fa4fec3fb8fed3facf2135b4bb427ec8421a244d00c5c15efffcff03fbcff13fc8ff33fd0ff73fd8ff53fe0ffa3fe4ffb3ff0ffe3ff4fff4009000401bfff400d0014025004401d00c401500a403900d402d008404500f404901340550164041014405d0194069018407101b407901d407d0214080f2535b8bb527f08431a284d10c6015ffffd02240a1027408d024409502a409902940ad02f40b102d40c103140b903340d903240dffff40d103940d503a40e103b40f503e40f104040fd0424121044410d0454105046412d052411d049413104a413504e413d050414d0514154f2635c0bb727f88451a304d30c68161fffd054415d059416905b4159060416105c4179062417505f41850634191068419d06641ad0694197fff41b106e41a906f41b507641c907041c507341d107741d507841e507c41f507a420107b420507f41f9084420d08542090864228f2735c4bb827fc8461a344d40c6c162fffd08b423108e42210874235089423d093424109242450964251097426509b42550984277fff42690a2427109f42790a4429d0a042850a342950a942990b142ad0ae42a10ad42b10b042bd0aa42d10b242cd0b642dd0b542e10b942f0f2935d4bbc280c84a1a444d80c7c166fffd0bb42f50ba42f90bf430d0c043090c443050c543190c743290c843250cb43490cc43350d1434d0d4fffd0d5435d0d943590d843690dd436d0de437d13a44f10e044ed13d44fd13e450514245111434529147450114b4519145439cf2e35dcbbe281484c1a4c4da0c84168433bfff4521149454d150453d14c453515145491574555154455915b456115c456915945790e2457515f4581161fffd164458916545a9168459916745b116b45b516e45bd17045a517145dd17345d917545d117b45c917945e917d433cf163574ba427ac83219e44c00c1c14e4603fff45f117f460517e4615184460d1864609189461d188462918b463d18c4641191465d18e464d194fffd1924661196466d199465519a467119d46791a3468119f46851a446991a5469d1aa46a11a946ad1ac46b91ad46c11b14384f2835bcbb627f48441a2c4d20c64160fffd1b346d91b946f11af46c91b446ed1b546e91be47011b846f51bf47051c247151c34713fff471d1c847251ca47191cf47391cd472d1d147411d647511d8475d1d347491d547691db47651dc47791dd478d1e0477d1e447891e54398f2d35d0bbb28088491a404d70c7816547991e8fffd1e9479d1eb47a91ec47bd1ed47b91f047c91f147cd1f547e11f447e91f747e7fff47f11fd47ed20047f9201480920547fd204481d2034825206483520a483d20c48212114839210484d214484921548592174869218438cf2a35e0bbf281884d1a504db0c88169486521cfffd21e487d21b488521d488d2224899225489d22448ad22a48a122c48a522d48bbfff48c923148c122f48cd23448d923848f523b48dd23f48e523a490523c48f92404911243491524249252474921246492d24d493d24c43b0f3335e8bc1282084f1a584dd0c9016b4939250fffd25149512534955252495d2564961259496d25a497125d498125e49a5261498bfff498d26549ad267499126c49a927749a126649b926d49bd27049e127549cd27149e527649ed27d4a0527a49f127f4a0d2f34bd127e43a0f2f35d8bbd281084b1a484d90c801674a1bfff4be52f64bd52f84bdd2fa4bf53004bed2fc4c052fe4c0d2ff4c113064c153024c23fff4c1d30b4c3d3094c4130a4c3930c4c493144c353164c453154c4d3184c5d31d4c6531a4c793204c7131b4c9531f4c853234c8928043a4f3135f0bc328288511a604df0c9816dfffd28249c92844a1528a4a2d28d4a3d28c4a392904a452944a592924a5d2934a6129f4a67fff4a692a04a8529b4a1d274497d24a48d5220482d1f647851cc46dd1a24635178458d14e4c913284c993274cb13294ca932b4cb52a243a8f3035e4bc0281c84e1a544dc0c8c16a4cb9330fffd32f4cc93314cd53334cdd3364cd13394ce133a4cf533b4cf133f4d0133e4d0bfff4d053484d1d3454d113494d0d34b4d1934c4d3534f4d2934e4d413514d493544d553574d4d3584d6535e4d693564d8135c4d6d2a343b4f3435ecbc228248501a5c4de0c9416cfffd3654d7d3624d853674da93694d753634d913664da136d4dad36f4db13714dcd3704dbbfff4dc93754ddd3744dd93794ded37c4df93784de93824df53804dfd3814e193844e1d3854e313884e413894e0d38a4e3938b4e352a743acf3835fcbc628348541a6c4e20ca41704e4d3944a7138f4e453954e6139d4e5ffff4e493964e6539a4e7139b4e9939e4e7d3a04e893a34e853a54a93fff4e913b24ea93a84eb53a94ead3ae4e9d3ac4ed13af4ecd3b14ec13b54ed93b74ef13b94eed3b84ef53be4f012954370f2335a8bb127e083f1a184cd0c5015b4efd3ba4f07fff4f093c34f153c44f193c74f213ca4f253cb4f313d04f353ce4f453d24f3d3d34f67fff4f513d54f593d74f793dc4f753d84f7d3da4f6d3e14f813e24f8d3e44f953e64fa93e74fad3f04fa13e94fb53ec4fbd2aa43c4f353604bc8283c8561a744e40cac172fffd3f44fb93f14fc93f34fd53f74fd93fa4fe13fe4ffd3f94ff13fb4ff54055001401500bfff500d40450194075021409502940b503140d5039411504140f505d41350514125055418506941d5059419506d41e507141f508d2a543b8f3735f8bc528308531a684e10ca016ffffd422509d4205085425509142650a142950b142a50ad42f50b942d50d543250d943050cffff50dd43d50c543950e143a50d143c511144350f943f5119445511d448512544a513544b513144e513d450514d451516145d51492a943c0f323624bd0285c85e1a944ec0ccc17a5173fff516945f52b545952b14b352c54b252c14ae52d94af52d14b852dd4bb52d54ba52e54bd52f3fff53014bf53054be53094c5530d4c6531d4c453254c853314ca533d4cb53394cd53414d153494d353554d753514d651792ab43c8f393600bc728388551a704e30ca8171fffd4d853694d9536d4dc537d4dd53794e253914e053854e353954e653a54e753a14eb53b7fff53b94f053bd4ea53b14f153d54f353d14f653c94f753e54fa53ed4f853f14fd53f9501540d4ff54015055419502541150751852a643bcf3635f4bc4282c8521a644e00c9c16e5437fff542150a542550c543d50e542d5105445514545551354495175459519546151a547951b547151dfffd51f548152354915215489525549952a549d52954a152b54b152d54b953154bd53054cd53554d153254dd536516d2a843d4f3c360cbca28448581a7c4e60cb417454e3fff54ed53a54e553c550553d550153e550954354fd5445519545551d548553154a552554f553954b5537fff5545553554955855415565551555555d559556955b557155e5575563557d560558556755895645595568515129d4390f2b35c8bb928008471a384d50c70163fffd56955a956655ad56d55bd56e55c157155b157255d157555cd57655e157755e957955fbfff55f157d55fd581560158255ed5845615586561d583562158c562558b563558a563d58e5645592564d59556595a0564159851892ac43ecf3a3628bd1286085f1a984ed0cd017b5651597fffd59b566559d567159e567d5a456695a256855a3569d5a656955a856ad5a956b15affffd5aa56b55b056c55ae56c95b356d15b556d95b856ed5bd56e55c156dd5ba56fd5be56f15c057115c6571d5c2570d5c551912b443f0f423630bd328688611aa04ef0cd817dfffd5ca43cd5cb57215c957355cf57315ce57415d257455d657515d557615d3575d5d957690fefffd5dd57795db578d5dc577d5e057855e457955e257995e757a15ec57a95e957b55f357ad5f057c55f557b95ef57c95ff51812ae43f4f44362cbd228648601a9c4ee0cd417cfffd5f957dd5f457d95f857f15fd580560057f960258116055819603581d608582560a583560b5833fff584560e585560f58616125851617584d666599561a59a166759b966959a966b59b166f59c167159c967459cd616518d2b543fcf433634bd4286c8621aa44f00cdc17efffd67559b567659dd67a59f56785a0967b59e567c5a0167e59fd6815a116865a156835a2ffff5a1d6895a2168d5a316915a2968e5a3d6925a416935a596945a556975a616995a6969e5a6d69c5a756a05a856a55a8d61951b52b64400f453638bd528708631aa84f10ce017ffffd6a251bd6a45a9d6a65a7d6a85aa56ab5ab16ae5ab56aa5abd6b15acd6b05add6b25ad16bafffd4715ad96b55aed6b85b196bd5af16b95b096be5afd6c05b0d6c15b116c85b156c95b316cb5b1d6cd5b296ce5b3d61d51c92b74408f493640bd728788651ab04f30ce8181fffd6d05b456d25b516d55b4d6d75b596d85b656da5b756de5b856db5b716df5b896e05b956e65b8ffff5b9d6ed5ba16e95b916ec5bad6ef5ba96ee5bc96f35bd16f15bc16f65bdd6fb5bd56f85be96f95bf17015bf561b51c12b94404f47363cbd628748641aac4f20ce4180fffd6fe5bfd7025c017045c0d7055c1d7065c257085c2970b5c3170d5c3970f5c517125c4ffff5c457155c417165c5d71c5c6571a5c6171e5c6d71d5c7d7215c897205c917235c957265c9d7295ca172a5cad72c5cb962651952b84410f463648bd928808671ab84f50cf01835cbffff5cb57315cc97335cc17345cd57385cd97375ce973d5ced7395d0573c5cf97405cfd7435d09745fffd7445d197475d217495d3174a5d357515d2d7505d4d74e5d3d7525d557575d597545d617595d6975b5d7561e51a12af43d8f3d3610bcb28488591a804e70cb8175fffd75c3d2d75e5d7d7645d817615d897635d997675da176b5d9576c5db976a5da57715db4f48fffd76f5dc17725dd97735dd17755de57785ddd77b5de977c5e0177e5e0577d5dfd7835e1d7825e1578c5e117885e1962751d52ba440cf4a3644bd8287c8661ab44f40cec1825e37fff5e2d78e5e3d7905e457935e517925e557965e617975e697995e8179b5e8d79d5e7ffff5e7179e5e917a25e997a15e957a75ea17a95ead7aa5eb17b05eb97ad5ec57b65ebd7b55ee97b85ef97b75ee57bf5eed61c51d12bc4414f4c364cbda28848681abc4f60cf4184fffd28851017bc5f0d7bd5f057c05f097c45f157c75f2d7c65f297c85f318215f4981f60812bb5f39822609946efffd81e609182360a5825609d82860ad82a60b583060b182f60c583260b983360dd83460e18355ec95fb51052894340f173578ba527b083319e84c10c2014f60e7fff5f3d83660e983b60f183e60fd83d6109843611184061158476119848612d84161317e0612bfff6135849614184e615584f6145856614985361518576161859616985b617585c618185e617d86161898635f4162051cd2bf4418f4d3650bdb28888691ac04f70cf818558a3fff5f35864619586761a162a61ad86661bd86961b586c61c586e61c187261cd87461e962b61dbfff61a987757e98785f5187b61e587561f588061f187e620988161fd88662158836221884621d889623588a5f4562d51d92c14420f4f3658bdd289086b1ac84f90d00187fffd88f623988b624188c62458946255899625d892624d89d6259898627189a626d89e6283fff62898a1627d8a362918a662ad8ac62958a762a58ae62a98ad62bd8a862c18b262c58b562d18b362e58b862d98bc5f7d62951e92bd442cf523664be0289c86e1ad44fc0d0c18afffd8bd5f4d8ba63098b762ed8c162fd8c363018cc62f98cd63118c563258cb63198c763298c8fffd7e163398d4633d8d363418d163498d563798da635d8d8636d8d663658dc63758e1637d8e063998e763958e25f8d62c51dd2c0441cf4e3654bdc288c86a1ac44f80cfc18663918e9fffd8e363a18eb63a98ed63b98ec63c18f863bd8f463c98f563c58f363d98f763ebfff63e58fd63ed8fe63fd90063f1902640d90164159076411909641990d642d90c642190a6439913644590f64519125f8962f520d2be4444f58367cbe628b48741aec5020d241906441915fffd9176459918646591b646991c647991f6489923647592064919256485927649bfff64a192964a992e64ad92c64bd92d64d193364d593064c593264dd93864d994264f993a64e593b64f594064f19435f9162e51e12c24424f50365cbde289486c1acc4fa0d041886507fff651d93f6515630651994c652194d6511949652d94f6529950654594e654d952655963cfffd954655d959656195a655595b657595c6579963657d96065859626591965659996765a196965a996b65b196e5f9563151e52c94440f573678be528b08731ae85010d2018ffffd62165bd96d65c146765c597265cd97665d197565e197965dd97a65ed97d65f198366154826605636fffd98765fd9846619988676d9d8675d9d967699dc67759de67959e167899df67819e4678d9e767a198a5f5562251a52b043dcf3e3614bcc284c85a1a844e80cbc176679998967a59eafffd9ed67c19ec67bd9ee67c59f267cd9f467e19f667dd9f967d59fa67effff66319fd67f99fc68059ff6809a04680da066815a076825a086829a0c682da0d6841a116839a0f684da12685999c5f9963251ed2c34428f513660bdf289886d1ad04fb0d08189fffda145f9da17662da186879a196875a1f6869a1b6881a1c6885a236891a22689da2568a17e8fffd99868a5a2c6899a2b68b5a2e68bda3068c5a3868cda3268d1a3568d9a3768e9a3c68eda3968f5a4068f998d5fa5640521d2ca4454f5c368cbea28c48781afc5060d341946907fff6915a426919a436911a476925a4b6921a4a6935a4f6931a4e6945a506955a576961a526959a5afffda59694da5b6971a5f6985a5e6981a646975a636989a666995a6b699da6869b1a6a69c9a6e69c19905f7562451ad2b243e4f40361cbce285485c1a8c4ea0cc417869bda7169dbfff69d1a7569b5a7a69cda7869dda7969f5a7b69f1a816a01a836a15a8469fda82fffda876a21a866a39a896a2da8a6a31a8d6a3da906a45a956a49a946a65a9a6a6da966a5da986a75a9e6a7d9995fa963d51f12cb4448f593680be728b88751af05030d28191fffd6356a91aa06a71aa16a8daa26a9daac6a95aaa6aa5aab6a99aaf6ac9aad6ab9ab06ac7fff58edab36ad1ab66ad5ab76ae1abc6aedab96b01abe6b09abf6ae9ac46b0dac56b05ac76b21aca6b3dac66b4d99d5fad63e51f52c4444cf5a3684be828bc8761af45040d2c1925217fff5fb199a6b35acb6b25acc6b41ad16b51ace6b55ad66b61ad76b71ad96b79adb6b6bfff5211ae65fd99926b7dadd6b8dae16ba1ae26ba9ae96bb5af16badaf26bb1aef6bb9af06bd9af86bcdafd6bd59ad5fd164152212ce4458f5d3690beb28c88791b005070d381956bf9af46bfdb026c15b00fffdb066c11b036c05b076c25b086c29b906c35b936e49b946e67fff6e45b126c39b0c6e59b956e7db986e6db976e71b9a6e89ba06e95b9d6e85ba66e9db9e6eb1ba96eb9bad6c3d99b5fdd64752392cc4470f6336a8bf128e087f1b1850d0d5019bfffdb0b6ea9bb06ec5bab6ebdbb66ea1bb56ecdbb26eddbba6ed1bbb6ef9bbc6ef5bc16efffff6f01b136f0dbc26f11bc56f21bc66f25bc76f31bcb6f29bcf6f41bd16f49bd76f4dbd46f55bd66f61bd96c519a05fd564252252d0445cf5e3694bec28cc87a1b045080d3c196fffd6336f69bdd6f79be06f6dbe46f71be76f95be66f7dbeb6f85be86fa5bed6fa9bf16fbbfff6fb16346fc1bf26fd5bef6fcdbf46fd9bf96ff1bfa6ff5bfb6ffdbf86f8dbce6ee5ba47001bfe7005c026c5599f5fe163f52192cd4450f5b3688be928c08771af85050d301936c59c06fffdae45f5dc03663dc047015c09701dc0a7021c0b7035c0f7039c107045c127067fff70559a15f59b19704dc147059b10705dc1a7081c18706dc1c707dc237075c1e7095c227091c297099c276c619a35ff164352292cf4460f5f3698bed28d087b1b085090d4019770a3fff66bd9ae70a9c2e70adc2c70b5c2f70c1c3470d5c3170e1c3270cdc3970f1c377527fff66799a270e9c3b70f9c427105c3f7101c4470f5c437115c46711dc4a7121c4c7529d4b7135c497579c4e6c5d9b55fe564552312d34468f6136a0bef28d887d1b1050b0d48199fffdb1b5f6997e7145b1c713db1e7141c527159c54714dc587155c577165c5d7169c5b7179b1afffdc625f659946c7dc636bddc657199c5c7191c6871a5c6771a9c6b71b1c6d71b9c7671bdc7071c9c736ca59b05fed644522d2d14464f60369cbee28d487c1b0c50a0d44198fffdc7166c5b1d71d1c7871ddc7b71e5c7e71e9c7d71f1c7f7205c807209c837219f187215b27fffd9a57211c8d721dc8c7221c8e723dc917259f177241c92724dc947d09c997c69c957261c9b7531c9a6cad9b85ffd64652352d4446cf6236a4bf028dc87e1b1450c0d4c19a5ff7fff66d1b527271c977289ca17291b217299ca37295caa72a1ca9729dd757629d617539800fffdb286659cac6ca9cad72adcbd72e1cb972d9caf7535cb775cdd4f75e1d74757dd5175d9f1b7621cbb6cb19b35fe964952412d24478f6536b0bf328e88811b2050f0d5819d7543fff7575d54754dd527589d557581d56758dd897631d8d75b1d777cb5f2f7c65f417cb3fff755dd6a7591d667595d6b75a1d6975bdd6775f5f2e762dd9e7641f307d15f317c71d6d75e5f587649ccb6cb59b65ff965252652d5449cf6e36d4bfc290c88a1b445180d7c1a6fffdb2f66c9cae72e9b3072c5cbc72f9d7c7561d7275f9d7a7609d87772dd7b7601d7f76459c4fffdc896cb9b367339cc072c1cbf7605d5a7639d8f764dd94765dd9f7665d847671da07655f59771dccf6cc59ba6005648523d2d64474f6436acbf228e48801b1c50e0d5419c6cfbfff6cf1cc17659da1730dda57689d9d768dda67691da776a1f437d59f447e09f577e03fff6d45b327309cc676a5daa76addae76cddb17e11fab76b1db276d9f5a7d19f347c7ddb476d5f8176fdcc76cf59b9600964a52452d7447cf6636b4bf428ec8821b245100d5c19efffd7b36c81b227345cc4731543b76e1db776f1db976f5dba7705dbe82eddbb770ddc0771bfff6d05cd06c95ccc5109dcd5ed1cd57725dc87731dca7739dd07745dd2774ddd483460bc82fdfae7755ccd6d0d9c2600d650525d2de4494f6c36ccbfa29048881b3c5160d741a4fffdb536da9cd2734dcd47359dcf7759ddd7761ddc7781dde7785de28351ddb8342125834bfff6d59cd873d5b37738dde372c9ddf779dde477a1de577b5de97799df377aa0e6835e0bd8499f5e786dce06da59be601564c524d2da4484f6836bcbf628f48841b2c5120d641a0fffdcd76025b4577c5df06ccddf477d5df277d9df77c29df877e9f077c19f057c11f037c0bfff78197ed6cfdb577365dfb77e5dfc77f5dfe7ebdfac77fdf897825f5f7d25f357c81e0783a5f0b7821ce16d9d9c66035654526d2e244a4f7036dcbfe291488c1b4c51a0d841a8fffdc6166ddb34782de0a7831c5f77adb547845e0f78420c27839e0d83f9e128395e1383ebfff747db396639e146d09e007869c9e7855e1d7c21f4778720fc8405e177879e1f834e0be83f5faa78c1ce46d559c5602d65352692e144a0f6f36d8bfd291088b1b485190d801a7fffdce77389b587cc9f5b7cd9f837ccdf887d29f997e560ec7e5df9684a20e8839e0fb8491b687d73fff73ddcf67885f857889f1d7efdf3780a1fad7e62139849df6b83fe0ea83560c084a5fd47969cf86d699a75fc163751f92c54430f533668be128a086f1ad84fd0d1018b7283fff7321c9d7369cdb7329cdc73a9ce573f5ce873e5cfa7399cfb73f9d0173fdd0a748bfff73f1d0b7401ceb7379cc972cdc9f7229c757181c4b70d9c217031bf76f89bcd6ee1ba384adf867881d236d2d9c3602965152612df4498f6d36d0bfb29088891b405170d781a5fffdd0c5fbdb5d788de027891d0d7899e357815e3278ce1167926114844e1128446110843dd207487fff5f6de316d1de4778d1e2578d9e7178ddf0984ee13c84b1e46840a0ed83620c3845df9a7971d0f6d719a45fb963952012c74438f553670be328a88711ae04ff0d1818d789ffff4b81e2f7445e2878e1e3978ede4b7915e3a7921e6479bde4a79c1e727a6de9a7a67fff4b61d247935e74793de737975e4c7901e2b7859e0177b1dd77709dad7661d8375b9d5984e9fc07b1dd126cd59c7603165552712e344a8f7136e0bff291888d1b5051b0d881a97939ce966a5b4079d9e75fffde5e7a71e9f7a75fb37e75e797e6dfb07f0dfc47f05fc77f0bfff7a119a66d6dcee7941f0d7a85eae78f5f1e7f19fb17e71f877c89f5d7d21f3a7c85f0c84f9fd57b11d276dad9c9603965752792e544b0f7336e8c01292088f1b5851d0d901ab7945d26fffde3e796de29794de547949e5f7999e637989e607995e7a799dedb7b69e7b7b61d34fffdec37abde9e7a15e777985e5778f1e2a7861e0377b9dd97711daf7669d8575c1d5b8539ffe7b65d2a6d999bb601964d52512db4488f6936c0bf728f88851b305130d681a1fffd8107c95cec7db5f6c7dbdf6e7dc9f707dcdf7484f61517dc6152859e1538542164858ffff7d317f27a19d0e7e79f617dd9f8b7ec9fd97f29fff853e14384ba11984120ef836a0c585b60297b19d356db59cc604d65a52852e844bcf7636f4c04292c8921b645200d9c1ae7913fff78b5e2c7955e5679a9e687a0de7e7a39e7879fde7c7a29e807a21e877ac1eee7bb7fff7b7de8b7a81ea27a25e8279a5e5878fde2e7865e0477bddda7715db0766dd8675c5d5c8599fdb7a31d286db19cb604965952812e744b8f7536f0c0329288911b6051f0d981adfffd7896be9af972d1e6b72d5e6c79b5e6e8759ec585061d37a8e16887421cf873a1cd8733fff6db9d106bedcef7a3dea55e29ec87b75fd67f5e165855213f84aa11584020eb835a0c187460007acdd296d119c8603d65652752e444acf7236e4c00291c88e1b5451c0d8c1aafffdd2566f1b6f74adee17a49ee27b8df108555f4b855a16986a21a7869a1a586921a38689b46fffdd36664dcf17a41eb28761ec97bbdfd8800a16a856214584c211b841a0f183720c786a602a7b71d2c6dc19c0601d64e52552dc448cf6a36c4bf828fc8861b345140d6c1a274ddfc57d83fff7ed5fdc80b1fda856a02b85be02f860217f85fa17d85f217b85ea17985e3fff7d91d137dd5fb47e7df8a8751fc986a9fdd800e16c855e14084b6118840e0ee83660c4860602e7bc5d386dc99ca6045658527d2e644b4f7436ecc0229248901b5c51e0d941ac7a37fff7451d397ac5eb47d3deb57ae1fde8075fc8806e01a8066018805e0168056014804ffff7b9dd177409ea47ada0307a45eca790dfdf7f2dfb67e85f8c7dddf627d35f387c8df0e850a01c7bc1d3a6dc59cd605165b52892e944c0f7736f8c0529308931b685210da01affffdd15746dd1666a1e417e39e427fd5fa07fcdff27fc5ff07fbdfee7fb5fec7fadfea7fa7fff74c19ab7b2dced7b92032807a001722dfe17f31fb77e89f8d7de1f637d39f397c91f0f8749ff47bddd3e6d219ce605565c528d2ea44c4f7836fcc0629348941b6c5220da41b05157fff73c9ea773cdea97a99ea88609fb888561ab85ae1d58846210883e20e883620c882ffff7b81d1874154567a51eb7875deac86b2005860e16e856614484be11a84160f0836e0c68849fe07bd1d3b6d659d0605d65e52952ec44ccf7a3704c08293c8961b745240dac1b27ae9ef2fffdb737b79ef57de600b802a0098022007801a044801202d810604080fe03e80f7fff7b95b5e7ae5eaa7b36035807e00d7fd9fe37f39fb97e91f8f7de9f657d41f3b7c99f1186b60427bd9d3c6dd59d1606165f52992ed44d0f7b3708c0929408971b785250db01b3fffdd3f6d7dd3d7f35e597b31ef386121c287061c086fe1be86f61bc86ee1ba86e61b886dffff6dd1ecf74122137375ebb8765e9386ba0458616170856e14684c611c841e0f283760c8870dff87be1d406d899d4606d66252a52f044dcf7e3714c0c294c89a1b845280dbc1b66c8dcdffffde957e8de9779f61ee87b61ec87ae1ea87a61e8879e1e687961e4878e1e28785efb74b9ed2fffe2146c91e81876a1c586c2031861a171857214784ca11d84220f3837a0c987be0467af1d036d299915f6161f51992ad43d0f3b3608bc928408571a784e50cb0173fffdd196b95ece7f89ed0866e19a8666198865e1968656194864e1928646190863e18e8637fff7badd1d6b822177af61f0876e1c486be049861e172857614884ce11e84260f4837e0ca86720347be5d416d259cf605965d52912eb44c8f793700c0729388951b705230da81b1fffdb386601eab73c20228086020817a037811e05b816a0598162057815a05581520538149b7866fdd437b47fff8122033809200c7fddfe57f41fbb7e99f917df1f677d49f3d7ca1f13885a05d7ab5cf46ce99825f25610515d29e4394f2c35ccbba28048481a3c4d60c7416474c5d427afa00ffffe06180da05f81ce072817207081be06e818206c81ae06a81a6068819ffff74b5d1a7b4e062810e038808e00e7fe5fe47f3dfba7e95f907dedf667d45f3c7c9df12886606d7be9d446d859d26065660529d2ee44d4f7c370cc0a29448981b7c5260db41b4fffe04a813204b81361b1886a2428906240871a23e88f623c88ee23a88e623888de23688d6039818ffff81c62187fea1f187721c786ca19d8622173857a14984d211f842a0f583820cb88fe04e7b51d1e6d819ac5fcd63a52052c8443cf563674be428ac8721ae45000d1c18efffdefc7519efd886e24489b626c89ae26a89a6268899e2668996264898e2628986260897ffff7b9a243741a21c7afe1f287761c886ce19e8626174857e14a84d6120842e0f683860cc89ba0757c01d476d919d5607166352a92f144e0f7f3718c0d295089b1b885290dc01b77b5ded6fffe08d81da08b822a0898222087821a0858212083820a081820207f81fa07d81f1eff7ba7fff81d2064813e03a80960107fedfe67f45fbc7e9df927df5f687d4df3e7ca5f14891a08e7b55d1c6d8d9aa5fc563851fd2c64434f54366cbe228a48701adc4fe0d1418cfffdb4f6e35b4c6e2db8a6e25b886e1db866e15b846e0db826e05b806dfdb7e6df5b7c6deffff6dddb656d35b3b6c99b116bf1ae76b49abd6aa1a9369f9a696951a3f68a9a1568019eb89c20787bf9d456e319d3606966152a12ef44d8f7d3710c0b29488991b805270db81b5fffdb8e82e20b782da0b582d20b382ca0b182c20af82ba0ad82b20ab82aa0a982a20a7829bfff6de608f81de065814203b809a0117ff1fe77f49fbd7ea1f937df9f697d51f3f7ca9f1589be0b97c05d486e3d9d6607566452ad2f244e4f80371cc0e295489c1b8c52a0dc41b87a61ec1fffe207881a2058812203880a20188021ff87fa1fd87f21fb87ea1f987e21f787da2717baa247fffe21d7a5a1f3877a1c986d219f862a175858214b84da12184320f7838a0cd88220797b01d076d399955f7162351a92b143e0f3f3618bcd285085b1a884e90cc0177fffdd0888ca23188c222f88ba22d88b222b88aa22988a2227889a2258892223888a221888227274ca248fffe21e88261f4877e1ca86d61a0862e176858614c84de12284360f8838e0ce88ce07a7b09d096d419975f7962551b12b343e8f413620bcf285885d1a904eb0cc8179fffe0a4828e0a282320a0827e09e827609c826e09a8266098825e0968256094824e09282460bafffe09081ee066814603c809e0127ff5fe87f4dfbe7ea5f947dfdf6a7d55f407cadf1689160a17ba1d2f6dd99bd601164b52492d94480f6736b8bf528f08831b285110d6019ffffe25d897225b896a2598962257895a2558952253894a251894224f893a24d893224b892a273fffe24988d221f882a1f587821cb86da1a18632177858a14d84e2123843a0f983920cf897a0a57bb1d336de99c1602164f52592dd4490f6b36c8bf929008871b385150d701a3
open Friedland.Binary.PivotSteps
def mask := geometric 8820 9114
def z0 : State := (blocks 8820 (row 20 21 21 P) 10 9114 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 8820 mask 16 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 8820 mask 16 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 8820 mask 16 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 8820 mask 16 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 8820 mask 16 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 8820 mask 16 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 8820 mask 16 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 8820 mask 16 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 8820 mask 16 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 8820 mask 16 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 8820 mask 16 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 8820 mask 16 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 8820 mask 16 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 8820 mask 16 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 8820 mask 16 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 8820 mask 16 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 8820 mask 16 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 8820 mask 16 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 8820 mask 16 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 8820 mask 16 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 8820 mask 16 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 8820 mask 16 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 8820 mask 16 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 8820 mask 16 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 8820 mask 16 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 8820 mask 16 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 8820 mask 16 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 8820 mask 16 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 8820 mask 16 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 8820 mask 16 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 8820 mask 16 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 8820 mask 16 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 8820 mask 16 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 8820 mask 16 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 8820 mask 16 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 8820 mask 16 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 8820 mask 16 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 8820 mask 16 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 8820 mask 17 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 8820 mask 17 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 8820 mask 17 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 8820 mask 17 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 8820 mask 17 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 8820 mask 17 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 8820 mask 17 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 8820 mask 17 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 8820 mask 17 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 8820 mask 17 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 8820 mask 17 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 8820 mask 17 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 8820 mask 17 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 8820 mask 17 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 8820 mask 17 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 8820 mask 17 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 8820 mask 17 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 8820 mask 17 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 8820 mask 17 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 8820 mask 17 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 8820 mask 17 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 8820 mask 17 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 8820 mask 17 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 8820 mask 17 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 8820 mask 17 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 8820 mask 17 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 8820 mask 17 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 8820 mask 17 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 8820 mask 17 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 8820 mask 17 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 8820 mask 17 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 8820 mask 17 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 8820 mask 17 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 8820 mask 17 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 8820 mask 17 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 8820 mask 17 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 8820 mask 17 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 8820 mask 17 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 8820 mask 17 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 8820 mask 17 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 8820 mask 17 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 8820 mask 17 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 8820 mask 17 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 8820 mask 17 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 8820 mask 17 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 8820 mask 17 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 8820 mask 17 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 8820 mask 17 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 8820 mask 17 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 8820 mask 17 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 8820 mask 17 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 8820 mask 17 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 8820 mask 17 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 8820 mask 17 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 8820 mask 17 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 8820 mask 17 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 8820 mask 17 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 8820 mask 17 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 8820 mask 18 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 8820 mask 18 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 8820 mask 18 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 8820 mask 18 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 8820 mask 18 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 8820 mask 18 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 8820 mask 18 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 8820 mask 18 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 8820 mask 18 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 8820 mask 18 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 8820 mask 18 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 8820 mask 18 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 8820 mask 18 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 8820 mask 18 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 8820 mask 18 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 8820 mask 18 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 8820 mask 18 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 8820 mask 18 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 8820 mask 18 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 8820 mask 18 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 8820 mask 18 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 8820 mask 18 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 8820 mask 18 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 8820 mask 18 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 8820 mask 18 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 8820 mask 18 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 8820 mask 18 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 8820 mask 18 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 8820 mask 18 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 8820 mask 18 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 8820 mask 18 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 8820 mask 18 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 8820 mask 18 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 8820 mask 18 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 8820 mask 18 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 8820 mask 18 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 8820 mask 18 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 8820 mask 18 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 8820 mask 18 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 8820 mask 18 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 8820 mask 18 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 8820 mask 18 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 8820 mask 18 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 8820 mask 18 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 8820 mask 18 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 8820 mask 18 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 8820 mask 18 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 8820 mask 18 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 8820 mask 19 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 8820 mask 19 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 8820 mask 19 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 8820 mask 19 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 8820 mask 19 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 8820 mask 19 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 8820 mask 19 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 8820 mask 19 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 8820 mask 19 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 8820 mask 19 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 8820 mask 19 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 8820 mask 19 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 8820 mask 19 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 8820 mask 19 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 8820 mask 19 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 8820 mask 19 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 8820 mask 19 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 8820 mask 19 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 8820 mask 19 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 8820 mask 19 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 8820 mask 19 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 8820 mask 19 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 8820 mask 19 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 8820 mask 19 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 8820 mask 19 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 8820 mask 19 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 8820 mask 19 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 8820 mask 19 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 8820 mask 19 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 8820 mask 19 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 8820 mask 19 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 8820 mask 19 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 8820 mask 19 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 8820 mask 19 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 8820 mask 19 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 8820 mask 19 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 8820 mask 19 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 8820 mask 19 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 8820 mask 19 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 8820 mask 19 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 8820 mask 19 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 8820 mask 19 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 8820 mask 20 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 8820 mask 20 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 8820 mask 20 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 8820 mask 20 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 8820 mask 20 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 8820 mask 20 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 8820 mask 20 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 8820 mask 20 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 8820 mask 20 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 8820 mask 20 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 8820 mask 20 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 8820 mask 20 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 8820 mask 20 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 8820 mask 20 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 8820 mask 20 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 8820 mask 20 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 8820 mask 20 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 8820 mask 20 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 8820 mask 20 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 8820 mask 20 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 8820 mask 20 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 8820 mask 20 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 8820 mask 20 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 8820 mask 20 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 8820 mask 20 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 8820 mask 20 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 8820 mask 20 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 8820 mask 20 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 8820 mask 20 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 8820 mask 20 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 8820 mask 20 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 8820 mask 20 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 8820 mask 20 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 8820 mask 20 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 8820 mask 20 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 8820 mask 20 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 8820 mask 21 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 8820 mask 21 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 8820 mask 21 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 8820 mask 21 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 8820 mask 21 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 8820 mask 21 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 8820 mask 21 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 8820 mask 21 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 8820 mask 21 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 8820 mask 21 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 8820 mask 21 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 8820 mask 21 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 8820 mask 21 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 8820 mask 21 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 8820 mask 21 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 8820 mask 21 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 8820 mask 21 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 8820 mask 21 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 8820 mask 21 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 8820 mask 21 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 8820 mask 21 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 8820 mask 21 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 8820 mask 21 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 8820 mask 21 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 8820 mask 21 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 8820 mask 21 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 8820 mask 21 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 8820 mask 21 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 8820 mask 21 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 8820 mask 21 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 8820 mask 22 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 8820 mask 22 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 8820 mask 22 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 8820 mask 22 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 8820 mask 22 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 8820 mask 22 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 8820 mask 22 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 8820 mask 22 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 8820 mask 22 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 8820 mask 22 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 8820 mask 22 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 8820 mask 22 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 8820 mask 22 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 8820 mask 22 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 8820 mask 22 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 8820 mask 22 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 8820 mask 22 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 8820 mask 22 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 8820 mask 22 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 8820 mask 22 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 8820 mask 22 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 8820 mask 22 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 8820 mask 22 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 8820 mask 22 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 8820 mask 22 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 8820 mask 22 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 8820 mask 22 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 8820 mask 22 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 8820 mask 23 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 8820 mask 23 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 8820 mask 23 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 8820 mask 23 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 8820 mask 23 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 8820 mask 23 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 8820 mask 23 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 8820 mask 23 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 8820 mask 23 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 8820 mask 23 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 8820 mask 23 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 8820 mask 23 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 8820 mask 23 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 8820 mask 23 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 8820 mask 23 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 8820 mask 23 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 8820 mask 23 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 8820 mask 23 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 8820 mask 23 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 8820 mask 23 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 8820 mask 23 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 8820 mask 23 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 8820 mask 23 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 8820 mask 23 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 8820 mask 24 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 8820 mask 24 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 8820 mask 24 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 8820 mask 24 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 8820 mask 24 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 8820 mask 24 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 8820 mask 24 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 8820 mask 24 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 8820 mask 24 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 8820 mask 24 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 8820 mask 24 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 8820 mask 24 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 8820 mask 24 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 8820 mask 24 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 8820 mask 24 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 8820 mask 24 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 8820 mask 24 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 8820 mask 24 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 8820 mask 24 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 8820 mask 24 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 8820 mask 25 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 8820 mask 25 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 8820 mask 25 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 8820 mask 25 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 8820 mask 25 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 8820 mask 25 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 8820 mask 25 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 8820 mask 25 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 8820 mask 25 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 8820 mask 25 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 8820 mask 25 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 8820 mask 25 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 8820 mask 25 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 8820 mask 25 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 8820 mask 25 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 8820 mask 25 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 8820 mask 25 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 8820 mask 25 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 8820 mask 26 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 8820 mask 26 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 8820 mask 26 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 8820 mask 26 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 8820 mask 26 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 8820 mask 26 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 8820 mask 26 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 8820 mask 26 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 8820 mask 26 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 8820 mask 26 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 8820 mask 26 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 8820 mask 26 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 8820 mask 26 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 8820 mask 26 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 8820 mask 26 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 8820 mask 26 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 8820 mask 27 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 8820 mask 27 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 8820 mask 27 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 8820 mask 27 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 8820 mask 27 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 8820 mask 27 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 8820 mask 27 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 8820 mask 27 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 8820 mask 27 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 8820 mask 27 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 8820 mask 27 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 8820 mask 27 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 8820 mask 27 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 8820 mask 27 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 8820 mask 27 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 8820 mask 27 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 8820 mask 28 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 8820 mask 28 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 8820 mask 28 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 8820 mask 28 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 8820 mask 28 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 8820 mask 28 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 8820 mask 28 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 8820 mask 28 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 8820 mask 28 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 8820 mask 28 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 8820 mask 28 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 8820 mask 28 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 8820 mask 29 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 8820 mask 29 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 8820 mask 29 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 8820 mask 29 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 8820 mask 29 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 8820 mask 29 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 8820 mask 29 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 8820 mask 29 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 8820 mask 29 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 8820 mask 29 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 8820 mask 29 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 8820 mask 29 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 8820 mask 30 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 8820 mask 30 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 8820 mask 30 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 8820 mask 30 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 8820 mask 30 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 8820 mask 30 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 8820 mask 30 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 8820 mask 30 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 8820 mask 30 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 8820 mask 30 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 8820 mask 30 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 8820 mask 30 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 8820 mask 31 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 8820 mask 31 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 8820 mask 31 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 8820 mask 31 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 8820 mask 31 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 8820 mask 31 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 8820 mask 31 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 8820 mask 31 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 8820 mask 31 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 8820 mask 31 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 8820 mask 32 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 8820 mask 32 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 8820 mask 32 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 8820 mask 32 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 8820 mask 32 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 8820 mask 32 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 8820 mask 32 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 8820 mask 32 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 8820 mask 33 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 8820 mask 33 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 8820 mask 33 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 8820 mask 33 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 8820 mask 33 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 8820 mask 33 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 8820 mask 33 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 8820 mask 33 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 8820 mask 34 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 8820 mask 34 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 8820 mask 34 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 8820 mask 34 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 8820 mask 34 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 8820 mask 34 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 8820 mask 34 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 8820 mask 34 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 8820 mask 35 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 8820 mask 35 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 8820 mask 35 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 8820 mask 35 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 8820 mask 35 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 8820 mask 35 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 8820 mask 36 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 8820 mask 36 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 8820 mask 36 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 8820 mask 36 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 8820 mask 36 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 8820 mask 36 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 8820 mask 37 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 8820 mask 37 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 8820 mask 37 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 8820 mask 37 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 8820 mask 37 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 8820 mask 37 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 8820 mask 38 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 8820 mask 38 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 8820 mask 38 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 8820 mask 38 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 8820 mask 38 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 8820 mask 38 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 8820 mask 39 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 8820 mask 39 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 8820 mask 39 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 8820 mask 39 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 8820 mask 40 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 8820 mask 40 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 8820 mask 40 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 8820 mask 40 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 8820 mask 40 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 8820 mask 40 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 8820 mask 41 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 8820 mask 41 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 8820 mask 41 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 8820 mask 41 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 8820 mask 42 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 8820 mask 42 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 8820 mask 42 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 8820 mask 42 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 8820 mask 43 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 8820 mask 43 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 8820 mask 43 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 8820 mask 43 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 8820 mask 44 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 8820 mask 44 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 8820 mask 45 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 8820 mask 45 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 8820 mask 45 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 8820 mask 45 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 8820 mask 46 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 8820 mask 46 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 8820 mask 46 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 8820 mask 46 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 8820 mask 47 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 8820 mask 47 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 8820 mask 48 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 8820 mask 48 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 8820 mask 49 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 8820 mask 49 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 8820 mask 49 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 8820 mask 49 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 8820 mask 50 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 8820 mask 50 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 8820 mask 51 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 8820 mask 51 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 8820 mask 52 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 8820 mask 52 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 8820 mask 53 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 8820 mask 53 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 8820 mask 54 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 8820 mask 54 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 8820 mask 55 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 8820 mask 55 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 8820 mask 56 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 8820 mask 56 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 8820 mask 57 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 8820 mask 57 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 8820 mask 59 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 8820 mask 59 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 8820 mask 60 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 8820 mask 60 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 8820 mask 62 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 8820 mask 62 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 8820 mask 63 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 8820 mask 63 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 8820 mask 65 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 8820 mask 65 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 8820 mask 67 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 8820 mask 67 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 8820 mask 69 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 8820 mask 69 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 8820 mask 71 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 8820 mask 71 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 8820 mask 74 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 8820 mask 74 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 8820 mask 77 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 8820 mask 77 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 8820 mask 80 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 8820 mask 80 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 8820 mask 84 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 8820 mask 84 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 8820 mask 88 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 8820 mask 88 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 8820 mask 93 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 8820 mask 93 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 8820 mask 98 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 8820 mask 98 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 8820 mask 105 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 8820 mask 105 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 8820 mask 114 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 8820 mask 114 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 8820 mask 124 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 8820 mask 124 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 8820 mask 139 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 8820 mask 139 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 8820 mask 160 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 8820 mask 160 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 8820 mask 192 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 8820 mask 192 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 8820 mask 256 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 8820 mask 256 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 8820 mask 328 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 8820 mask 328 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 8820 mask 1 z285 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 20 21 21 147 P 9113 ops=true :=
  PivotSteps.verify_of_pass 20 21 21 147 P 9113 ops (by decide) (by decide)
    (PivotSteps.append 8820 mask 16 9097 z0 z1 step0 (PivotSteps.append 8820 mask 16 9081 z1 z2 step1 (PivotSteps.append 8820 mask 16 9065 z2 z3 step2 (PivotSteps.append 8820 mask 16 9049 z3 z4 step3 (PivotSteps.append 8820 mask 16 9033 z4 z5 step4 (PivotSteps.append 8820 mask 16 9017 z5 z6 step5 (PivotSteps.append 8820 mask 16 9001 z6 z7 step6 (PivotSteps.append 8820 mask 16 8985 z7 z8 step7 (PivotSteps.append 8820 mask 16 8969 z8 z9 step8 (PivotSteps.append 8820 mask 16 8953 z9 z10 step9 (PivotSteps.append 8820 mask 16 8937 z10 z11 step10 (PivotSteps.append 8820 mask 16 8921 z11 z12 step11 (PivotSteps.append 8820 mask 16 8905 z12 z13 step12 (PivotSteps.append 8820 mask 16 8889 z13 z14 step13 (PivotSteps.append 8820 mask 16 8873 z14 z15 step14 (PivotSteps.append 8820 mask 16 8857 z15 z16 step15 (PivotSteps.append 8820 mask 16 8841 z16 z17 step16 (PivotSteps.append 8820 mask 16 8825 z17 z18 step17 (PivotSteps.append 8820 mask 16 8809 z18 z19 step18 (PivotSteps.append 8820 mask 17 8792 z19 z20 step19 (PivotSteps.append 8820 mask 17 8775 z20 z21 step20 (PivotSteps.append 8820 mask 17 8758 z21 z22 step21 (PivotSteps.append 8820 mask 17 8741 z22 z23 step22 (PivotSteps.append 8820 mask 17 8724 z23 z24 step23 (PivotSteps.append 8820 mask 17 8707 z24 z25 step24 (PivotSteps.append 8820 mask 17 8690 z25 z26 step25 (PivotSteps.append 8820 mask 17 8673 z26 z27 step26 (PivotSteps.append 8820 mask 17 8656 z27 z28 step27 (PivotSteps.append 8820 mask 17 8639 z28 z29 step28 (PivotSteps.append 8820 mask 17 8622 z29 z30 step29 (PivotSteps.append 8820 mask 17 8605 z30 z31 step30 (PivotSteps.append 8820 mask 17 8588 z31 z32 step31 (PivotSteps.append 8820 mask 17 8571 z32 z33 step32 (PivotSteps.append 8820 mask 17 8554 z33 z34 step33 (PivotSteps.append 8820 mask 17 8537 z34 z35 step34 (PivotSteps.append 8820 mask 17 8520 z35 z36 step35 (PivotSteps.append 8820 mask 17 8503 z36 z37 step36 (PivotSteps.append 8820 mask 17 8486 z37 z38 step37 (PivotSteps.append 8820 mask 17 8469 z38 z39 step38 (PivotSteps.append 8820 mask 17 8452 z39 z40 step39 (PivotSteps.append 8820 mask 17 8435 z40 z41 step40 (PivotSteps.append 8820 mask 17 8418 z41 z42 step41 (PivotSteps.append 8820 mask 17 8401 z42 z43 step42 (PivotSteps.append 8820 mask 17 8384 z43 z44 step43 (PivotSteps.append 8820 mask 17 8367 z44 z45 step44 (PivotSteps.append 8820 mask 17 8350 z45 z46 step45 (PivotSteps.append 8820 mask 17 8333 z46 z47 step46 (PivotSteps.append 8820 mask 17 8316 z47 z48 step47 (PivotSteps.append 8820 mask 18 8298 z48 z49 step48 (PivotSteps.append 8820 mask 18 8280 z49 z50 step49 (PivotSteps.append 8820 mask 18 8262 z50 z51 step50 (PivotSteps.append 8820 mask 18 8244 z51 z52 step51 (PivotSteps.append 8820 mask 18 8226 z52 z53 step52 (PivotSteps.append 8820 mask 18 8208 z53 z54 step53 (PivotSteps.append 8820 mask 18 8190 z54 z55 step54 (PivotSteps.append 8820 mask 18 8172 z55 z56 step55 (PivotSteps.append 8820 mask 18 8154 z56 z57 step56 (PivotSteps.append 8820 mask 18 8136 z57 z58 step57 (PivotSteps.append 8820 mask 18 8118 z58 z59 step58 (PivotSteps.append 8820 mask 18 8100 z59 z60 step59 (PivotSteps.append 8820 mask 18 8082 z60 z61 step60 (PivotSteps.append 8820 mask 18 8064 z61 z62 step61 (PivotSteps.append 8820 mask 18 8046 z62 z63 step62 (PivotSteps.append 8820 mask 18 8028 z63 z64 step63 (PivotSteps.append 8820 mask 18 8010 z64 z65 step64 (PivotSteps.append 8820 mask 18 7992 z65 z66 step65 (PivotSteps.append 8820 mask 18 7974 z66 z67 step66 (PivotSteps.append 8820 mask 18 7956 z67 z68 step67 (PivotSteps.append 8820 mask 18 7938 z68 z69 step68 (PivotSteps.append 8820 mask 18 7920 z69 z70 step69 (PivotSteps.append 8820 mask 18 7902 z70 z71 step70 (PivotSteps.append 8820 mask 18 7884 z71 z72 step71 (PivotSteps.append 8820 mask 19 7865 z72 z73 step72 (PivotSteps.append 8820 mask 19 7846 z73 z74 step73 (PivotSteps.append 8820 mask 19 7827 z74 z75 step74 (PivotSteps.append 8820 mask 19 7808 z75 z76 step75 (PivotSteps.append 8820 mask 19 7789 z76 z77 step76 (PivotSteps.append 8820 mask 19 7770 z77 z78 step77 (PivotSteps.append 8820 mask 19 7751 z78 z79 step78 (PivotSteps.append 8820 mask 19 7732 z79 z80 step79 (PivotSteps.append 8820 mask 19 7713 z80 z81 step80 (PivotSteps.append 8820 mask 19 7694 z81 z82 step81 (PivotSteps.append 8820 mask 19 7675 z82 z83 step82 (PivotSteps.append 8820 mask 19 7656 z83 z84 step83 (PivotSteps.append 8820 mask 19 7637 z84 z85 step84 (PivotSteps.append 8820 mask 19 7618 z85 z86 step85 (PivotSteps.append 8820 mask 19 7599 z86 z87 step86 (PivotSteps.append 8820 mask 19 7580 z87 z88 step87 (PivotSteps.append 8820 mask 19 7561 z88 z89 step88 (PivotSteps.append 8820 mask 19 7542 z89 z90 step89 (PivotSteps.append 8820 mask 19 7523 z90 z91 step90 (PivotSteps.append 8820 mask 19 7504 z91 z92 step91 (PivotSteps.append 8820 mask 19 7485 z92 z93 step92 (PivotSteps.append 8820 mask 20 7465 z93 z94 step93 (PivotSteps.append 8820 mask 20 7445 z94 z95 step94 (PivotSteps.append 8820 mask 20 7425 z95 z96 step95 (PivotSteps.append 8820 mask 20 7405 z96 z97 step96 (PivotSteps.append 8820 mask 20 7385 z97 z98 step97 (PivotSteps.append 8820 mask 20 7365 z98 z99 step98 (PivotSteps.append 8820 mask 20 7345 z99 z100 step99 (PivotSteps.append 8820 mask 20 7325 z100 z101 step100 (PivotSteps.append 8820 mask 20 7305 z101 z102 step101 (PivotSteps.append 8820 mask 20 7285 z102 z103 step102 (PivotSteps.append 8820 mask 20 7265 z103 z104 step103 (PivotSteps.append 8820 mask 20 7245 z104 z105 step104 (PivotSteps.append 8820 mask 20 7225 z105 z106 step105 (PivotSteps.append 8820 mask 20 7205 z106 z107 step106 (PivotSteps.append 8820 mask 20 7185 z107 z108 step107 (PivotSteps.append 8820 mask 20 7165 z108 z109 step108 (PivotSteps.append 8820 mask 20 7145 z109 z110 step109 (PivotSteps.append 8820 mask 20 7125 z110 z111 step110 (PivotSteps.append 8820 mask 21 7104 z111 z112 step111 (PivotSteps.append 8820 mask 21 7083 z112 z113 step112 (PivotSteps.append 8820 mask 21 7062 z113 z114 step113 (PivotSteps.append 8820 mask 21 7041 z114 z115 step114 (PivotSteps.append 8820 mask 21 7020 z115 z116 step115 (PivotSteps.append 8820 mask 21 6999 z116 z117 step116 (PivotSteps.append 8820 mask 21 6978 z117 z118 step117 (PivotSteps.append 8820 mask 21 6957 z118 z119 step118 (PivotSteps.append 8820 mask 21 6936 z119 z120 step119 (PivotSteps.append 8820 mask 21 6915 z120 z121 step120 (PivotSteps.append 8820 mask 21 6894 z121 z122 step121 (PivotSteps.append 8820 mask 21 6873 z122 z123 step122 (PivotSteps.append 8820 mask 21 6852 z123 z124 step123 (PivotSteps.append 8820 mask 21 6831 z124 z125 step124 (PivotSteps.append 8820 mask 21 6810 z125 z126 step125 (PivotSteps.append 8820 mask 22 6788 z126 z127 step126 (PivotSteps.append 8820 mask 22 6766 z127 z128 step127 (PivotSteps.append 8820 mask 22 6744 z128 z129 step128 (PivotSteps.append 8820 mask 22 6722 z129 z130 step129 (PivotSteps.append 8820 mask 22 6700 z130 z131 step130 (PivotSteps.append 8820 mask 22 6678 z131 z132 step131 (PivotSteps.append 8820 mask 22 6656 z132 z133 step132 (PivotSteps.append 8820 mask 22 6634 z133 z134 step133 (PivotSteps.append 8820 mask 22 6612 z134 z135 step134 (PivotSteps.append 8820 mask 22 6590 z135 z136 step135 (PivotSteps.append 8820 mask 22 6568 z136 z137 step136 (PivotSteps.append 8820 mask 22 6546 z137 z138 step137 (PivotSteps.append 8820 mask 22 6524 z138 z139 step138 (PivotSteps.append 8820 mask 22 6502 z139 z140 step139 (PivotSteps.append 8820 mask 23 6479 z140 z141 step140 (PivotSteps.append 8820 mask 23 6456 z141 z142 step141 (PivotSteps.append 8820 mask 23 6433 z142 z143 step142 (PivotSteps.append 8820 mask 23 6410 z143 z144 step143 (PivotSteps.append 8820 mask 23 6387 z144 z145 step144 (PivotSteps.append 8820 mask 23 6364 z145 z146 step145 (PivotSteps.append 8820 mask 23 6341 z146 z147 step146 (PivotSteps.append 8820 mask 23 6318 z147 z148 step147 (PivotSteps.append 8820 mask 23 6295 z148 z149 step148 (PivotSteps.append 8820 mask 23 6272 z149 z150 step149 (PivotSteps.append 8820 mask 23 6249 z150 z151 step150 (PivotSteps.append 8820 mask 23 6226 z151 z152 step151 (PivotSteps.append 8820 mask 24 6202 z152 z153 step152 (PivotSteps.append 8820 mask 24 6178 z153 z154 step153 (PivotSteps.append 8820 mask 24 6154 z154 z155 step154 (PivotSteps.append 8820 mask 24 6130 z155 z156 step155 (PivotSteps.append 8820 mask 24 6106 z156 z157 step156 (PivotSteps.append 8820 mask 24 6082 z157 z158 step157 (PivotSteps.append 8820 mask 24 6058 z158 z159 step158 (PivotSteps.append 8820 mask 24 6034 z159 z160 step159 (PivotSteps.append 8820 mask 24 6010 z160 z161 step160 (PivotSteps.append 8820 mask 24 5986 z161 z162 step161 (PivotSteps.append 8820 mask 25 5961 z162 z163 step162 (PivotSteps.append 8820 mask 25 5936 z163 z164 step163 (PivotSteps.append 8820 mask 25 5911 z164 z165 step164 (PivotSteps.append 8820 mask 25 5886 z165 z166 step165 (PivotSteps.append 8820 mask 25 5861 z166 z167 step166 (PivotSteps.append 8820 mask 25 5836 z167 z168 step167 (PivotSteps.append 8820 mask 25 5811 z168 z169 step168 (PivotSteps.append 8820 mask 25 5786 z169 z170 step169 (PivotSteps.append 8820 mask 25 5761 z170 z171 step170 (PivotSteps.append 8820 mask 26 5735 z171 z172 step171 (PivotSteps.append 8820 mask 26 5709 z172 z173 step172 (PivotSteps.append 8820 mask 26 5683 z173 z174 step173 (PivotSteps.append 8820 mask 26 5657 z174 z175 step174 (PivotSteps.append 8820 mask 26 5631 z175 z176 step175 (PivotSteps.append 8820 mask 26 5605 z176 z177 step176 (PivotSteps.append 8820 mask 26 5579 z177 z178 step177 (PivotSteps.append 8820 mask 26 5553 z178 z179 step178 (PivotSteps.append 8820 mask 27 5526 z179 z180 step179 (PivotSteps.append 8820 mask 27 5499 z180 z181 step180 (PivotSteps.append 8820 mask 27 5472 z181 z182 step181 (PivotSteps.append 8820 mask 27 5445 z182 z183 step182 (PivotSteps.append 8820 mask 27 5418 z183 z184 step183 (PivotSteps.append 8820 mask 27 5391 z184 z185 step184 (PivotSteps.append 8820 mask 27 5364 z185 z186 step185 (PivotSteps.append 8820 mask 27 5337 z186 z187 step186 (PivotSteps.append 8820 mask 28 5309 z187 z188 step187 (PivotSteps.append 8820 mask 28 5281 z188 z189 step188 (PivotSteps.append 8820 mask 28 5253 z189 z190 step189 (PivotSteps.append 8820 mask 28 5225 z190 z191 step190 (PivotSteps.append 8820 mask 28 5197 z191 z192 step191 (PivotSteps.append 8820 mask 28 5169 z192 z193 step192 (PivotSteps.append 8820 mask 29 5140 z193 z194 step193 (PivotSteps.append 8820 mask 29 5111 z194 z195 step194 (PivotSteps.append 8820 mask 29 5082 z195 z196 step195 (PivotSteps.append 8820 mask 29 5053 z196 z197 step196 (PivotSteps.append 8820 mask 29 5024 z197 z198 step197 (PivotSteps.append 8820 mask 29 4995 z198 z199 step198 (PivotSteps.append 8820 mask 30 4965 z199 z200 step199 (PivotSteps.append 8820 mask 30 4935 z200 z201 step200 (PivotSteps.append 8820 mask 30 4905 z201 z202 step201 (PivotSteps.append 8820 mask 30 4875 z202 z203 step202 (PivotSteps.append 8820 mask 30 4845 z203 z204 step203 (PivotSteps.append 8820 mask 30 4815 z204 z205 step204 (PivotSteps.append 8820 mask 31 4784 z205 z206 step205 (PivotSteps.append 8820 mask 31 4753 z206 z207 step206 (PivotSteps.append 8820 mask 31 4722 z207 z208 step207 (PivotSteps.append 8820 mask 31 4691 z208 z209 step208 (PivotSteps.append 8820 mask 31 4660 z209 z210 step209 (PivotSteps.append 8820 mask 32 4628 z210 z211 step210 (PivotSteps.append 8820 mask 32 4596 z211 z212 step211 (PivotSteps.append 8820 mask 32 4564 z212 z213 step212 (PivotSteps.append 8820 mask 32 4532 z213 z214 step213 (PivotSteps.append 8820 mask 33 4499 z214 z215 step214 (PivotSteps.append 8820 mask 33 4466 z215 z216 step215 (PivotSteps.append 8820 mask 33 4433 z216 z217 step216 (PivotSteps.append 8820 mask 33 4400 z217 z218 step217 (PivotSteps.append 8820 mask 34 4366 z218 z219 step218 (PivotSteps.append 8820 mask 34 4332 z219 z220 step219 (PivotSteps.append 8820 mask 34 4298 z220 z221 step220 (PivotSteps.append 8820 mask 34 4264 z221 z222 step221 (PivotSteps.append 8820 mask 35 4229 z222 z223 step222 (PivotSteps.append 8820 mask 35 4194 z223 z224 step223 (PivotSteps.append 8820 mask 35 4159 z224 z225 step224 (PivotSteps.append 8820 mask 36 4123 z225 z226 step225 (PivotSteps.append 8820 mask 36 4087 z226 z227 step226 (PivotSteps.append 8820 mask 36 4051 z227 z228 step227 (PivotSteps.append 8820 mask 37 4014 z228 z229 step228 (PivotSteps.append 8820 mask 37 3977 z229 z230 step229 (PivotSteps.append 8820 mask 37 3940 z230 z231 step230 (PivotSteps.append 8820 mask 38 3902 z231 z232 step231 (PivotSteps.append 8820 mask 38 3864 z232 z233 step232 (PivotSteps.append 8820 mask 38 3826 z233 z234 step233 (PivotSteps.append 8820 mask 39 3787 z234 z235 step234 (PivotSteps.append 8820 mask 39 3748 z235 z236 step235 (PivotSteps.append 8820 mask 40 3708 z236 z237 step236 (PivotSteps.append 8820 mask 40 3668 z237 z238 step237 (PivotSteps.append 8820 mask 40 3628 z238 z239 step238 (PivotSteps.append 8820 mask 41 3587 z239 z240 step239 (PivotSteps.append 8820 mask 41 3546 z240 z241 step240 (PivotSteps.append 8820 mask 42 3504 z241 z242 step241 (PivotSteps.append 8820 mask 42 3462 z242 z243 step242 (PivotSteps.append 8820 mask 43 3419 z243 z244 step243 (PivotSteps.append 8820 mask 43 3376 z244 z245 step244 (PivotSteps.append 8820 mask 44 3332 z245 z246 step245 (PivotSteps.append 8820 mask 45 3287 z246 z247 step246 (PivotSteps.append 8820 mask 45 3242 z247 z248 step247 (PivotSteps.append 8820 mask 46 3196 z248 z249 step248 (PivotSteps.append 8820 mask 46 3150 z249 z250 step249 (PivotSteps.append 8820 mask 47 3103 z250 z251 step250 (PivotSteps.append 8820 mask 48 3055 z251 z252 step251 (PivotSteps.append 8820 mask 49 3006 z252 z253 step252 (PivotSteps.append 8820 mask 49 2957 z253 z254 step253 (PivotSteps.append 8820 mask 50 2907 z254 z255 step254 (PivotSteps.append 8820 mask 51 2856 z255 z256 step255 (PivotSteps.append 8820 mask 52 2804 z256 z257 step256 (PivotSteps.append 8820 mask 53 2751 z257 z258 step257 (PivotSteps.append 8820 mask 54 2697 z258 z259 step258 (PivotSteps.append 8820 mask 55 2642 z259 z260 step259 (PivotSteps.append 8820 mask 56 2586 z260 z261 step260 (PivotSteps.append 8820 mask 57 2529 z261 z262 step261 (PivotSteps.append 8820 mask 59 2470 z262 z263 step262 (PivotSteps.append 8820 mask 60 2410 z263 z264 step263 (PivotSteps.append 8820 mask 62 2348 z264 z265 step264 (PivotSteps.append 8820 mask 63 2285 z265 z266 step265 (PivotSteps.append 8820 mask 65 2220 z266 z267 step266 (PivotSteps.append 8820 mask 67 2153 z267 z268 step267 (PivotSteps.append 8820 mask 69 2084 z268 z269 step268 (PivotSteps.append 8820 mask 71 2013 z269 z270 step269 (PivotSteps.append 8820 mask 74 1939 z270 z271 step270 (PivotSteps.append 8820 mask 77 1862 z271 z272 step271 (PivotSteps.append 8820 mask 80 1782 z272 z273 step272 (PivotSteps.append 8820 mask 84 1698 z273 z274 step273 (PivotSteps.append 8820 mask 88 1610 z274 z275 step274 (PivotSteps.append 8820 mask 93 1517 z275 z276 step275 (PivotSteps.append 8820 mask 98 1419 z276 z277 step276 (PivotSteps.append 8820 mask 105 1314 z277 z278 step277 (PivotSteps.append 8820 mask 114 1200 z278 z279 step278 (PivotSteps.append 8820 mask 124 1076 z279 z280 step279 (PivotSteps.append 8820 mask 139 937 z280 z281 step280 (PivotSteps.append 8820 mask 160 777 z281 z282 step281 (PivotSteps.append 8820 mask 192 585 z282 z283 step282 (PivotSteps.append 8820 mask 256 329 z283 z284 step283 (PivotSteps.append 8820 mask 328 1 z284 z285 step284 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex8820

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness8820 : BoundedSquare 20 21 :=
  LiftTwo.bounded 20 21 Ex8820.P 9113 Ex8820.ops (by decide) (by decide) Ex8820.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness8820
