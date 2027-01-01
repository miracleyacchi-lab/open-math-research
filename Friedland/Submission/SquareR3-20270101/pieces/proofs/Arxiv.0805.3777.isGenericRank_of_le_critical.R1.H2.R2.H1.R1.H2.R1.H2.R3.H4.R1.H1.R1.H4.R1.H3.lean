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
  unfold short
  rw [grouped,he]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex10140
def P : Array Point := #[(31328,34352468,34108697),(28283,24601992,61498427),(31059,62690038,65999293),(27822,45918021,47519351),(1854,41826612,62688425),(3002,59194686,2107308),(2782,5058356,66741459),(11832,52632130,16559821),(27378,55056112,15601056),(5541,22914921,47906836),(24117,48717633,29843142),(26509,565179,4935701),(21946,60911604,16829613),(27979,54697717,5397514),(10098,12844820,39677267),(8244,66912141,15314459),(19856,49981523,41886941),(6954,7124071,53122275),(19884,3943243,53701014),(1171,38548336,41869857),(19045,43816044,47613626),(22324,3282304,24147717),(5190,18327413,17220758),(32759,39708337,45940086),(14113,15207978,28388186),(20922,45800301,18705733),(12896,58753218,35312010),(26335,61461047,50377135),(23692,7131390,323786),(28189,50624900,10141187),(32599,35055166,2382326),(16682,9160353,25820322),(31110,57307146,27429166),(12192,17840302,10753240),(17832,16430396,7460826),(30662,55347869,34365231),(14577,14125003,48571361),(16452,63322647,5893592),(8790,59094842,16164212),(29531,4052357,6839148),(1178,28381523,6695659),(28543,60261604,1328876),(900,48114445,12197713),(11929,50963081,50370920),(15234,2138966,15537409),(30535,3811543,7061484),(10436,24317361,14586356),(29746,24173854,1640148),(12453,11534739,34946026),(13881,16743776,44928693),(29223,45148525,31165566),(28970,1573213,30457877),(17228,5563539,20785365),(5390,7732490,35939035),(18367,64059583,43067702),(5815,4527607,25501551),(7738,1700856,14257261),(7557,2743047,45948541),(782,48950783,60838392),(5791,61648219,51037962),(10655,1419009,64633665),(5689,25038135,14102292),(4480,17159070,48917735),(16718,8575650,54095098),(16720,54583289,29107388),(11787,62811568,28561463),(32725,10544030,34326275),(16835,49310724,1430938),(22102,12330503,38995371),(18347,35104071,39684350),(5959,46405473,3438306),(32610,129940,59152239),(29281,25874889,28052605),(14603,39557874,62336127),(26109,2896486,35236485),(13588,53295036,39013135),(24065,66437880,12161808),(17216,16631389,61781517),(29708,10161632,6293925),(29770,65150444,44512781),(24999,2433972,53865280),(11936,281597,32199018),(25879,23098939,24574191),(19448,62979254,1307475),(11593,41288023,34843573),(11859,42128011,64469469),(32145,49825622,61837487),(28147,50175849,7958506),(31520,7591013,40970656),(14607,19194923,24594247),(5282,22630034,19433437),(31292,32800198,46331604),(24708,2067682,66002982),(13103,20695409,62575482),(23435,30108611,24979712),(24203,37010762,20687953),(15120,51403373,1278767),(21461,40611327,58676435),(17379,49656981,45990421),(8189,3071738,27665918),(16057,60533549,6788859),(9146,17712860,7047540),(30305,50711629,20530103),(16321,26967965,13313819),(16412,57877757,56412496),(16889,41714543,52032032),(27248,47334912,45135527),(26091,10298229,55391251),(11598,31727696,1055091),(21683,64342909,54496452),(28930,15134900,30294516),(14900,6271569,4025913),(29482,44347450,27559891),(29596,46130329,42768131),(15107,21226932,32605711),(11495,56264168,31094210),(18603,6848400,13975213),(23786,1624292,59696147),(30158,30052817,39510013),(18271,52909255,41175089),(23717,58704354,4951918),(14961,63625528,357573),(15946,8558828,19083034),(21591,34781592,1620141),(7269,39255713,25025037),(30822,52416025,20523326),(10639,26370600,62764937),(26696,32676765,48557626),(22924,34547825,5137065),(27363,22009078,14707933),(5442,9652232,50666127),(28728,58682895,32913234),(29752,64406470,12909003),(20197,22887548,7769084),(8787,17387667,38356256),(25330,17571611,25058081),(29865,40673202,26291976),(15721,65141475,48044892),(10144,28169318,31086463),(9939,43843203,9372781),(31371,1210189,50571932),(26191,46940893,23148471),(23141,37443399,26510858),(27233,64357398,59571981),(16524,9433452,8169128),(18422,45000607,17056542),(16966,3810509,8171854),(16626,16976323,8251608),(21346,2251922,5402983),(20179,8838367,41375398),(19266,10815602,57047291),(13326,11456206,22446787),(10219,6433858,43016218),(23952,30426483,26246571),(6810,42619209,64402268),(16021,15546109,14227743)]
def ops : ℕ := 0x2fffc00300100010020006001c005002400b002800d003000e003c0110050010004c01700580150060012006801bfffc019007c022008c020008401c0090025007802600a402a00b001d009c02800ac02d00bc02e00c003100c803300d003600dc03500e003a00f403900ec03e00f003f0103fff01040490108045010c044011c0480128053011804e012c04d013004f014805001440540154056016005d0173fff015c05a016c05e0164063018005f018406201900680198067019406d01a406e01a806c01ac06f01c007201cc07401dc07101d807501e007901e807b01f007d020007e01fc081020bfff021408302200840224086021c08a023008d022c08e023c090024409202500930254097026009b026409c025bfff027809a02740a1028c0a402880a0027c0a6029c0a502ac0aa02b40a902a00ae02bc0b002b00b102c80b402dc0b302e80b602e00b502e40bb02f00bd03000c102f80c3030bfff03100bf03180c703140c903200cd03280cc03380cf034c0cb03500d203440d703600d603400d903680db037c0d503780dcfffc0dd03800e203900e303840e603940ef03b00e703a40e803ac0ed03a80ee03c00f103d00f303c80f503dc0f603ec0fc03f80ff03e010103e410803e810503f41030403fff04101070428102041810c042410d0438110042c111043c11204501130458117046011c045411b046411a047411efffc11f0484122048c1280480124049412604a412a04b012704bc13304b412b04b813004c413404c813704e413604e813804ec13504fc13d050014104f013e050c147050bfff05101450518148052814b052414d0538150053c14c05441530548155055c15605501590568158057815b057015f0577fff0584162058c160059416605a016905a8167059016b05b017005b416f05b817205cc17405c417505d817705e017a05f017b05fc17d05f8179060018106101820614183fffc1870618188062418a062c18d063818c063c19106401920650193065819d0654198065c19a066c19906781a1068819cfffc19f06941a0068c1a4069c1a806a41a606a81ab06b01ad06b81af06c01b106cc1b506d01b206dc1b606e01ba06ec1bd06f01be06fc1c107001c207141c3071c1c407201c907281ccfffc1cb07181d207341ce07401cf07501d307601d107541d907581d7076c1da07701e007741de077c1e107881e30797fff07901f107981e707a01ed07a41eb07a81ee07c01ef07c81f307d01f507f01f707e01f607e41fa07f41fe08081ff08041fb0814200081c203081820c082820d082020e083ffff082c2100a94211084c2090a982a80a902a90aa82a70aac2ae0abc2ac0ac02ad0ac82b10acc2b60ad3fff0adc2b90ad42bc0ae02ba0aec2bd0afc2be0b042c30b082c40b142c00b182c90b1c2c80b282cb0b382cc0b342d10b402d20b3c2d50b4c2d60b502d70b602d90b682dd08542dc0b6c2defffc2df0b842e00b9c2e30b902e20b982e50bb42e90bc02e80ba82ef0bb02f10bd42ee0bac2f20bcc2f60bdc2fa0bd3fff0be42f80bf02fe0bec2fd0bfc3000c043040c083080c283030c1c3060c303090c3830b0c143100c3430f0c443120c4c3140c543170c643160c6831c0c602170c6ffff0c7831d0c7c3200c843230c903220c943260c9c3290ca032b0cb032a0cc032d0cc432f0cb83320ccc334fffc3350cd83370ce03390ce833e0cec33d0cfc3400d0433c0d083440d0c3480d183450d3434b0d303490d283470d3834f0d443500d483550d503530d583580d5c3590d7835d084835c0d6835ffffc3620d803650d6c3610d8c3660d9c3640dac3690db036d0db836f0da83710da03720dd03700dd43760de3fff0dcc3770de437b0df037a0df837d0e0437f0e003820e0c3840e243850e2038a0e183870e3438c0e3c38e0e403920e4438b0e4c3950e5c3960e603940e6439a0e6c21bfffc39d0e7039e0e7c3a20e843a40e803a30e943a60ea03a70ea43ac0ea83ad0eb83b00eac3af0ec43b20ed03b8fffc3b70ecc3b50ed83bb0ee83b90ef03bd0ef83bf0f043c40f083c50f183c30f003c80f1c3ca0f243cf0f303cb0f443ce0f343d00f483d40f4c3d60f543d80f5c3d90f683db08603ddfffc3dc0f783df0f803e20f8c3e10f903e80f943ec0f983e70fa43ed0fa83ee0fac3f10fcc3f00fc83f60fdffff0fe83f40fe03f50fbc3fc0ff43f90ff83ff10004010fec402100c407102440410184051028408103440b103840c103c413104441210404141064415105841a105c4181070216107ffff106c41d1078421108842310804241094427109842c10a042910a842b10b842d10bc43110cc43610c0432fffc43510d043d10e443710e043b10e843c10f844110fc4401108448110c4441114446111c44a1134449112c44c1138451114844f114c4501158454115c45e1154458116845b0867fff116445f117046111804641194462119c468118c46611a446c11a846b11b447211c446e11bc47711d447011cc47611e447a11d0478fffc47c11f447b11fc47e1200484120848a120c4861204485122448b122048c123448f12384871248491125849312504951264497126049b126849d127c214127049efffc4a212844a0128c4a412944a612b04aa12a44ab12b44b5129c4b212b84b112c04af12cc4b612d04b8fffc4b912dc4bb12e84bd12fc4bc152054a152c54c152454d153854f1544550154c5551548554155c5561568558156455c156c55d157c5601578562158c561159c56415944c00870566fffc56d15a456815ac56c15a856e15c457015bc57215d457315dc57415d857815e457b15e857c15f857d1604580fffc583163457f1614584160858b161c586162058a163c58e16445931640594162458c1648596165c5991668598165459b167059f16745a0168c59e16845a516885a4131c223fffc5a716a45a816a85a616c05ac16ac5af16b85b116b45b316d05b216e05b516e45b716d85ba16f45be16ec5c0fffc5bc17085bf17105c317045c717185c517245cc17285c817345cb17445cf17385d2174c5d717605d017505d617545db17685d917745df17785e017945e1179c5e217704c608885e3fffc5e617905e917a05ea17b45eb17bc5f017b05f117c85ee17d85f517dc5f317d05f817e45fa17f060117effff17f860017fc5fd180c602181c60a1820604182c6051818609183460e184060c183c6121844613185c61518506161864618187c61a186c61c187461e1884623189062012f821a1897fff18a8622189c62618a062918ac62f18b462e18c063118cc62c18c863418d863b18dc63518e863918e063c1903fff18fc63d18f864119106431908645191c646192c648192864c192464d194864e194c64f19446501958654195c659195465b196065a197865d1970661197c66819804c80893fff1988666198c664199c66919a866b199466d19b066f19d467019b867119dc67219cc67819d067919f067619e867bfffc67d19f867f1a146801a0c6871a186821a206891a2c68a1a0468d1a306901a3c6931a386841a486941a5c6911a586981a6469b1a6869c1a746951a8069f1a786a4132c2271a986a11a8bfff1a8c6a51aa06a91aa86a71aac6ae1ab46b11ab06af1ac06b51ad86b31adc6b81ae86b21ae46bc1aeffff1af86c21af46c31ad06bf1b006c41b1c6c11b206c61b286c51b386cc1b2c6c91b346cf1b446d21b506d01b586d31b546d81b686d91b706d71b746de1b6c6e11b804c908946e31b7ffff1b986e21b946e91ba06eb1b906e71ba86ec1bb46ee1bc46f41bbc6f01bec6f31bdc6f21bd46f81bebfff1bd86fc1be46fe1bf47041c086ff1c0070b1c0c7051c1870a1c1c70f1c307101c207091c3870d1c487161c4c7151c507111c607171c687191c6c71c1c7471e1c8071f13282261c87fff1c907251c887231c987271ca472a1ca072d1cac72e1cb07311ccc72f1cc07321cd47361cdc73a1ce073dfffc73b1ce473f1d007421cf87431d1473c1d107411d187481d1c74a1d2474b1d3c7511d3474e1d487501d4c7541d547561d647571d707581d7475f1d6c75a1d8076b1d8c4d208bbfff1d7876a1d8876f1d847ed1fb07641fc47ee1fc07f21fbc7f31fd87f51fdc7f91fd07fa1fe07ff1ff47fc20047fb2003fff1ff880220108032024805201c806202080b202880d203080f204081120488132038814205c8152058818206481a206c81e207c81c20808252074821209c76d133c22b2090822fffc823209882820a882920ac82c20b882d20c882f20d083120c083520cc83820d883720e483f20e883b20fbfff20f0842211083d21008432104846211484c2120847212c84d2138849213c85121408542128852214c855215885a2160857216c85c217c85d217885921808611db04d008b08662190863fffc8622194869219c86821b086a21b886f21c086b21b487221c487621cc87421e087721e487a21effff21d487c21fc87d220088121f8882220c8852218884222088a221c88c222c895222488f22388912234892224c894225c8962268890226c898226489f227889c227476e1330228fffc8a122808a322888a422a08a522988ae229c8ab22a88a922b08b022c88af22c48ad22d08b522cc8b822d88b722f3fff22e48bb22e88c022f48bf22f88c223048c7230c8c423188c923148cd23208cb23288cc233c8ce23448d2235c8d323408d423548d623648da23608db23788dd1dc04cd08a7fff23708df23808e423848e2238c8e5239c8eb23988ea23a08e923b48ee23b08f023cc8ef23d88f123c88f423ec8f5fffc8f723e08fa23e48fd23f890223fc900241c8fc240c90124109052420909241890a242c90d243090e243c910244c91624449182454914244891a245c919246c77113542312477fff247c91e24709202484923248892724a092424a492524ac92a249892d24b092f24b893024c893324d0938fffc93a24c493524dc93624f093924f894024f493f24ec94125189422514947250c949251094a252c94c252094d253c94e2540951254895925509532558957255495b1dd04d308bc958fffc95a257095e257c961257496525889642580963259896725a496825a896f25ac96d25b097025b897225cffff25e497125d497425d897725e097a260097b25f897f25f498625f0984262098126089832628985261c989263098d262c98e264098f2644993265899526509922668772133822a265c998267899b2667fff267c99d26709a026889a426849a326989a726a09a926a89ac26b49ab26b89b126c09affffc9b426cc9b526c89b726d89b826e89b926f89bc26ec9bd27009bf27109c1270c9c227209ca27249c627149cb27309c727389cd273c9d027589d127489d327509d51dcc4d408c09d9fffc9d727689de27709e3276c9dd277c9e027849e427949e2279c9e827ac9e627a49ea27bc9ee27c89ec27cc9ed27c7fff27d09f627d49f727e09fa27f09f927ec9fd27fca0127f8a002810a052808a06280ca072820a0f2838a152868a122840a162844a142a40a1b284ca912870777138023c2a4ca922a58a942a64a952a5ffff2a60a9e2a68a9f2a6ca9c2a74aa32a80aa12a88aa42a98aa52a9caa82aa8aadfffcaaf2aa4aab2ab0ab02ab8ab12ac8ab32ad4ab42ae8abb2ae4ab72ad8abc2af8ab82af4ac22b10abf2b04ac02b18ac32b14ac72b20ac92b28acb2b30acd2b3ca181dd44d108b4ace2b48ad0fffcad12b50ad32b54ad72b60ad62b68adb2b7cadd2b64ae22b78ae12b70ae02b8cae62b94ae72ba7fff2b90ae82bacaec2ba8aee2bbcaf12bb4af02bc8af32bd0af82be8af52becaf62c00af92c14af72bf0afd2bf8b012bfcb032c10b022c24b082c18b0b2c30b07285c7791390240fffcb0a2c38b0d2c44b0f2c40b122c4cb142c58b152c5cb192c60b1a2c6cb1f2c70b1d2c88b212c80b232c78b27fffcb242c98b2b2c94b282ca4b2d2cb0b2a2cb8b302cd4b2f2cc8b332cc4b342cd8b372cf4b3a2ce4b3b2cfcb412d18b442ce0b3e2cf0b402d14b482d08b472d0ca1d1dd84d608cbfff2d24b4b2d34b4a2d38b502d44b542d30b532d3cb552d48b562d60b572d64b5c2d6cb5a2d78b602d84b5d2d88b63fffcb5f2d90b662d94b682d9cb692dacb6c2db8b6a2db4b702dc4b6f2dd0b722dccb752dd8b772de4b7a2de0b7c2df4b7e2decb842e0cb7f2e04b802e14b8228a8784138823efffcb882e18b872e30b8e2e24b8b2e3cb8a2e44b922e34b952e4cb902e50b982e5cb962e70b992e68b9d2e6cba12e78b9f2e80ba22e8ffff2e98ba52e90ba82e9cba92ea8bab2eb0bad2ebcbb32eb8bb02ec4bb62ec8bb52ee8bb42eecbbf2ee0bbc2edcbbe2ee4bbd2f04bc22f14a0a1d984c20878bc02f0ffff2f10bc62f20bcb2f28bc72f24bce2f40bcf2f44bd52f48bcd2f58bcc2f5cbd32f50bd82f64bdc2f78bda2f6cbddfffcbe02f7cbe12f88be32f98be42f94be72fa0bed2fa4beb2fa8bf02fb8bef2fd0bec2fccbf22fc4bf52fe0bf62fe8bfb2ff4bff2fe4c052ff0c08286477a138c23f2fdffff3000bfe3028c013008c03301cc043024c0b3034c0e3018c0c3040c113048c0f3050c133054c173058c18fffcc1d3064c1c3068c1b3084c1e308cc1f3080c223094c243098c2c309cc2a30b4c2930a0c2b30bcc3430c0c3630b8c3130ccc3230dcc3530e0c3a30e4c3d30eca1e1de04e108f4c3cfffcc3f30f8c403104c433108c443114c473118c483128c4b3134c4e313cc4c3148c503150c51314cc563168c58fffcc55315cc593170c5b3180c6a3174c5f3184c5e3188c643194c633198c6931b0c6731b4c6831ccc7031acc6f31c8c7431b8c7131dcc7531d8c7831e4c7a28a47851394241fffcc7b31f8c7d3200c8531fcc813208c873218c833210c893220c8a322cc903230c8e323cc8d3254c923244c93fffcc96325cc983268c9b3280c993274c9c3278c9f3284ca33298ca93294ca4329ccab3288caa32b8cb232cccac32a0cb432d4cb732e0cbb32e4cbd32d8cba32f8a281e184eb091ccbcfffccbf3304cc23338cd034d4d3634d0d3834e4d3734f8d3c34e8d4034fcd3d3504d4334ecd443518d42351ffff3538d453520d49352cd4c3534d4a3540d4f3544d52354cd55355cd543560d563574d5a3564d5b3570d5f3584d5e3580d623590d6335a0d6535a4d66359cccc28bc78b139c24335a8d6b35b4d6cfffcd6f35b8d7035c4d7235d4d7735d8d7335e0d7435e4d7c35e8d7b3600d8335f4d7e3604d8435fcd85361ffff3620d823618d893628d8b3638d8c3634d90363cd933644d95365cd923664d983650d963670d9b3668d9d367cda03678da1368cda23698da43344a2b1e1c4e60908da5fffcda736a4dab36b4daa36a0dac36c0dae36d0daf36d4db136c8db636e0dbb36ccdba36e4dbd36dcdc036f8dbf3707fff3710dc33714dbc3718dc9371cdc23728dc83734dcb373cdd03748dcc3750dce3754dd1375cdd33758dd83764ddb3778dda3770ddd377cde03788cd428b078913a0244fffcde4378cde13794de637a4dea37a0deb37c4ded37b8de737c8df037bcdec37ccdf737d4df637d0df837ecdf9fffcdfa37f4dfc37fcdfe3800e01380ce063820e023814e073810e093830e0b3828e0d3840e0e383ce123844e133850e153864e16385ce183868e1b3874e1c3354a2d1e284e909147883878e21388ce26fffce1f3888e253880e2438a0e2738b0e2938a8e2b38bce2e38c0e3238b4e3138cce3438e078cfffce3538dce3638e4e3b38f0e3a3908e3d3900e3e3910e433914e4138fce46391ce49392ce4a3920e4c3934e4e3944e50393ce523958e54394ce553960ccd28c078e13a8246fffcccf395ce593968e5f3988e5b3970e5d3980e633984e5e3990e68399ce653998e6a39a4e6b39b4e6f39b8e7139d4e6cfffce703300e7339d8e7439e0e7939dce7a39fce7b39c8e7d39f0e7e3a00e823a0ce813a10e853a18e883a1ce8a3a2ce8c3a24e8d3a3ce903a48e8e3348a2e1e3c4ed0927fff3a44e933a54e963a74e973a64e983a70e9a3a6ce943a7cea03a78ea13a88ea53a8cea73a98eaa3aa0ea43aa7fff3aaceae3ab0eb13ab4eaf3ac0eb23acceb43ad8eb83adceb53ae8eb93af8ec03af0ec13af4ebf3aecec23b0cec43b20ec53b1cec63b34eca3b30ec93b3ccd628cc79013b0248fffcece3b44ecb3b60ed03b48ed33b70ed63b5ced93b68ed43b80ed53b8cedb3b84ede3b74ee23b90edf3b94ee6fffcee73baceea3ba0eec3bcceef3bb8ef43bc4ef93bc8ef03bd4ef63be0ef73becefa3bf0efd3bf8eff3c04f023c0cf053c00f043c18f073c24f0a3c20f0b334ca351e444ee092bfff3c30f0e3c34f0f3c40f133c44f163c48f143c54f173c64f1a3c60f1b3c70f1e3c74f1f3c88f233c94f273c93fff3ca0f263cb8f293ca8f2b3cb0f2d3cbcf323cc0f333cd8f313cd0f353cecf373ce4f413cf8f3c3cf4f3a3cfcf403d08f433d10f453d18f483d2cf493d30cd728c478d13c024c3d1cf4ffffcf573d34f503d38f523d28f5b3d58f5c3d60f5a3d64f5d3d84f633d78f5f3dc4f703d80f623d94f733f73fff3ddcfdb3f64fd83f68fdd3f7cfe03f78fe13f98fe23f90fe33f9cfe83f94fea3fa4fec3fbcfeb3fc0ff23fb8ff13fb4ff43fd4ff83fccff63fe4f643374a321e544f10934ffafffcffb3fdcfff3ff0ffe3ff50014001002400d0044019005402500a402d00c401d008403d01140390104057fff4051020404900d404d0174069018405901c406d01e407d019408501d408d0224091025409902740a102940b102b40a902e40b503140c902f40c10393dc8cd828d079213bc24b40d103340d7fff40e103a40d903740ed03e40f503c410503f41150404121046410904a410d047411104c412d0494137fff413d05041390514149054414d0564155057416d05d416105e4169059417d0604171062418d06141a1064419506941b106741b906641b506f41a8f753364a361e504fb095d07141ad072fffd07341d107641c107741d507941e107a41ed07c41f507e4201082421107f421508342050874227fff421908d422d08c423d08a4221091423909242410954251098425d0964269093427109e428d09d427d09b42650a042850a442950a742a50a242a10ab3de0cdb290879313e825642b7fff42b10aa42990af42c10ae42c50b442c90b542d90bd42dd0bb42cd0ba42e10bc42e50c143090be430d0bf43290c443150c0fffd0c743190c843250cc43350cb43390d0434d0cf43450d843490d443550d743590da43650db43710dd43810de43910df438d0e24384f663314a211df44d908d7fff439d0ed43a10e543a50ec43b90e643a90eb43d50f143bd0f243f50f043d10f343d90fb43dd0f843e90fc43e7fff43f910543fd10144291034409106441110744311004425108442d10d443910f4445112444d1144459110445d1154461119446d11c446911d44851233dd8cdc28dc7a013f0258fffd11e448111f44911254489127449912844a512a44ad12c44b513044bd13244b913444c513344e513644dd13dfffd13544f113844e913b450513e44fd1424519140450d145451d1444521149452914b453914d453114f4541151454d1524551158457515545591574584f743380a391e604f40941160456515a457115ffffd15b458915e4591168458d16645a916545ad16745a516d45b116e45bd17045cd17145d7fff45d917945d117245e117b45e917f45f117745f518045f91814609183461518746111864625188463518e462d18a463d18c4641193464919746511963de4cda291479e13f42594657fff466119a466d19d467119e468119f4685199468d1a746891ab46951a646911a846b51a946a91ae46b11b0fffd1b346bd1b146d11b646d51b246e51ba46dd1b846ed1bd46f11c146f91c047091c347151c646fd1c847291c747311cb47391c9473d1d147491cd4750f7a3398a491e8450109751d0fffd1d6475d1d547611d347691db47651e047751e1478d1e247911e547991e847b11e747ad1ea47b51ee47a51effffd1f047c51f247d11f347f51f647e91fb47f1201480d20248011ff481d1fe481920848252044815214482921548592174835218487927d49f92193e00ce7291879f13f825afffd21a49fd2804a0527c486d2834a092864a212844a1d2894a1528b4a2928c4a392944a3528f4a452904a552924a5bfff4a4d2984a6d29a4a5d29c4a7529e4a892a04a852994a7d2a34a912a54a9d2a94ab52ab4a992ae4aa92a84abd2b14ac12ac4acd2b24ad12b64870f7b33b0a481e905000973fff4ad52b84b092b94add2bb4af52bc4b052ba4af92c44afd2c04b0d2c64b1d2c54b212ca4b2d2c94b312cd4b3d2d04b452d24b512d5fffd2ce4b4d2d74b612da4b592db4b712d94b792e44b7d2e24b812e64b752e84b8d2ea4b952e94b9d2e14bb92ec4bbd2eb4bb51f53d44cad2824765130421dfffd2f048752f34bc52f54bc92f64bd12f74be12fb4be92f94bf52fc4c0d3004bf92ff4c093014c193044c15308487ffff4c2530a4c1d30b4c5930e4c3130f4c353114c553104c693134c493174c5131c4c7531e4c8931f4c6131b4c853194c913234c813254c993274880f7c33a4a3c1e94502097932cfffd3284ca532a4cad32d4cbd3304cc93314ccd32e4cd53344cd93374ce13394ce933c4cf53434ced3424d01345fffd33e4cfd3464d053494d1134a4d1d3484d3134e4d353504d3d34b4d493534d453544d593554d613594d7d3574d6d35c4d7535a4d853604d792223df4cea290c7a6140c25f1e8bfff4d893634d913674d993654da13694da936c4dc136b4db536e4dbd3714dc93734dd13764dd53784de537a1e9ffff4ddd37d4df137b4e053804df93824dfd3864e0d3884e113894e1538a4e1d38c4e3538b4e3d3934e413944e4538e4e493954e693974e613964884f7f33a0a441e8c4ff096ffff4e6539b4e7139f4e753a04e8539e4e893a34e913a54e993a74ea53a84eb13ad4ea93af4ead3ae4ec53b44ec13b24ecd3b8fffd3b64edd3b54ee53ba4ef53be4eed3bc4efd3c04f0d3c14f093c44f193c54f1d3c84f293c94f493cb4f393cf4f353cc4f453d54f412243e04cdf28e079713cc24f4f613d34f5bfff4f6d3d44f5d3dc4f653dd4f793df4f813da4f853e24f953e44f993e34f9d3e84fa53ea4fad3ecfffd3ef4fb93f04fd13ed4fcd3f14fc93f84fe93f64fd53fc4ff53fe4fe53f74fed3ff501140150154005009407500d40a5019408503140e502d40d488cf7e33c0a471ea05040983fff5041409504d416503d41150514195061415505d41a504941c506d41d508941f508d420509142550a141e50abfff5085426509d42950ad42c50b942d50c143250bd43750e143150e943b50d943950f143f50f543e511144051094435119445511d448510544b51292253e0ccf129287a91414261fffd22e48a144c5139449513d44d51454505155452514d45451594575169458516d459517545c518145e517d462fffd22f48c1464519546351ad469518546c51a946e51b547251bd47351c147151d947451dd47951e147b51d547a51f547f51f148252154835205484489cf8c33aca4c1eac507098ffff5219487522d488522548a523148d5239490523d49352454945255492525949e525d4995289498527d49a5287fff528d4a052914a5529d4a652b54ba52e14aa52e552052ed4bc54854bd52f952352fd522549552454a9526549d52854ad52954b152e54b552f53092323e38ced292c7b9145427154c553254c153454cffff54d953754e153554ed53a54e553c54fd53d54f954055055465509547550d549551554afffd548551154b553d54c554954e5535550555155555455575559558556555d5569553558155b5571561558955f5579564558d568559556655a54c148ccf8a33cca5e1ee851609c94c6fffd56b559d56a55b556e55c556c55bd57355c957055d157855d557655dd57b55e558155e958055f157e561d57ffffd58355f54a95619584560958856255855635593563158e5629591562d597563d5925651590565559b5665596566159c566959f56755a0530d2343e3ccee29347ac14202643c87fff519d46656795a2568d5a5569d5a156995a456a15aa56a55ab56b55ae56e15b056b15b156c95b556bd5b33e2d5b653115b4531d5bb56ebfff56e55b756f15bd56fd5be57055c357095c057115c557195c957215c757295cd572d5ce57495d157315d3573d4684710f2031f09d81cd049007b3fff57515d057555d6575d5d957615da576d5dd57715de577d5e157895e057915e5579d5e357995eb57a15ea57a55ed57b15f157bbfff57bd5f357c95f057d15f757d95f857e95f557e55fb57f55fc57f960057fd6025815601580d6045819607582560a582d60852a120c3da0cc4288077c1360234fffd60c5835231583d235584d6115839614585561058596185849619587161a585d61e586d61d587d6225881623fffd24a48d96245899625589d62158a562858b963258ad62d58bd63058a962c58cd63458c563558e963758d963c58e163958ed63e58fd64058f54d348e0f9333bca4f1eec51709cd6415909645fffd6463e35644591d6435925648593564b592964c594164e593d654595d65159596525955653596165d3e47fff5971659598165a596d65e598565f59896635995664599966759a966859a566c59ad67159b566e59c967059d566f59dd67459e167353152373e40cf229387aa1418262fffca5059e567c59d967f59f568259e96805a0568459f967b5a196855a0d6895a2168d5a1d68b5a3968c5a296915a49694fffca3b5a556905a4d68f5a5d69a5a596985a756995a6d69e5a816a35a7169f5a856a25a916a65a956aa5a9d6ab5ab16a85ab56a95ac14c848e8f9533e0a541ec050c09a16b23e9bfff5ab96af5ac56b45ad56b85acd6b65ae56b75ae96bd5afd6bc5b0d6c05aed6c15af96c55b096c65b1ffff3e716c45b216ca5b2d6c95b316cd5b396cf5b416d15b496d35b556d45b596d75b696d85b6d6dc5b756e05b7d6de5b856e25b956e45b8d6e7535123b3e48d0429747bc1460274fffd6e65bb16e85ba96e95bad6ee5bd16ed5bc56f25bc16f35bbd6f55bd96f85bdd6f95be96fc5bed6fd5c01702fffd6fe5c116ff5c057035c157085c2d7075c1970c5c3570e5c3d7145c257165c417115c497135c557185c717195c6d71d5c797175c697255c7d4d24920f963400a5c1ee051409c3fff5c817235c8572b5c997285ca97295cb172d5cc172e5cbd7325cc57335cd17355cdd7365ce57385ced7465d097455d0d7445d23fff5d317475d5174b5d297495d3574e5d7175e5d7575f5d817615d8d7c55f117ca5f197c95f217cb5f317d05f1d7d25f3575052b120f3da4cc7288c77f136c237fffd7625f397d15f557d65f3d7d95f4d7d45f697d75f7d7d85f717de5f897e75f817e15f8d7e55f997e85fad7e4fffd7ec5d917e95fa97ee5fb57f05fbd7f15fcd7fc5fd17f25fd97fa5fe57f85ffd7fb60097fd60197fe6001801600d805601d804602180b5d954d54900fa53418a5f1ef851a09d980afffd80c48e58095d9d80d604d814603981260598106055818606581a606d817607581c607d81e608d8216081249fffd822609174f609d828609982d60a982560b182e60c182f60dd83260c583460d583660e183960ed83360e983d60f183f610583e6101768536524d3e90d0229847bd1464275fffd43450cd8423ba5844611d846612184b613184d612584f61298536139851614185661518526155859616d8573ea985a53594d761718586181861617bfff6191862618d86861a586a619d86661ad86c619586e61c186f61cd86d61c587861d987461c987a5b654354644eed31249a51c0445d06e57665da976c61d7fff61ed87d61f987f620187c62058836209884621d8856221886622588b622988e623d88c6243fff5dd988d5da58955cf589662618946249897626989e626589b628589d628989c628189f62918a5628d8a6629d8aa62a18af62a58ac62b976b536124c3e9cd0329807bf146c277fffd8b034158b162c98b362d18b662d58b762e58b862e98bd62ed8bf63098c0630d8c462f18be63058ce63218c6fffcd0163318c963298cb63358cf63418d263458d563598d363518d8635d8dd63698d963798dc63818db63918e2638d8e963958e663bd8ec5de94ed492cfac3420a621f0051c09e3fff5ded8e763a18ea63ad8ee63cd8f063c98ed63d58f163d98f763f18f464058f863e98fe6401902640d90563fd8fd6413fff641d7516419908642990b643190d643990f6445909644991064599176461914646d91c646991964819216489926647591e6491777537523c3e50cf429547b1143426953c54db647d779537bfff648d925649d92864a992b64b992c64c193364a593464c993164d993564dd93864e993cfffd4ee539193d64f993951f977e650593b65019436509948651593f6511946652994c652d950655194d6539951653d953655595665499575de14ec4938fa8341ca641f0451d09e7fff6560f9765654dc656d95c657595a657d9606579964658996665a5965659d96a65a196c65b596b65b996f65c0fa965cffff53c997165d197565d997865dd97265e997965f997c65fd98366059876609984661998566219896629980662d98d663198f664577c537d23f3e60cf7294c7af142c2675383fff3e757816641992664d994665998e666199a666599c666d99f66799a166759a066919a269a5a6869ada6cfffd77f3e6da6d5369a6a69bda6e69c1a7269cda7469c5a7669dda7969e1a7569f1a7b69e9a846a09a7d69fda836a19a876a21a856a259a35e094ef4940fad3434a631f1452109f4d09fffd9a55c2924f6a31a8a6a35a8e6a2da8f6a55a966a4da906a7da946a65a926a45a976a71a9e6a75aa06a8bfff6a84cf966a5aa36a912415df5aa66a95aa76aa1aa96aa9aab6ab1ab06abdaae6ac5aad6acdab76ae1ab66ae5abb6ae9abd6af1abe66c978353c12523eb8d0a29987c2147827afffd1de66d17226b01ac16afdac26b0dac46b15ac66b1dac86b25aca6b35acb6b41ad36b45ad26b51ad96b55ad75e11ad6fffd9b56b6dada477dad86b71add6b7dae06b79ae16b89ae56b8dae76b91aea6bb1aef6badaee6bc1af36bb5af16be5af26bd19b85e1d4e54908f9e33e8a561ec850e09abfff6bd5af66bedaf76be1afc6bf5aff6be9b016c11afe6c21b056c19b096c41b076c29b0b6c35b0e6c49b136c31b0ffffdb116c51b156c61b166c65b1e6c5db1b6c81b216c7db236c89b246c95b266c9db2a6ca1b296cc1b2b6cb1b2f6cb9b3d6cb5b3166cd78053cd2513ec0d0c29a07c4148027c53d54f4fffd9b666e5b336cc9b386cd5b3b6ce9b3966ddb416cf9b3c6cfdb406d09b466d0db446d15b476d25b4a53e3fff6d214c966e99cd66f9b4c6d2db4f6d51b4d6d55b536d5db526d59b586d69b596d71b5b6d75b5f6d79b636d85b626d95b666d919bf5e414fb4950fab343ca691f1c52309fffff6db573a6da5b6f6d81b706db1b716dd5b676dc9b736dd9b746db9b776de1b796de9b7b6df5b7c6df9b806dfdb815e45b836e31b8bfffdb876e19b886e25b8d6e29b8f6e41b966e45b8e6e49b936e61b956e65b9a6e51b9b6e91b9d6e81ba26e85b9766f173c52751f93d54cb128347691314221fffcfb167319ce673dba36e99ba76e95ba96eadbad6ea1baf6ea9bac6ec1bb46eb9bb56ec9bb16ef1bba6eedbbdfffd9d06efcf8466edbbe6745bc26f01bc16f0dbc46f15bc76f21bc96f39bca6f2dbcd6f19bcc6f45bd46f59bcf6f55bd76f65bda6f6d9d85e4d4f7494cfaf342ca651f0c51f09effff669d4b166b99ad66b19ab66a99bd66a19c166999c0671d9c2670d9c467199c567499d367659da67519d56773fff67599e667754ab67819cb66c199765f5963652592f64558fb63858c762b589361e585f611582b60457f75f75bdd6f79be16f71be3675d79a53d92553eccd10299c7c81490280fffdbd86779bdf6f81be26f91be56fadbe86f99be76fb9be96fc1bef6fc5bf26fd1bf36fd5bf66fddbfa6fe1bf96ffdbfc6ff5c00fffd9e16fedbfe700dc087005c0c7025c0b7029c0d703dc107039c11704dc127051c16705dc187055c19708dc1c70899e55d494ae4838f6a3318a221df84da08d9c25709bfff709dc2470a1c2970a9c2d70adc2c7431c2e7435d0e743dd147455d117441d137449d167461d1a747dd17746dd1c70bdd19fffdd1e74a1d1d748dd207499d24749dd2274a9d2b74a5d2c74bdd2d74b9d3274c5d3374c1d3474d9d3574ddc33676d73f526d1f73d4ccaf282c767130c21f67a3fff67b99e774e5d3874f5d3a7515d3e74f1d427501d437511d477505d487519d4c752dd4a7525d4d7539d4f75459e97543fff67add5a6729d527551d56755dd58756dd537571d5e757dd5d7585d60758dd647589d6775a5d6575a1d6b7599d6a70c19ea5dc94c048a8f863388a3e1e684f6094bfff70c5c326801c3475b1d7475b9d7075b5d7675c5d7275e5d7875d5d7a75f9d7d75ddd7b7605d7f7601d7c761ffff760da0170d5c367101d857621d847619d8a7631d8f7609d8e762dd907645d977651d937649d957661d967675d9c7665d9a7679c3e67b579554192573ef8d1a29d87d214b828afffd756532dd9f7681d9b7685da47689da576a1da97699dab76a9dac76b5dae76bddb076dddb276c5db476cddb676e54f976d7fff5e49dba76e1dbe76f1dbf7701dbb770ddc27711dc57719dc8771ddca7739dc9772ddcc7735dcf7741dd17749dd370dda065dbd4cc48a4f853384a3d1e644f50945dd4fffda026811c3d7759dd57765ddc7761dda7779ddf7775de27781de37785de4779dde577a5dea77a1ded77ada0377c1a23fffdc3c7799dee77b1df377bddf277d9df777d1dfd77e1df977f9dfc77e9dfb77fde007805e027811e037835e05781dc3f6815770533922c3e20ce4290079c13e0254710bfff78319e27829c45677de08710de067825e107839e117849e15784de187865e177851e167869e1b7875e1f6821c497105e1c67c7fff7881c4a7879e227891e21788de2b7899e2778a1e2a78b1e2d78c5e2e78bde3378c1e3778d9e3578d1e3271199e45cf949c47e0f5432c0a0c1da04c40881c44fffde395e59e387009e3c78e9c4878ede4478f9e4278f5e407915e417919e477925e487929e4b7935e4c794bfff711dc4b7939755793de507159e557945e567961e54795de5c7969e61794de5e797de5b7981e637989e6479a1e6779a5e6d7995c50682579453e92563ec8d0e29a87c6148827efffd7407131e6679a9e6b7169e6e79b1e7079c5e6f79d1e7279e5e7679d5e7c79e1e7a79f5e7b79fde7e7a05e827015e83fffdc597a017417a19e857a11e8b7a1de897a21e927a29e977a51e967a4de987a69e957a6de997a71e9d7a89e9e7a8dea0715da1b5e154e148f4f9933d4a511eb45090997fff716de9f7aa9ea17a91a1a7a99ea57ab9ead7ac9eac7abdeb17acdeb07ad1eb57addeb87ad9eb97af1eba7af5a077b23fff7161ebe7afdfb07ec5ec67ec9fb47ed5fb67ee1fb77ecdfba7ef1fc27ee5fbb7ef5fbe7f05fc07f11fc37efdfca7b1dc5c6829786538923e3e68cf629487ae1428266683dec97b29a1e7b33fff7b2decf7189fc67f31fcb7f39fc57f41fcd7f45fcf7f4dfd27f55fd67f51fdd7f69fdc6877fff7b39ecd67b1ed07b45c5e7f6ded27f5dfd87f7dfde7f65fe57f91fe07f99fe87f9dfea7fa5feb7fb1fef7fb5fee7fc1ed471c9a1c5e614fe4968fb43448a6b1f285260a09c4e7b5bfff7175c647b4dede7fc5ff27fd1ff37fd5ff87fd9ffa8005ff77fe5ffe7ffe000800a00980120038019c51fffded771c1c737b960057b8e00c8022007802a00d802e010803a00f804e01180520128066254806a018896201c807a01b7bfdc71687d79953f52593ed4d1129b47c9149428152c1ec07b57fff7b9a01d7b81ee77136021807e020808a026808e02b8092027809602980a202c80b603580d202a53f1efb7aedee1fffdee280b9c4f80c9eea80de03380e203680e603b80f603a810203e810603f80f2043810a04781160448131ee971819ef5d4d4af482cf67330ca1f1dec4d708cd9f27ba3fff811a0487b9204d813e04e8146050814a0548156056814e059815e058816a05c895625789c226f89b9eeb8179a21816ffff7bb205d817e060819a06181a206781b206b818a06a81a606d81ba2568a2a27189ca070896a07189d20737bb9c7567cd75752c92113db4cc928947811374239fffde9052d575981bdefc7bea07481ca07581e207981da07781ea07b81f2082820228982062a28a2e2888a962bcfffd79c7a31ed852cdefd820e084822a08782160898222086822e08c823e08e82360948a8e28e8a9a28d89ce25982422c18245efe71d1a355e5d4ff496cfb6344ca6e1f2c5270a0d9b167c3fff67d19f667d5a2067dda0b67e1a0c6835a1368d1a256889a266891a2868a9a3768e5a3c68d9a3b68e3fff68e9a2b68399f9678d9c966bd99565ed961651d92d644d8f9637d8c562ad89161dd85d610d829603d7f55f6e0928a920937bb5c7868fd79d54052583ee4d1529bc7cd14a42855e6da105e25a2771dbfff7c0209a7c0a09d825a09c826e09e828209582860a2827e0a382920a582a60a782ae0a6fffd7a05e21a297c11a3e71de0a87c160ad82ba0ac82d60aa82c20af82da0b982f60b882d20b782fa0bb89720c082ea2bd82f1f1571e5a405e795084990fc03470a711f505300a30a6c68f5c1ffffdc1d7185c1b7069c637199c7e70e5c7a71f1c81720dca471edc7d7295c7f72f9ca6729dcbf7360a78fffdca872a9a417209c5f7149c387079c046fa9bd06ecdb9c6e09b686d39b346c69b006b99acc6ac9a9869fa0c18afa0c27c05ca9691979f540125c3ee0d1429c07cc14a02847195eef7c5bfff7c6a0bf7c51f1783120c383160c6831e0ca83260c8833a0cf83420d1834e25e834a25d83522d672b1f187a39ef6fffdf03835a0d7836df6883560d8836a0dc83660de83760df83820e189da0e483b626089e22668b5e2d88389f1971a19fa5d614b44840f6c3320a241e004dc08e1cab83a3fff7b6a0e36845ed989de0e983aa0eb83b20ef89ea0ee8a0228c8a9e0f08aa22c48afe2f08b0a2f28bc7fff7c6dcc068560f27c760f183ce0f583d20f683e225b83de0fb83f228f89d60fd8b022da8b0e2a98a46279897e2c58c920f97b75cc269397aa54252623edcd1d29e47d514c428d7c217a47c2bfff730df0784160fa8412106840e109840a1078422290842a2db8b662dd8b722c68b7e2f38c2e2f4fffdf1c5e29cc17c79f06842e10f844a10e8432123847210d84461108aae32589862f68b7a2c98be229289ee2c793e230d8451f097381a445e8550e49a8fc13488a7e1f685360a4bfff7c81f63844e11e847e1368a4e13784ea13884fa2e08a522c88b862e88bd630a8bde3288c3a30f8c9e3268cf9ef384e7fff84f1f2184ee13d850215289f21848b2a2628a5a2e386862fa8ca630c8be62e28b2e2aa8a5e27d898e2fb8d021507c7dcc468b178d53a52453e84cfd29647b5144426dfffdf227d89f657d921158475f66848612c849212284fe12785462e58caa1558c423118bf63128cae31693e632cfffdf677b11ef07cbdf2385c611685ae141850a143851a12089a61538a6a1548c4e3058b922ce8c5632d8a0e4fc94b232f855df697365a4f5ead507498cfbf346ca771f4c52f0a2de8f72b5f30fffe1177cc62fe8562156856629985aa2958bf22988cba33f8d0a3598d0e35d93ea35a94ba52d951df7c851ffff72c5f277ca212b85be16c8d1a34585b629d8c5238d8ab23a78d0635f8dce548903e54694d63c1940654a910e1ba7da9cc668b578c53a12443e80cfc29607b4144026c7dfe16efffd7a28addf7d85ce2b48ace2b28ac62b08abe2ae8ab63028cc23478d623448d7a3c48f0e3c28fd63c05eb7fff7cba15a85c9f6c8992186881a27e8b9a2cc8c023318c5e35b8d223338c662ff8ba62cf8ad629b8a06267953e3c78615f7e736da425e9d5034974fbb345ca731f3c52b0a1d4e3fffdcc868b9cc585d217085d618786221898c0e332862a18c8c726058cda3378ce634996be34a96ba5fd97f3fff690d4e6721211872ba19e84961768522190856e17a8c622658b9e34b8cd65b08c0657f8b3654b94c227f93f65fe8f2218b7db5cdd69417ac542d2653f0cd1f29ec7d714cc28f7daffff7db9f70849a1b98d8618e882e207882a31a8d723748c7636095ea3728dda3788dde57e8dd657b96565947e0218dfffdf247cca1a084a21b885de3648bae3c58f1a38c8d8a5ff8dea3ca96c63a695f23f4952652f8f6a4fb965a3db8821f6f7325a2f5e2d4e7490cf9f33eca571ecc50f09ad4d072bdc678573fff857615f857a16185822d18d3231b858a34e8d4651b8d8e3668d96517945a5159452513944bfff736a144533612a720219f863e1788e3a165864e3dc8fda3a898024288f265b3965e57d903a54c94ca41093fa518910a20e7e09cb069557af54352693f14d2129f47d914d4291499da31fffda14714dea87aa60fe84a612d8d3637e8d3e3688daa37995a63678db65669596564958e5629586560fffd25f6915a167cce1be72d631f7c32390865e2098eaa3f890a66028f7a4c496ca599961a412954a538947a50495b24468845f717371a575ec550f49acfc6348ca7f1f6c5370a4e12f6861ef47caa1307cda334fffe1318f8e3698e0237b96ea37c8f2e5838f7e3dd96d25b796625cb972a5c99721a567bc637dfffdf2588321a586edf838f3238f8f823a98fde42a980e411931a5b5966e581959e54d94ce51993fe5cf911612e7cd1cb2684976d53292263e08cde28e879613c824efffdf357cdd7b28515f3a7cee14c8dfe14b8d423918e5659a8e5e3929736394994658094c664e980664c992e64afffdf847dc9ec3859a1bf5c9e3937c363ad88363cd8f863fb90b260491125d096da59c960a568953a534946a50098224158691f387379a595ecd51149b4fc93494a811f745390a57fff737e16388ea39a870236b8ee23b78eda3818ed23b38eca3b18ec23af8eba42f8eb23ab912642b924a4919243fff931dcc7868e21086f644790b64138fe63e48f3a3b58e5a3828dba3538cea3208c1a2ec8b4a2b88a7a28489aa64d924e23b7bc9ce269457ae54292663f08d1e29e87d614c828e8527fff7be1ccc85e5cd18e6239d85f23998e7a39c8e7e5d48e6e3a2967666c9746650993e668994a6669996664fffdce18f45f266eda14a86aa1c48f8a42e8fea448995a384905260b92525cc96f65a0962656f955653b9486507999e4c588f1f857329a525ec150c49a0fc43480a7c1f605340a421a6fffe2128e2238588563b98f9e3eb8eee3e58fa241b8f9a4199062417905a47d91f247b91ea47991e247791da2429323fff925e1a8870644b90c641e8ff63ea8f423be8e923838dc23568cf23228c222ee8b522ba8a8228689b265391fe2177dcdcd268c178e53a92463e88cfe29687b6144826efffdc85721a17b86a61c2868a1bc8fa6387973a3ec8fca5ee8fbe3fe97ae5ea97a65e8979e5e697965e4978e5e2fffdce384c9cb6864620f869e41f86024308ff266b995647e912a60792625d396e659f961656b9546537947650397b64c988f5f81721da535ed551449c0fcc34a0a841f8053c0a6176efffdef786ba192859217d865219586621ac870e1df87161c687721db876a1d987621d7875a1d587521d3874a23efffe2145dd1f39871e1b0865a17f859e14d84ce11983fe0e5832e0b1825e07d818e04980be0157fedfe17f1e669932e1e07e1dce469257a5540925e3ee8d1629c87ce14a828686affff7cb19fc877a1e4906a3f0914e452975e41c8fb668a9a2644c9a1e6869a166849a0e6829a0668099fe67e6951f8b8f4a199fffe24086b644d908240090ca66a99524ca925a60697b25d296e259e961256a954253694725029a224808775f406edd9fb5d694b64848f6b3328a261e084de08ebfff732dcb486be1b390ce43490ea35490e25a390da43597c665999b667399ba66f9a7a69d9a7269b9a6a6999a63fff86c63cf72cdc69872644e900a41d90de68b99c6657920a49998265ef97565bb968658795b655394e651f941669f93322417e21ccd69717b954552713f1cd292a147e114f4299fffd9fd71adca0727dc9e7275c9c726dc9a7265c98725dc967255c94724dc927245c90723dc8e7235c8c722dc8afffdce67339cb767f9c8871b9c5470e9c207019bec6f49bb86e79b846da9b506cd9b1c6c09ae86b39ab46a69a809a864cd890df8a7289a585ed151049b0fc83490a801f705380a53fff3dba1e1879e44f8ef2451920e487921a68d91426a39a926a59a826d59b526d39b4a6d19b426cf9b3a6cd9b30fcd87223d68ffffff892245490e64249a8a68c99ca658933e49a982a5f0975a5bc968a58895ba55494ea520941a6d692061e27cf5ca167fd75b52dd2133dbcccb289c783137c23bfffdf3e872a20288061e387961fe87f61fc87ee1fa87e61f887de1f687d61f487ce1f287c61f087be1ee87b61ec88fdf86885bfff879a1cb86ca19a85fa168853a134846a100839a0cc82ca09881fa064812a0308059ffc7f89fc89b5e495880df3f72e5a175dcd4cf48acf87338ca3f1e6c4f7094ffff86721d08e2a4019012403901a405901e6259892623988a621988261f987a61d987261b986a6199862617985bfff866e3d390ee48487324559b6a4219a9e68e99d265a8e8649b98325f297625be969258a95c255694f25229422626934a2497e39ccf69757bb545d2733f3cd2b2a1c7e314fc29b739e3d8fffe40a8f55f2b91be46e91b643e91ae46a91a6468919e4669196464918e4629186460917e45e917645cfffe4d0734249d9215f74915a43c908a4088fba3d48eea3a08e1a36c8d4a3388c7a3048baa2d08ada29c8a0a2689b624708915f3c7395a5f5ee151849d0fd034b0a881f905400a73fff9101f4191b243d922a48c92224a1927a49f92e24b792724b592d24b392ca4b192c24af92ba4ad92b24ab92a9f44934ffff928248991ca45b910642790363f38f663bf8e9638b8dc63578cf63238c262ef8b562bb8a8628789b66db92e62187de9cd368c978f53ad2473e8ccff296c7b7144c26f5e8da3371b7fff8605edc860a409908e64098fe63e98f663c98ee63a98e663898de63698d663498ce63298c6630fffd7a6692221a873a4bb71aa6dc7c2e6a99a3e675996e4ce989e60d97ce5d996fe5a5962e571955e53d948e50999064a68911f7573a1a5b5edd51349bcfcb349ca831f7c53b0a5e475fffdf45923e4a392ea4bd92f26c39a9a6c19b026bf9afa6bd9af26bb9aea6b99ae26b79ada6b59ad26b39acbfff7e3240c929648b91c64579b764d59aa269099da65c990a628983a5f4976a5c0969a58c95ca55894fa524942a6c492fa24b7d19ce969857bd54652753f44d2d2a247e5150429d7c39f127c47fff86d645a86da6aa9bde6f69bd66f49bce6709bc66f09bbe6ee9bb66ec9bae6ea9ba66e89b9e6e67b09f897de2213891e4d1fffe6d99b166ab9a46677997664398a660f97d65db97065a79636573956653f949650b9be645886d1f1071b19c85c914804770f3832509f01d304a808124a2fffe4b693024d4935a6df9c4a7119b0a70f9c3a70d9c3270b9c2a7099c227079c1a7059c127039c0a7019c03fff909a4c292a248e91d26f29b7a6c69ab269299e265e991262a98425f697725c296a258e95d255a95025269432710936a2467e35cd469697b6544926e3f28d262a087de14e8296fffe1ea873e1e8873623487fe23288c623088be22e88b622c88ae22a88a6228889e2268896224888e22288862208937fff886620487a61d186de19d860e169853e135846e101839e0cd82ce09981fe065812e031805dffd7f8dfc99c4e4d788cdf8f73ada475ea15044980fbc3460a741f4052c0a21cb873c3fff88721eb9bea72d9be272b9c527299ca27279c9a7259c927239c8a7219c8271f9c7a71d9c7271b9c6bfff72edcd5886e2359c566fb9b866c79ab669399e665f991662b98465f797765c396a658f95d655b9506527943672c929224c7dd9cea69817bc54692763f48d2e2a287e6150829e930e4dcfffe4d892fe4f293c64f093be4d993b64ec93ae4ea93a64e8939e4e693964e4938e4e293864e0937e4defffe4db93064a79236473916643f909640b8fc63d78ef63a38e2636f8d5633b8c863078bb62d38ae629f8a1626b9caa4ee8929f7973bda5e5ee951649c8fce34a8a861f8853e0a6bfff7d81f5f7d797717d71f5b7d69f597d61f577d59f557d51f537d49f517d41f4f7d39f4d7d31f4b7d29f497d217be7e49f7bfffdf427cb5f137be5edf7b15eab7a45e777975e4378a5e0f77d5ddb7705da77635d737565d3f749672e92a62007d85cba6865775534522d3e24ce5290479d13e42557d1df947e4df90fffdfaa7ea5fa87e9dfa67e95fa47e8dfa27e85fa07e7df9e7e75f9c7e6df9a7e65f987e5df96fffdf917dddf5d7d0df297c3def57b6dec17a9de8d79cde5978fde25782ddf1775ddbd768dd8975bdd5574edd219cbe4f3893dfab73b5a635efd51b49dcfd334bca8b1f9c5430a7ffff72f1cd673b9d077419d057411d037409d017401cff73f9cfd73f1cfb73e9cf973e1cf773d9cf573d1cf373cbfff73b1cd772f5ca37225c6f7155c3b7085c076fb5bd36ee5b9f6e15b6b6d45b376c75b036ba5acf6ad5a9b6a066e093d224e7eb1d0869897c054712783f50d302a307e815102a0fffda6488762059d267489d1e7469d167449d0e7429d067409cfe73e9cf673c9cee73a9ce67389cde7369cd6734fffda4b887a2379cc67179bf66e39b266af9a5667b998664798b661397e65df97165ab9646577957654394a650f9d2e4f58945fad7425a655f0551d49e4fd534c4a8d1fa45450a87fff6932765887e7639d8a7619d8275f9d7a75d9d7275b9d6a7599d627579d5a7559d527539d4a7519d4274f9d3bfff692a2369d2a7309c5a6fc9b8a6c89aba69499ea660991a62c984a5f8977a5c496aa59095da55c950a528943a76493da2507eb9d0a69997c2547927a3f58d322a387ea15182a2fffe2389dfe77e9df677c9dee77a9de67789dde7769dd67749dce7729dc67709dbe76e9db676c9dae76a9da6768894bfff9d9a74c9cca7189bfa6e49b2a6b09a5a67c998a64898ba61497ea5e0971a5ac964a578957a54494aa5109e024dd88e5f9573c5a4d5ea55054984fbd3464a751f4452d0a27fff9e6a7999e627979e5a7959e527939e4a7919e4278f9e3a78d9e3278b9e2a7899e227879e1a7859e127839e0bfff9e067679d367339c666ff9b966cb9ac669799f6663992662f98565fb97865c796b659395e655f951652b944679b93de2537ebdd0b699d7c3547d27b3f5cd332a3c7eb151c2a3
open Friedland.Binary.PivotSteps
def mask := geometric 10140 10452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n81 := eval% (catRows 10140 (row 15 26 26 P) 81 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n81eq : catRows 10140 (row 15 26 26 P) 81 0 = block0n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block81n82 := eval% (catRows 10140 (row 15 26 26 P) 82 81)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block81n82eq : catRows 10140 (row 15 26 26 P) 82 81 = block81n82 := by decide +kernel
def block0n163 := block0n81 + (block81n82 <<< 821340)
theorem block0n163eq : catRows 10140 (row 15 26 26 P) 163 0 = block0n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 0 block0n81 block81n82 block0n81eq block81n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block163n81 := eval% (catRows 10140 (row 15 26 26 P) 81 163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block163n81eq : catRows 10140 (row 15 26 26 P) 81 163 = block163n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block244n82 := eval% (catRows 10140 (row 15 26 26 P) 82 244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block244n82eq : catRows 10140 (row 15 26 26 P) 82 244 = block244n82 := by decide +kernel
def block163n163 := block163n81 + (block244n82 <<< 821340)
theorem block163n163eq : catRows 10140 (row 15 26 26 P) 163 163 = block163n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 163 block163n81 block244n82 block163n81eq block244n82eq
def block0n326 := block0n163 + (block163n163 <<< 1652820)
theorem block0n326eq : catRows 10140 (row 15 26 26 P) 326 0 = block0n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 0 block0n163 block163n163 block0n163eq block163n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block326n81 := eval% (catRows 10140 (row 15 26 26 P) 81 326)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block326n81eq : catRows 10140 (row 15 26 26 P) 81 326 = block326n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block407n82 := eval% (catRows 10140 (row 15 26 26 P) 82 407)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block407n82eq : catRows 10140 (row 15 26 26 P) 82 407 = block407n82 := by decide +kernel
def block326n163 := block326n81 + (block407n82 <<< 821340)
theorem block326n163eq : catRows 10140 (row 15 26 26 P) 163 326 = block326n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 326 block326n81 block407n82 block326n81eq block407n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block489n82 := eval% (catRows 10140 (row 15 26 26 P) 82 489)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block489n82eq : catRows 10140 (row 15 26 26 P) 82 489 = block489n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block571n82 := eval% (catRows 10140 (row 15 26 26 P) 82 571)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block571n82eq : catRows 10140 (row 15 26 26 P) 82 571 = block571n82 := by decide +kernel
def block489n164 := block489n82 + (block571n82 <<< 831480)
theorem block489n164eq : catRows 10140 (row 15 26 26 P) 164 489 = block489n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 489 block489n82 block571n82 block489n82eq block571n82eq
def block326n327 := block326n163 + (block489n164 <<< 1652820)
theorem block326n327eq : catRows 10140 (row 15 26 26 P) 327 326 = block326n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 326 block326n163 block489n164 block326n163eq block489n164eq
def block0n653 := block0n326 + (block326n327 <<< 3305640)
theorem block0n653eq : catRows 10140 (row 15 26 26 P) 653 0 = block0n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 0 block0n326 block326n327 block0n326eq block326n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block653n81 := eval% (catRows 10140 (row 15 26 26 P) 81 653)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block653n81eq : catRows 10140 (row 15 26 26 P) 81 653 = block653n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block734n82 := eval% (catRows 10140 (row 15 26 26 P) 82 734)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block734n82eq : catRows 10140 (row 15 26 26 P) 82 734 = block734n82 := by decide +kernel
def block653n163 := block653n81 + (block734n82 <<< 821340)
theorem block653n163eq : catRows 10140 (row 15 26 26 P) 163 653 = block653n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 653 block653n81 block734n82 block653n81eq block734n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block816n81 := eval% (catRows 10140 (row 15 26 26 P) 81 816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block816n81eq : catRows 10140 (row 15 26 26 P) 81 816 = block816n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block897n82 := eval% (catRows 10140 (row 15 26 26 P) 82 897)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block897n82eq : catRows 10140 (row 15 26 26 P) 82 897 = block897n82 := by decide +kernel
def block816n163 := block816n81 + (block897n82 <<< 821340)
theorem block816n163eq : catRows 10140 (row 15 26 26 P) 163 816 = block816n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 816 block816n81 block897n82 block816n81eq block897n82eq
def block653n326 := block653n163 + (block816n163 <<< 1652820)
theorem block653n326eq : catRows 10140 (row 15 26 26 P) 326 653 = block653n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 653 block653n163 block816n163 block653n163eq block816n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block979n81 := eval% (catRows 10140 (row 15 26 26 P) 81 979)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block979n81eq : catRows 10140 (row 15 26 26 P) 81 979 = block979n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1060n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1060)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1060n82eq : catRows 10140 (row 15 26 26 P) 82 1060 = block1060n82 := by decide +kernel
def block979n163 := block979n81 + (block1060n82 <<< 821340)
theorem block979n163eq : catRows 10140 (row 15 26 26 P) 163 979 = block979n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 979 block979n81 block1060n82 block979n81eq block1060n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1142n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1142)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1142n82eq : catRows 10140 (row 15 26 26 P) 82 1142 = block1142n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1224n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1224)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1224n82eq : catRows 10140 (row 15 26 26 P) 82 1224 = block1224n82 := by decide +kernel
def block1142n164 := block1142n82 + (block1224n82 <<< 831480)
theorem block1142n164eq : catRows 10140 (row 15 26 26 P) 164 1142 = block1142n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 1142 block1142n82 block1224n82 block1142n82eq block1224n82eq
def block979n327 := block979n163 + (block1142n164 <<< 1652820)
theorem block979n327eq : catRows 10140 (row 15 26 26 P) 327 979 = block979n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 979 block979n163 block1142n164 block979n163eq block1142n164eq
def block653n653 := block653n326 + (block979n327 <<< 3305640)
theorem block653n653eq : catRows 10140 (row 15 26 26 P) 653 653 = block653n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 653 block653n326 block979n327 block653n326eq block979n327eq
def block0n1306 := block0n653 + (block653n653 <<< 6621420)
theorem block0n1306eq : catRows 10140 (row 15 26 26 P) 1306 0 = block0n1306 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 653 0 block0n653 block653n653 block0n653eq block653n653eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1306n81 := eval% (catRows 10140 (row 15 26 26 P) 81 1306)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1306n81eq : catRows 10140 (row 15 26 26 P) 81 1306 = block1306n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1387n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1387)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1387n82eq : catRows 10140 (row 15 26 26 P) 82 1387 = block1387n82 := by decide +kernel
def block1306n163 := block1306n81 + (block1387n82 <<< 821340)
theorem block1306n163eq : catRows 10140 (row 15 26 26 P) 163 1306 = block1306n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 1306 block1306n81 block1387n82 block1306n81eq block1387n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1469n81 := eval% (catRows 10140 (row 15 26 26 P) 81 1469)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1469n81eq : catRows 10140 (row 15 26 26 P) 81 1469 = block1469n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1550n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1550)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1550n82eq : catRows 10140 (row 15 26 26 P) 82 1550 = block1550n82 := by decide +kernel
def block1469n163 := block1469n81 + (block1550n82 <<< 821340)
theorem block1469n163eq : catRows 10140 (row 15 26 26 P) 163 1469 = block1469n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 1469 block1469n81 block1550n82 block1469n81eq block1550n82eq
def block1306n326 := block1306n163 + (block1469n163 <<< 1652820)
theorem block1306n326eq : catRows 10140 (row 15 26 26 P) 326 1306 = block1306n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 1306 block1306n163 block1469n163 block1306n163eq block1469n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1632n81 := eval% (catRows 10140 (row 15 26 26 P) 81 1632)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1632n81eq : catRows 10140 (row 15 26 26 P) 81 1632 = block1632n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1713n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1713)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1713n82eq : catRows 10140 (row 15 26 26 P) 82 1713 = block1713n82 := by decide +kernel
def block1632n163 := block1632n81 + (block1713n82 <<< 821340)
theorem block1632n163eq : catRows 10140 (row 15 26 26 P) 163 1632 = block1632n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 1632 block1632n81 block1713n82 block1632n81eq block1713n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1795n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1795n82eq : catRows 10140 (row 15 26 26 P) 82 1795 = block1795n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1877n82 := eval% (catRows 10140 (row 15 26 26 P) 82 1877)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1877n82eq : catRows 10140 (row 15 26 26 P) 82 1877 = block1877n82 := by decide +kernel
def block1795n164 := block1795n82 + (block1877n82 <<< 831480)
theorem block1795n164eq : catRows 10140 (row 15 26 26 P) 164 1795 = block1795n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 1795 block1795n82 block1877n82 block1795n82eq block1877n82eq
def block1632n327 := block1632n163 + (block1795n164 <<< 1652820)
theorem block1632n327eq : catRows 10140 (row 15 26 26 P) 327 1632 = block1632n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 1632 block1632n163 block1795n164 block1632n163eq block1795n164eq
def block1306n653 := block1306n326 + (block1632n327 <<< 3305640)
theorem block1306n653eq : catRows 10140 (row 15 26 26 P) 653 1306 = block1306n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 1306 block1306n326 block1632n327 block1306n326eq block1632n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1959n81 := eval% (catRows 10140 (row 15 26 26 P) 81 1959)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1959n81eq : catRows 10140 (row 15 26 26 P) 81 1959 = block1959n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2040n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2040n82eq : catRows 10140 (row 15 26 26 P) 82 2040 = block2040n82 := by decide +kernel
def block1959n163 := block1959n81 + (block2040n82 <<< 821340)
theorem block1959n163eq : catRows 10140 (row 15 26 26 P) 163 1959 = block1959n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 1959 block1959n81 block2040n82 block1959n81eq block2040n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2122n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2122)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2122n82eq : catRows 10140 (row 15 26 26 P) 82 2122 = block2122n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2204n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2204)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2204n82eq : catRows 10140 (row 15 26 26 P) 82 2204 = block2204n82 := by decide +kernel
def block2122n164 := block2122n82 + (block2204n82 <<< 831480)
theorem block2122n164eq : catRows 10140 (row 15 26 26 P) 164 2122 = block2122n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 2122 block2122n82 block2204n82 block2122n82eq block2204n82eq
def block1959n327 := block1959n163 + (block2122n164 <<< 1652820)
theorem block1959n327eq : catRows 10140 (row 15 26 26 P) 327 1959 = block1959n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 1959 block1959n163 block2122n164 block1959n163eq block2122n164eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2286n81 := eval% (catRows 10140 (row 15 26 26 P) 81 2286)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2286n81eq : catRows 10140 (row 15 26 26 P) 81 2286 = block2286n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2367n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2367)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2367n82eq : catRows 10140 (row 15 26 26 P) 82 2367 = block2367n82 := by decide +kernel
def block2286n163 := block2286n81 + (block2367n82 <<< 821340)
theorem block2286n163eq : catRows 10140 (row 15 26 26 P) 163 2286 = block2286n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 2286 block2286n81 block2367n82 block2286n81eq block2367n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2449n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2449)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2449n82eq : catRows 10140 (row 15 26 26 P) 82 2449 = block2449n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2531n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2531)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2531n82eq : catRows 10140 (row 15 26 26 P) 82 2531 = block2531n82 := by decide +kernel
def block2449n164 := block2449n82 + (block2531n82 <<< 831480)
theorem block2449n164eq : catRows 10140 (row 15 26 26 P) 164 2449 = block2449n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 2449 block2449n82 block2531n82 block2449n82eq block2531n82eq
def block2286n327 := block2286n163 + (block2449n164 <<< 1652820)
theorem block2286n327eq : catRows 10140 (row 15 26 26 P) 327 2286 = block2286n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 2286 block2286n163 block2449n164 block2286n163eq block2449n164eq
def block1959n654 := block1959n327 + (block2286n327 <<< 3315780)
theorem block1959n654eq : catRows 10140 (row 15 26 26 P) 654 1959 = block1959n654 :=
  PivotSteps.join 10140 (row 15 26 26 P) 327 327 1959 block1959n327 block2286n327 block1959n327eq block2286n327eq
def block1306n1307 := block1306n653 + (block1959n654 <<< 6621420)
theorem block1306n1307eq : catRows 10140 (row 15 26 26 P) 1307 1306 = block1306n1307 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 654 1306 block1306n653 block1959n654 block1306n653eq block1959n654eq
def block0n2613 := block0n1306 + (block1306n1307 <<< 13242840)
theorem block0n2613eq : catRows 10140 (row 15 26 26 P) 2613 0 = block0n2613 :=
  PivotSteps.join 10140 (row 15 26 26 P) 1306 1307 0 block0n1306 block1306n1307 block0n1306eq block1306n1307eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2613n81 := eval% (catRows 10140 (row 15 26 26 P) 81 2613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2613n81eq : catRows 10140 (row 15 26 26 P) 81 2613 = block2613n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2694n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2694)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2694n82eq : catRows 10140 (row 15 26 26 P) 82 2694 = block2694n82 := by decide +kernel
def block2613n163 := block2613n81 + (block2694n82 <<< 821340)
theorem block2613n163eq : catRows 10140 (row 15 26 26 P) 163 2613 = block2613n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 2613 block2613n81 block2694n82 block2613n81eq block2694n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2776n81 := eval% (catRows 10140 (row 15 26 26 P) 81 2776)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2776n81eq : catRows 10140 (row 15 26 26 P) 81 2776 = block2776n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2857n82 := eval% (catRows 10140 (row 15 26 26 P) 82 2857)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2857n82eq : catRows 10140 (row 15 26 26 P) 82 2857 = block2857n82 := by decide +kernel
def block2776n163 := block2776n81 + (block2857n82 <<< 821340)
theorem block2776n163eq : catRows 10140 (row 15 26 26 P) 163 2776 = block2776n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 2776 block2776n81 block2857n82 block2776n81eq block2857n82eq
def block2613n326 := block2613n163 + (block2776n163 <<< 1652820)
theorem block2613n326eq : catRows 10140 (row 15 26 26 P) 326 2613 = block2613n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 2613 block2613n163 block2776n163 block2613n163eq block2776n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2939n81 := eval% (catRows 10140 (row 15 26 26 P) 81 2939)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2939n81eq : catRows 10140 (row 15 26 26 P) 81 2939 = block2939n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3020n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3020)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3020n82eq : catRows 10140 (row 15 26 26 P) 82 3020 = block3020n82 := by decide +kernel
def block2939n163 := block2939n81 + (block3020n82 <<< 821340)
theorem block2939n163eq : catRows 10140 (row 15 26 26 P) 163 2939 = block2939n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 2939 block2939n81 block3020n82 block2939n81eq block3020n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3102n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3102n82eq : catRows 10140 (row 15 26 26 P) 82 3102 = block3102n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3184n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3184n82eq : catRows 10140 (row 15 26 26 P) 82 3184 = block3184n82 := by decide +kernel
def block3102n164 := block3102n82 + (block3184n82 <<< 831480)
theorem block3102n164eq : catRows 10140 (row 15 26 26 P) 164 3102 = block3102n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 3102 block3102n82 block3184n82 block3102n82eq block3184n82eq
def block2939n327 := block2939n163 + (block3102n164 <<< 1652820)
theorem block2939n327eq : catRows 10140 (row 15 26 26 P) 327 2939 = block2939n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 2939 block2939n163 block3102n164 block2939n163eq block3102n164eq
def block2613n653 := block2613n326 + (block2939n327 <<< 3305640)
theorem block2613n653eq : catRows 10140 (row 15 26 26 P) 653 2613 = block2613n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 2613 block2613n326 block2939n327 block2613n326eq block2939n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3266n81 := eval% (catRows 10140 (row 15 26 26 P) 81 3266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3266n81eq : catRows 10140 (row 15 26 26 P) 81 3266 = block3266n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3347n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3347n82eq : catRows 10140 (row 15 26 26 P) 82 3347 = block3347n82 := by decide +kernel
def block3266n163 := block3266n81 + (block3347n82 <<< 821340)
theorem block3266n163eq : catRows 10140 (row 15 26 26 P) 163 3266 = block3266n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 3266 block3266n81 block3347n82 block3266n81eq block3347n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3429n81 := eval% (catRows 10140 (row 15 26 26 P) 81 3429)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3429n81eq : catRows 10140 (row 15 26 26 P) 81 3429 = block3429n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3510n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3510)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3510n82eq : catRows 10140 (row 15 26 26 P) 82 3510 = block3510n82 := by decide +kernel
def block3429n163 := block3429n81 + (block3510n82 <<< 821340)
theorem block3429n163eq : catRows 10140 (row 15 26 26 P) 163 3429 = block3429n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 3429 block3429n81 block3510n82 block3429n81eq block3510n82eq
def block3266n326 := block3266n163 + (block3429n163 <<< 1652820)
theorem block3266n326eq : catRows 10140 (row 15 26 26 P) 326 3266 = block3266n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 3266 block3266n163 block3429n163 block3266n163eq block3429n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3592n81 := eval% (catRows 10140 (row 15 26 26 P) 81 3592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3592n81eq : catRows 10140 (row 15 26 26 P) 81 3592 = block3592n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3673n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3673n82eq : catRows 10140 (row 15 26 26 P) 82 3673 = block3673n82 := by decide +kernel
def block3592n163 := block3592n81 + (block3673n82 <<< 821340)
theorem block3592n163eq : catRows 10140 (row 15 26 26 P) 163 3592 = block3592n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 3592 block3592n81 block3673n82 block3592n81eq block3673n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3755n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3755n82eq : catRows 10140 (row 15 26 26 P) 82 3755 = block3755n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3837n82 := eval% (catRows 10140 (row 15 26 26 P) 82 3837)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3837n82eq : catRows 10140 (row 15 26 26 P) 82 3837 = block3837n82 := by decide +kernel
def block3755n164 := block3755n82 + (block3837n82 <<< 831480)
theorem block3755n164eq : catRows 10140 (row 15 26 26 P) 164 3755 = block3755n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 3755 block3755n82 block3837n82 block3755n82eq block3837n82eq
def block3592n327 := block3592n163 + (block3755n164 <<< 1652820)
theorem block3592n327eq : catRows 10140 (row 15 26 26 P) 327 3592 = block3592n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 3592 block3592n163 block3755n164 block3592n163eq block3755n164eq
def block3266n653 := block3266n326 + (block3592n327 <<< 3305640)
theorem block3266n653eq : catRows 10140 (row 15 26 26 P) 653 3266 = block3266n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 3266 block3266n326 block3592n327 block3266n326eq block3592n327eq
def block2613n1306 := block2613n653 + (block3266n653 <<< 6621420)
theorem block2613n1306eq : catRows 10140 (row 15 26 26 P) 1306 2613 = block2613n1306 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 653 2613 block2613n653 block3266n653 block2613n653eq block3266n653eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3919n81 := eval% (catRows 10140 (row 15 26 26 P) 81 3919)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3919n81eq : catRows 10140 (row 15 26 26 P) 81 3919 = block3919n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4000n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4000n82eq : catRows 10140 (row 15 26 26 P) 82 4000 = block4000n82 := by decide +kernel
def block3919n163 := block3919n81 + (block4000n82 <<< 821340)
theorem block3919n163eq : catRows 10140 (row 15 26 26 P) 163 3919 = block3919n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 3919 block3919n81 block4000n82 block3919n81eq block4000n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4082n81 := eval% (catRows 10140 (row 15 26 26 P) 81 4082)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4082n81eq : catRows 10140 (row 15 26 26 P) 81 4082 = block4082n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4163n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4163n82eq : catRows 10140 (row 15 26 26 P) 82 4163 = block4163n82 := by decide +kernel
def block4082n163 := block4082n81 + (block4163n82 <<< 821340)
theorem block4082n163eq : catRows 10140 (row 15 26 26 P) 163 4082 = block4082n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 4082 block4082n81 block4163n82 block4082n81eq block4163n82eq
def block3919n326 := block3919n163 + (block4082n163 <<< 1652820)
theorem block3919n326eq : catRows 10140 (row 15 26 26 P) 326 3919 = block3919n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 3919 block3919n163 block4082n163 block3919n163eq block4082n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4245n81 := eval% (catRows 10140 (row 15 26 26 P) 81 4245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4245n81eq : catRows 10140 (row 15 26 26 P) 81 4245 = block4245n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4326n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4326)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4326n82eq : catRows 10140 (row 15 26 26 P) 82 4326 = block4326n82 := by decide +kernel
def block4245n163 := block4245n81 + (block4326n82 <<< 821340)
theorem block4245n163eq : catRows 10140 (row 15 26 26 P) 163 4245 = block4245n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 4245 block4245n81 block4326n82 block4245n81eq block4326n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4408n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4408)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4408n82eq : catRows 10140 (row 15 26 26 P) 82 4408 = block4408n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4490n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4490)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4490n82eq : catRows 10140 (row 15 26 26 P) 82 4490 = block4490n82 := by decide +kernel
def block4408n164 := block4408n82 + (block4490n82 <<< 831480)
theorem block4408n164eq : catRows 10140 (row 15 26 26 P) 164 4408 = block4408n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 4408 block4408n82 block4490n82 block4408n82eq block4490n82eq
def block4245n327 := block4245n163 + (block4408n164 <<< 1652820)
theorem block4245n327eq : catRows 10140 (row 15 26 26 P) 327 4245 = block4245n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 4245 block4245n163 block4408n164 block4245n163eq block4408n164eq
def block3919n653 := block3919n326 + (block4245n327 <<< 3305640)
theorem block3919n653eq : catRows 10140 (row 15 26 26 P) 653 3919 = block3919n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 3919 block3919n326 block4245n327 block3919n326eq block4245n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4572n81 := eval% (catRows 10140 (row 15 26 26 P) 81 4572)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4572n81eq : catRows 10140 (row 15 26 26 P) 81 4572 = block4572n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4653n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4653)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4653n82eq : catRows 10140 (row 15 26 26 P) 82 4653 = block4653n82 := by decide +kernel
def block4572n163 := block4572n81 + (block4653n82 <<< 821340)
theorem block4572n163eq : catRows 10140 (row 15 26 26 P) 163 4572 = block4572n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 4572 block4572n81 block4653n82 block4572n81eq block4653n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4735n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4735)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4735n82eq : catRows 10140 (row 15 26 26 P) 82 4735 = block4735n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4817n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4817n82eq : catRows 10140 (row 15 26 26 P) 82 4817 = block4817n82 := by decide +kernel
def block4735n164 := block4735n82 + (block4817n82 <<< 831480)
theorem block4735n164eq : catRows 10140 (row 15 26 26 P) 164 4735 = block4735n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 4735 block4735n82 block4817n82 block4735n82eq block4817n82eq
def block4572n327 := block4572n163 + (block4735n164 <<< 1652820)
theorem block4572n327eq : catRows 10140 (row 15 26 26 P) 327 4572 = block4572n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 4572 block4572n163 block4735n164 block4572n163eq block4735n164eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4899n81 := eval% (catRows 10140 (row 15 26 26 P) 81 4899)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4899n81eq : catRows 10140 (row 15 26 26 P) 81 4899 = block4899n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4980n82 := eval% (catRows 10140 (row 15 26 26 P) 82 4980)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4980n82eq : catRows 10140 (row 15 26 26 P) 82 4980 = block4980n82 := by decide +kernel
def block4899n163 := block4899n81 + (block4980n82 <<< 821340)
theorem block4899n163eq : catRows 10140 (row 15 26 26 P) 163 4899 = block4899n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 4899 block4899n81 block4980n82 block4899n81eq block4980n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5062n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5062)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5062n82eq : catRows 10140 (row 15 26 26 P) 82 5062 = block5062n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5144n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5144)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5144n82eq : catRows 10140 (row 15 26 26 P) 82 5144 = block5144n82 := by decide +kernel
def block5062n164 := block5062n82 + (block5144n82 <<< 831480)
theorem block5062n164eq : catRows 10140 (row 15 26 26 P) 164 5062 = block5062n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 5062 block5062n82 block5144n82 block5062n82eq block5144n82eq
def block4899n327 := block4899n163 + (block5062n164 <<< 1652820)
theorem block4899n327eq : catRows 10140 (row 15 26 26 P) 327 4899 = block4899n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 4899 block4899n163 block5062n164 block4899n163eq block5062n164eq
def block4572n654 := block4572n327 + (block4899n327 <<< 3315780)
theorem block4572n654eq : catRows 10140 (row 15 26 26 P) 654 4572 = block4572n654 :=
  PivotSteps.join 10140 (row 15 26 26 P) 327 327 4572 block4572n327 block4899n327 block4572n327eq block4899n327eq
def block3919n1307 := block3919n653 + (block4572n654 <<< 6621420)
theorem block3919n1307eq : catRows 10140 (row 15 26 26 P) 1307 3919 = block3919n1307 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 654 3919 block3919n653 block4572n654 block3919n653eq block4572n654eq
def block2613n2613 := block2613n1306 + (block3919n1307 <<< 13242840)
theorem block2613n2613eq : catRows 10140 (row 15 26 26 P) 2613 2613 = block2613n2613 :=
  PivotSteps.join 10140 (row 15 26 26 P) 1306 1307 2613 block2613n1306 block3919n1307 block2613n1306eq block3919n1307eq
def block0n5226 := block0n2613 + (block2613n2613 <<< 26495820)
theorem block0n5226eq : catRows 10140 (row 15 26 26 P) 5226 0 = block0n5226 :=
  PivotSteps.join 10140 (row 15 26 26 P) 2613 2613 0 block0n2613 block2613n2613 block0n2613eq block2613n2613eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5226n81 := eval% (catRows 10140 (row 15 26 26 P) 81 5226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5226n81eq : catRows 10140 (row 15 26 26 P) 81 5226 = block5226n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5307n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5307n82eq : catRows 10140 (row 15 26 26 P) 82 5307 = block5307n82 := by decide +kernel
def block5226n163 := block5226n81 + (block5307n82 <<< 821340)
theorem block5226n163eq : catRows 10140 (row 15 26 26 P) 163 5226 = block5226n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 5226 block5226n81 block5307n82 block5226n81eq block5307n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5389n81 := eval% (catRows 10140 (row 15 26 26 P) 81 5389)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5389n81eq : catRows 10140 (row 15 26 26 P) 81 5389 = block5389n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5470n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5470)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5470n82eq : catRows 10140 (row 15 26 26 P) 82 5470 = block5470n82 := by decide +kernel
def block5389n163 := block5389n81 + (block5470n82 <<< 821340)
theorem block5389n163eq : catRows 10140 (row 15 26 26 P) 163 5389 = block5389n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 5389 block5389n81 block5470n82 block5389n81eq block5470n82eq
def block5226n326 := block5226n163 + (block5389n163 <<< 1652820)
theorem block5226n326eq : catRows 10140 (row 15 26 26 P) 326 5226 = block5226n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 5226 block5226n163 block5389n163 block5226n163eq block5389n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5552n81 := eval% (catRows 10140 (row 15 26 26 P) 81 5552)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5552n81eq : catRows 10140 (row 15 26 26 P) 81 5552 = block5552n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5633n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5633)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5633n82eq : catRows 10140 (row 15 26 26 P) 82 5633 = block5633n82 := by decide +kernel
def block5552n163 := block5552n81 + (block5633n82 <<< 821340)
theorem block5552n163eq : catRows 10140 (row 15 26 26 P) 163 5552 = block5552n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 5552 block5552n81 block5633n82 block5552n81eq block5633n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5715n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5715)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5715n82eq : catRows 10140 (row 15 26 26 P) 82 5715 = block5715n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5797n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5797)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5797n82eq : catRows 10140 (row 15 26 26 P) 82 5797 = block5797n82 := by decide +kernel
def block5715n164 := block5715n82 + (block5797n82 <<< 831480)
theorem block5715n164eq : catRows 10140 (row 15 26 26 P) 164 5715 = block5715n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 5715 block5715n82 block5797n82 block5715n82eq block5797n82eq
def block5552n327 := block5552n163 + (block5715n164 <<< 1652820)
theorem block5552n327eq : catRows 10140 (row 15 26 26 P) 327 5552 = block5552n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 5552 block5552n163 block5715n164 block5552n163eq block5715n164eq
def block5226n653 := block5226n326 + (block5552n327 <<< 3305640)
theorem block5226n653eq : catRows 10140 (row 15 26 26 P) 653 5226 = block5226n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 5226 block5226n326 block5552n327 block5226n326eq block5552n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5879n81 := eval% (catRows 10140 (row 15 26 26 P) 81 5879)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5879n81eq : catRows 10140 (row 15 26 26 P) 81 5879 = block5879n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5960n82 := eval% (catRows 10140 (row 15 26 26 P) 82 5960)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5960n82eq : catRows 10140 (row 15 26 26 P) 82 5960 = block5960n82 := by decide +kernel
def block5879n163 := block5879n81 + (block5960n82 <<< 821340)
theorem block5879n163eq : catRows 10140 (row 15 26 26 P) 163 5879 = block5879n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 5879 block5879n81 block5960n82 block5879n81eq block5960n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6042n81 := eval% (catRows 10140 (row 15 26 26 P) 81 6042)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6042n81eq : catRows 10140 (row 15 26 26 P) 81 6042 = block6042n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6123n82 := eval% (catRows 10140 (row 15 26 26 P) 82 6123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6123n82eq : catRows 10140 (row 15 26 26 P) 82 6123 = block6123n82 := by decide +kernel
def block6042n163 := block6042n81 + (block6123n82 <<< 821340)
theorem block6042n163eq : catRows 10140 (row 15 26 26 P) 163 6042 = block6042n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 6042 block6042n81 block6123n82 block6042n81eq block6123n82eq
def block5879n326 := block5879n163 + (block6042n163 <<< 1652820)
theorem block5879n326eq : catRows 10140 (row 15 26 26 P) 326 5879 = block5879n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 5879 block5879n163 block6042n163 block5879n163eq block6042n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6205n81 := eval% (catRows 10140 (row 15 26 26 P) 81 6205)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6205n81eq : catRows 10140 (row 15 26 26 P) 81 6205 = block6205n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6286n82 := eval% (catRows 10140 (row 15 26 26 P) 82 6286)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6286n82eq : catRows 10140 (row 15 26 26 P) 82 6286 = block6286n82 := by decide +kernel
def block6205n163 := block6205n81 + (block6286n82 <<< 821340)
theorem block6205n163eq : catRows 10140 (row 15 26 26 P) 163 6205 = block6205n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 6205 block6205n81 block6286n82 block6205n81eq block6286n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6368n82 := eval% (catRows 10140 (row 15 26 26 P) 82 6368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6368n82eq : catRows 10140 (row 15 26 26 P) 82 6368 = block6368n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6450n82 := eval% (catRows 10140 (row 15 26 26 P) 82 6450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6450n82eq : catRows 10140 (row 15 26 26 P) 82 6450 = block6450n82 := by decide +kernel
def block6368n164 := block6368n82 + (block6450n82 <<< 831480)
theorem block6368n164eq : catRows 10140 (row 15 26 26 P) 164 6368 = block6368n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 6368 block6368n82 block6450n82 block6368n82eq block6450n82eq
def block6205n327 := block6205n163 + (block6368n164 <<< 1652820)
theorem block6205n327eq : catRows 10140 (row 15 26 26 P) 327 6205 = block6205n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 6205 block6205n163 block6368n164 block6205n163eq block6368n164eq
def block5879n653 := block5879n326 + (block6205n327 <<< 3305640)
theorem block5879n653eq : catRows 10140 (row 15 26 26 P) 653 5879 = block5879n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 5879 block5879n326 block6205n327 block5879n326eq block6205n327eq
def block5226n1306 := block5226n653 + (block5879n653 <<< 6621420)
theorem block5226n1306eq : catRows 10140 (row 15 26 26 P) 1306 5226 = block5226n1306 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 653 5226 block5226n653 block5879n653 block5226n653eq block5879n653eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6532n81 := eval% (catRows 10140 (row 15 26 26 P) 81 6532)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6532n81eq : catRows 10140 (row 15 26 26 P) 81 6532 = block6532n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6613n82 := eval% (catRows 10140 (row 15 26 26 P) 82 6613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6613n82eq : catRows 10140 (row 15 26 26 P) 82 6613 = block6613n82 := by decide +kernel
def block6532n163 := block6532n81 + (block6613n82 <<< 821340)
theorem block6532n163eq : catRows 10140 (row 15 26 26 P) 163 6532 = block6532n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 6532 block6532n81 block6613n82 block6532n81eq block6613n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6695n81 := eval% (catRows 10140 (row 15 26 26 P) 81 6695)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6695n81eq : catRows 10140 (row 15 26 26 P) 81 6695 = block6695n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6776n82 := eval% (catRows 10140 (row 15 26 26 P) 82 6776)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6776n82eq : catRows 10140 (row 15 26 26 P) 82 6776 = block6776n82 := by decide +kernel
def block6695n163 := block6695n81 + (block6776n82 <<< 821340)
theorem block6695n163eq : catRows 10140 (row 15 26 26 P) 163 6695 = block6695n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 6695 block6695n81 block6776n82 block6695n81eq block6776n82eq
def block6532n326 := block6532n163 + (block6695n163 <<< 1652820)
theorem block6532n326eq : catRows 10140 (row 15 26 26 P) 326 6532 = block6532n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 6532 block6532n163 block6695n163 block6532n163eq block6695n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6858n81 := eval% (catRows 10140 (row 15 26 26 P) 81 6858)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6858n81eq : catRows 10140 (row 15 26 26 P) 81 6858 = block6858n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6939n82 := eval% (catRows 10140 (row 15 26 26 P) 82 6939)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6939n82eq : catRows 10140 (row 15 26 26 P) 82 6939 = block6939n82 := by decide +kernel
def block6858n163 := block6858n81 + (block6939n82 <<< 821340)
theorem block6858n163eq : catRows 10140 (row 15 26 26 P) 163 6858 = block6858n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 6858 block6858n81 block6939n82 block6858n81eq block6939n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7021n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7021)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7021n82eq : catRows 10140 (row 15 26 26 P) 82 7021 = block7021n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7103n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7103n82eq : catRows 10140 (row 15 26 26 P) 82 7103 = block7103n82 := by decide +kernel
def block7021n164 := block7021n82 + (block7103n82 <<< 831480)
theorem block7021n164eq : catRows 10140 (row 15 26 26 P) 164 7021 = block7021n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 7021 block7021n82 block7103n82 block7021n82eq block7103n82eq
def block6858n327 := block6858n163 + (block7021n164 <<< 1652820)
theorem block6858n327eq : catRows 10140 (row 15 26 26 P) 327 6858 = block6858n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 6858 block6858n163 block7021n164 block6858n163eq block7021n164eq
def block6532n653 := block6532n326 + (block6858n327 <<< 3305640)
theorem block6532n653eq : catRows 10140 (row 15 26 26 P) 653 6532 = block6532n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 6532 block6532n326 block6858n327 block6532n326eq block6858n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7185n81 := eval% (catRows 10140 (row 15 26 26 P) 81 7185)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7185n81eq : catRows 10140 (row 15 26 26 P) 81 7185 = block7185n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7266n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7266)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7266n82eq : catRows 10140 (row 15 26 26 P) 82 7266 = block7266n82 := by decide +kernel
def block7185n163 := block7185n81 + (block7266n82 <<< 821340)
theorem block7185n163eq : catRows 10140 (row 15 26 26 P) 163 7185 = block7185n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 7185 block7185n81 block7266n82 block7185n81eq block7266n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7348n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7348)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7348n82eq : catRows 10140 (row 15 26 26 P) 82 7348 = block7348n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7430n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7430)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7430n82eq : catRows 10140 (row 15 26 26 P) 82 7430 = block7430n82 := by decide +kernel
def block7348n164 := block7348n82 + (block7430n82 <<< 831480)
theorem block7348n164eq : catRows 10140 (row 15 26 26 P) 164 7348 = block7348n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 7348 block7348n82 block7430n82 block7348n82eq block7430n82eq
def block7185n327 := block7185n163 + (block7348n164 <<< 1652820)
theorem block7185n327eq : catRows 10140 (row 15 26 26 P) 327 7185 = block7185n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 7185 block7185n163 block7348n164 block7185n163eq block7348n164eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7512n81 := eval% (catRows 10140 (row 15 26 26 P) 81 7512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7512n81eq : catRows 10140 (row 15 26 26 P) 81 7512 = block7512n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7593n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7593)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7593n82eq : catRows 10140 (row 15 26 26 P) 82 7593 = block7593n82 := by decide +kernel
def block7512n163 := block7512n81 + (block7593n82 <<< 821340)
theorem block7512n163eq : catRows 10140 (row 15 26 26 P) 163 7512 = block7512n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 7512 block7512n81 block7593n82 block7512n81eq block7593n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7675n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7675)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7675n82eq : catRows 10140 (row 15 26 26 P) 82 7675 = block7675n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7757n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7757)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7757n82eq : catRows 10140 (row 15 26 26 P) 82 7757 = block7757n82 := by decide +kernel
def block7675n164 := block7675n82 + (block7757n82 <<< 831480)
theorem block7675n164eq : catRows 10140 (row 15 26 26 P) 164 7675 = block7675n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 7675 block7675n82 block7757n82 block7675n82eq block7757n82eq
def block7512n327 := block7512n163 + (block7675n164 <<< 1652820)
theorem block7512n327eq : catRows 10140 (row 15 26 26 P) 327 7512 = block7512n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 7512 block7512n163 block7675n164 block7512n163eq block7675n164eq
def block7185n654 := block7185n327 + (block7512n327 <<< 3315780)
theorem block7185n654eq : catRows 10140 (row 15 26 26 P) 654 7185 = block7185n654 :=
  PivotSteps.join 10140 (row 15 26 26 P) 327 327 7185 block7185n327 block7512n327 block7185n327eq block7512n327eq
def block6532n1307 := block6532n653 + (block7185n654 <<< 6621420)
theorem block6532n1307eq : catRows 10140 (row 15 26 26 P) 1307 6532 = block6532n1307 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 654 6532 block6532n653 block7185n654 block6532n653eq block7185n654eq
def block5226n2613 := block5226n1306 + (block6532n1307 <<< 13242840)
theorem block5226n2613eq : catRows 10140 (row 15 26 26 P) 2613 5226 = block5226n2613 :=
  PivotSteps.join 10140 (row 15 26 26 P) 1306 1307 5226 block5226n1306 block6532n1307 block5226n1306eq block6532n1307eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7839n81 := eval% (catRows 10140 (row 15 26 26 P) 81 7839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7839n81eq : catRows 10140 (row 15 26 26 P) 81 7839 = block7839n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7920n82 := eval% (catRows 10140 (row 15 26 26 P) 82 7920)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7920n82eq : catRows 10140 (row 15 26 26 P) 82 7920 = block7920n82 := by decide +kernel
def block7839n163 := block7839n81 + (block7920n82 <<< 821340)
theorem block7839n163eq : catRows 10140 (row 15 26 26 P) 163 7839 = block7839n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 7839 block7839n81 block7920n82 block7839n81eq block7920n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8002n81 := eval% (catRows 10140 (row 15 26 26 P) 81 8002)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8002n81eq : catRows 10140 (row 15 26 26 P) 81 8002 = block8002n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8083n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8083)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8083n82eq : catRows 10140 (row 15 26 26 P) 82 8083 = block8083n82 := by decide +kernel
def block8002n163 := block8002n81 + (block8083n82 <<< 821340)
theorem block8002n163eq : catRows 10140 (row 15 26 26 P) 163 8002 = block8002n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 8002 block8002n81 block8083n82 block8002n81eq block8083n82eq
def block7839n326 := block7839n163 + (block8002n163 <<< 1652820)
theorem block7839n326eq : catRows 10140 (row 15 26 26 P) 326 7839 = block7839n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 7839 block7839n163 block8002n163 block7839n163eq block8002n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8165n81 := eval% (catRows 10140 (row 15 26 26 P) 81 8165)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8165n81eq : catRows 10140 (row 15 26 26 P) 81 8165 = block8165n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8246n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8246)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8246n82eq : catRows 10140 (row 15 26 26 P) 82 8246 = block8246n82 := by decide +kernel
def block8165n163 := block8165n81 + (block8246n82 <<< 821340)
theorem block8165n163eq : catRows 10140 (row 15 26 26 P) 163 8165 = block8165n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 8165 block8165n81 block8246n82 block8165n81eq block8246n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8328n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8328)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8328n82eq : catRows 10140 (row 15 26 26 P) 82 8328 = block8328n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8410n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8410)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8410n82eq : catRows 10140 (row 15 26 26 P) 82 8410 = block8410n82 := by decide +kernel
def block8328n164 := block8328n82 + (block8410n82 <<< 831480)
theorem block8328n164eq : catRows 10140 (row 15 26 26 P) 164 8328 = block8328n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 8328 block8328n82 block8410n82 block8328n82eq block8410n82eq
def block8165n327 := block8165n163 + (block8328n164 <<< 1652820)
theorem block8165n327eq : catRows 10140 (row 15 26 26 P) 327 8165 = block8165n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 8165 block8165n163 block8328n164 block8165n163eq block8328n164eq
def block7839n653 := block7839n326 + (block8165n327 <<< 3305640)
theorem block7839n653eq : catRows 10140 (row 15 26 26 P) 653 7839 = block7839n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 7839 block7839n326 block8165n327 block7839n326eq block8165n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8492n81 := eval% (catRows 10140 (row 15 26 26 P) 81 8492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8492n81eq : catRows 10140 (row 15 26 26 P) 81 8492 = block8492n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8573n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8573)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8573n82eq : catRows 10140 (row 15 26 26 P) 82 8573 = block8573n82 := by decide +kernel
def block8492n163 := block8492n81 + (block8573n82 <<< 821340)
theorem block8492n163eq : catRows 10140 (row 15 26 26 P) 163 8492 = block8492n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 8492 block8492n81 block8573n82 block8492n81eq block8573n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8655n81 := eval% (catRows 10140 (row 15 26 26 P) 81 8655)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8655n81eq : catRows 10140 (row 15 26 26 P) 81 8655 = block8655n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8736n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8736)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8736n82eq : catRows 10140 (row 15 26 26 P) 82 8736 = block8736n82 := by decide +kernel
def block8655n163 := block8655n81 + (block8736n82 <<< 821340)
theorem block8655n163eq : catRows 10140 (row 15 26 26 P) 163 8655 = block8655n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 8655 block8655n81 block8736n82 block8655n81eq block8736n82eq
def block8492n326 := block8492n163 + (block8655n163 <<< 1652820)
theorem block8492n326eq : catRows 10140 (row 15 26 26 P) 326 8492 = block8492n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 8492 block8492n163 block8655n163 block8492n163eq block8655n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8818n81 := eval% (catRows 10140 (row 15 26 26 P) 81 8818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8818n81eq : catRows 10140 (row 15 26 26 P) 81 8818 = block8818n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8899n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8899)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8899n82eq : catRows 10140 (row 15 26 26 P) 82 8899 = block8899n82 := by decide +kernel
def block8818n163 := block8818n81 + (block8899n82 <<< 821340)
theorem block8818n163eq : catRows 10140 (row 15 26 26 P) 163 8818 = block8818n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 8818 block8818n81 block8899n82 block8818n81eq block8899n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8981n82 := eval% (catRows 10140 (row 15 26 26 P) 82 8981)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8981n82eq : catRows 10140 (row 15 26 26 P) 82 8981 = block8981n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9063n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9063)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9063n82eq : catRows 10140 (row 15 26 26 P) 82 9063 = block9063n82 := by decide +kernel
def block8981n164 := block8981n82 + (block9063n82 <<< 831480)
theorem block8981n164eq : catRows 10140 (row 15 26 26 P) 164 8981 = block8981n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 8981 block8981n82 block9063n82 block8981n82eq block9063n82eq
def block8818n327 := block8818n163 + (block8981n164 <<< 1652820)
theorem block8818n327eq : catRows 10140 (row 15 26 26 P) 327 8818 = block8818n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 8818 block8818n163 block8981n164 block8818n163eq block8981n164eq
def block8492n653 := block8492n326 + (block8818n327 <<< 3305640)
theorem block8492n653eq : catRows 10140 (row 15 26 26 P) 653 8492 = block8492n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 8492 block8492n326 block8818n327 block8492n326eq block8818n327eq
def block7839n1306 := block7839n653 + (block8492n653 <<< 6621420)
theorem block7839n1306eq : catRows 10140 (row 15 26 26 P) 1306 7839 = block7839n1306 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 653 7839 block7839n653 block8492n653 block7839n653eq block8492n653eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9145n81 := eval% (catRows 10140 (row 15 26 26 P) 81 9145)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9145n81eq : catRows 10140 (row 15 26 26 P) 81 9145 = block9145n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9226n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9226n82eq : catRows 10140 (row 15 26 26 P) 82 9226 = block9226n82 := by decide +kernel
def block9145n163 := block9145n81 + (block9226n82 <<< 821340)
theorem block9145n163eq : catRows 10140 (row 15 26 26 P) 163 9145 = block9145n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 9145 block9145n81 block9226n82 block9145n81eq block9226n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9308n81 := eval% (catRows 10140 (row 15 26 26 P) 81 9308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9308n81eq : catRows 10140 (row 15 26 26 P) 81 9308 = block9308n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9389n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9389)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9389n82eq : catRows 10140 (row 15 26 26 P) 82 9389 = block9389n82 := by decide +kernel
def block9308n163 := block9308n81 + (block9389n82 <<< 821340)
theorem block9308n163eq : catRows 10140 (row 15 26 26 P) 163 9308 = block9308n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 9308 block9308n81 block9389n82 block9308n81eq block9389n82eq
def block9145n326 := block9145n163 + (block9308n163 <<< 1652820)
theorem block9145n326eq : catRows 10140 (row 15 26 26 P) 326 9145 = block9145n326 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 163 9145 block9145n163 block9308n163 block9145n163eq block9308n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9471n81 := eval% (catRows 10140 (row 15 26 26 P) 81 9471)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9471n81eq : catRows 10140 (row 15 26 26 P) 81 9471 = block9471n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9552n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9552)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9552n82eq : catRows 10140 (row 15 26 26 P) 82 9552 = block9552n82 := by decide +kernel
def block9471n163 := block9471n81 + (block9552n82 <<< 821340)
theorem block9471n163eq : catRows 10140 (row 15 26 26 P) 163 9471 = block9471n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 9471 block9471n81 block9552n82 block9471n81eq block9552n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9634n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9634n82eq : catRows 10140 (row 15 26 26 P) 82 9634 = block9634n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9716n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9716)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9716n82eq : catRows 10140 (row 15 26 26 P) 82 9716 = block9716n82 := by decide +kernel
def block9634n164 := block9634n82 + (block9716n82 <<< 831480)
theorem block9634n164eq : catRows 10140 (row 15 26 26 P) 164 9634 = block9634n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 9634 block9634n82 block9716n82 block9634n82eq block9716n82eq
def block9471n327 := block9471n163 + (block9634n164 <<< 1652820)
theorem block9471n327eq : catRows 10140 (row 15 26 26 P) 327 9471 = block9471n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 9471 block9471n163 block9634n164 block9471n163eq block9634n164eq
def block9145n653 := block9145n326 + (block9471n327 <<< 3305640)
theorem block9145n653eq : catRows 10140 (row 15 26 26 P) 653 9145 = block9145n653 :=
  PivotSteps.join 10140 (row 15 26 26 P) 326 327 9145 block9145n326 block9471n327 block9145n326eq block9471n327eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9798n81 := eval% (catRows 10140 (row 15 26 26 P) 81 9798)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9798n81eq : catRows 10140 (row 15 26 26 P) 81 9798 = block9798n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9879n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9879)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9879n82eq : catRows 10140 (row 15 26 26 P) 82 9879 = block9879n82 := by decide +kernel
def block9798n163 := block9798n81 + (block9879n82 <<< 821340)
theorem block9798n163eq : catRows 10140 (row 15 26 26 P) 163 9798 = block9798n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 9798 block9798n81 block9879n82 block9798n81eq block9879n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9961n82 := eval% (catRows 10140 (row 15 26 26 P) 82 9961)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9961n82eq : catRows 10140 (row 15 26 26 P) 82 9961 = block9961n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10043n82 := eval% (catRows 10140 (row 15 26 26 P) 82 10043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10043n82eq : catRows 10140 (row 15 26 26 P) 82 10043 = block10043n82 := by decide +kernel
def block9961n164 := block9961n82 + (block10043n82 <<< 831480)
theorem block9961n164eq : catRows 10140 (row 15 26 26 P) 164 9961 = block9961n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 9961 block9961n82 block10043n82 block9961n82eq block10043n82eq
def block9798n327 := block9798n163 + (block9961n164 <<< 1652820)
theorem block9798n327eq : catRows 10140 (row 15 26 26 P) 327 9798 = block9798n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 9798 block9798n163 block9961n164 block9798n163eq block9961n164eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10125n81 := eval% (catRows 10140 (row 15 26 26 P) 81 10125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10125n81eq : catRows 10140 (row 15 26 26 P) 81 10125 = block10125n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10206n82 := eval% (catRows 10140 (row 15 26 26 P) 82 10206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10206n82eq : catRows 10140 (row 15 26 26 P) 82 10206 = block10206n82 := by decide +kernel
def block10125n163 := block10125n81 + (block10206n82 <<< 821340)
theorem block10125n163eq : catRows 10140 (row 15 26 26 P) 163 10125 = block10125n163 :=
  PivotSteps.join 10140 (row 15 26 26 P) 81 82 10125 block10125n81 block10206n82 block10125n81eq block10206n82eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10288n82 := eval% (catRows 10140 (row 15 26 26 P) 82 10288)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10288n82eq : catRows 10140 (row 15 26 26 P) 82 10288 = block10288n82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10370n82 := eval% (catRows 10140 (row 15 26 26 P) 82 10370)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10370n82eq : catRows 10140 (row 15 26 26 P) 82 10370 = block10370n82 := by decide +kernel
def block10288n164 := block10288n82 + (block10370n82 <<< 831480)
theorem block10288n164eq : catRows 10140 (row 15 26 26 P) 164 10288 = block10288n164 :=
  PivotSteps.join 10140 (row 15 26 26 P) 82 82 10288 block10288n82 block10370n82 block10288n82eq block10370n82eq
def block10125n327 := block10125n163 + (block10288n164 <<< 1652820)
theorem block10125n327eq : catRows 10140 (row 15 26 26 P) 327 10125 = block10125n327 :=
  PivotSteps.join 10140 (row 15 26 26 P) 163 164 10125 block10125n163 block10288n164 block10125n163eq block10288n164eq
def block9798n654 := block9798n327 + (block10125n327 <<< 3315780)
theorem block9798n654eq : catRows 10140 (row 15 26 26 P) 654 9798 = block9798n654 :=
  PivotSteps.join 10140 (row 15 26 26 P) 327 327 9798 block9798n327 block10125n327 block9798n327eq block10125n327eq
def block9145n1307 := block9145n653 + (block9798n654 <<< 6621420)
theorem block9145n1307eq : catRows 10140 (row 15 26 26 P) 1307 9145 = block9145n1307 :=
  PivotSteps.join 10140 (row 15 26 26 P) 653 654 9145 block9145n653 block9798n654 block9145n653eq block9798n654eq
def block7839n2613 := block7839n1306 + (block9145n1307 <<< 13242840)
theorem block7839n2613eq : catRows 10140 (row 15 26 26 P) 2613 7839 = block7839n2613 :=
  PivotSteps.join 10140 (row 15 26 26 P) 1306 1307 7839 block7839n1306 block9145n1307 block7839n1306eq block9145n1307eq
def block5226n5226 := block5226n2613 + (block7839n2613 <<< 26495820)
theorem block5226n5226eq : catRows 10140 (row 15 26 26 P) 5226 5226 = block5226n5226 :=
  PivotSteps.join 10140 (row 15 26 26 P) 2613 2613 5226 block5226n2613 block7839n2613 block5226n2613eq block7839n2613eq
def block0n10452 := block0n5226 + (block5226n5226 <<< 52991640)
theorem block0n10452eq : catRows 10140 (row 15 26 26 P) 10452 0 = block0n10452 :=
  PivotSteps.join 10140 (row 15 26 26 P) 5226 5226 0 block0n5226 block5226n5226 block0n5226eq block5226n5226eq
def initialWord := block0n10452
theorem initialEq : catRows 10140 (row 15 26 26 P) 10452 0 = initialWord := block0n10452eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 10140 mask 11 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 10140 mask 11 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 10140 mask 11 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 10140 mask 11 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 10140 mask 11 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 10140 mask 11 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 10140 mask 11 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 10140 mask 11 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 10140 mask 11 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 10140 mask 11 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 10140 mask 11 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 10140 mask 11 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 10140 mask 11 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 10140 mask 11 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 10140 mask 11 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 10140 mask 11 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 10140 mask 11 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 10140 mask 11 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 10140 mask 11 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 10140 mask 11 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 10140 mask 11 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 10140 mask 11 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 10140 mask 11 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 10140 mask 11 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 10140 mask 11 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 10140 mask 11 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 10140 mask 11 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 10140 mask 11 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 10140 mask 11 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 10140 mask 11 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 10140 mask 11 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 10140 mask 11 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 10140 mask 11 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 10140 mask 11 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 10140 mask 11 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 10140 mask 11 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 10140 mask 11 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 10140 mask 11 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 10140 mask 11 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 10140 mask 11 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 10140 mask 11 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 10140 mask 11 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 10140 mask 11 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 10140 mask 11 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 10140 mask 11 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 10140 mask 11 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 10140 mask 11 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 10140 mask 11 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 10140 mask 11 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 10140 mask 11 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 10140 mask 11 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 10140 mask 11 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 10140 mask 11 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 10140 mask 11 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 10140 mask 11 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 10140 mask 11 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 10140 mask 11 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 10140 mask 11 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 10140 mask 12 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 10140 mask 12 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 10140 mask 12 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 10140 mask 12 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 10140 mask 12 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 10140 mask 12 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 10140 mask 12 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 10140 mask 12 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 10140 mask 12 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 10140 mask 12 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 10140 mask 12 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 10140 mask 12 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 10140 mask 12 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 10140 mask 12 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 10140 mask 12 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 10140 mask 12 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 10140 mask 12 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 10140 mask 12 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 10140 mask 12 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 10140 mask 12 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 10140 mask 12 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 10140 mask 12 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 10140 mask 12 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 10140 mask 12 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 10140 mask 12 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 10140 mask 12 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 10140 mask 12 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 10140 mask 12 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 10140 mask 12 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 10140 mask 12 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 10140 mask 12 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 10140 mask 12 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 10140 mask 12 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 10140 mask 12 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 10140 mask 12 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 10140 mask 12 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 10140 mask 12 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 10140 mask 12 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 10140 mask 12 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 10140 mask 12 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 10140 mask 12 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 10140 mask 12 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 10140 mask 12 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 10140 mask 12 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 10140 mask 12 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 10140 mask 12 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 10140 mask 12 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 10140 mask 12 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 10140 mask 12 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 10140 mask 12 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 10140 mask 12 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 10140 mask 12 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 10140 mask 12 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 10140 mask 12 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 10140 mask 12 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 10140 mask 12 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 10140 mask 12 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 10140 mask 12 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 10140 mask 12 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 10140 mask 12 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 10140 mask 12 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 10140 mask 12 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 10140 mask 12 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 10140 mask 12 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 10140 mask 12 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 10140 mask 12 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 10140 mask 12 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 10140 mask 12 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 10140 mask 12 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 10140 mask 12 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 10140 mask 12 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 10140 mask 12 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 10140 mask 12 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 10140 mask 12 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 10140 mask 12 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 10140 mask 12 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 10140 mask 12 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 10140 mask 12 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 10140 mask 12 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 10140 mask 12 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 10140 mask 12 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 10140 mask 12 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 10140 mask 12 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 10140 mask 12 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 10140 mask 12 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 10140 mask 12 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 10140 mask 12 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 10140 mask 12 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 10140 mask 12 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 10140 mask 12 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 10140 mask 12 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 10140 mask 12 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 10140 mask 12 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 10140 mask 12 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 10140 mask 12 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 10140 mask 12 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 10140 mask 12 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 10140 mask 12 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 10140 mask 12 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 10140 mask 12 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 10140 mask 12 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 10140 mask 12 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 10140 mask 12 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 10140 mask 12 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 10140 mask 12 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 10140 mask 12 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 10140 mask 12 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 10140 mask 12 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 10140 mask 12 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 10140 mask 12 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 10140 mask 12 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 10140 mask 12 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 10140 mask 12 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 10140 mask 12 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 10140 mask 12 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 10140 mask 12 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 10140 mask 12 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 10140 mask 12 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 10140 mask 12 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 10140 mask 12 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 10140 mask 12 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 10140 mask 12 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 10140 mask 12 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 10140 mask 12 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 10140 mask 12 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 10140 mask 12 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 10140 mask 12 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 10140 mask 12 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 10140 mask 12 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 10140 mask 12 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 10140 mask 13 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 10140 mask 13 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 10140 mask 13 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 10140 mask 13 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 10140 mask 13 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 10140 mask 13 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 10140 mask 13 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 10140 mask 13 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 10140 mask 13 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 10140 mask 13 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 10140 mask 13 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 10140 mask 13 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 10140 mask 13 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 10140 mask 13 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 10140 mask 13 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 10140 mask 13 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 10140 mask 13 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 10140 mask 13 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 10140 mask 13 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 10140 mask 13 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 10140 mask 13 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 10140 mask 13 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 10140 mask 13 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 10140 mask 13 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 10140 mask 13 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 10140 mask 13 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 10140 mask 13 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 10140 mask 13 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 10140 mask 13 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 10140 mask 13 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 10140 mask 13 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 10140 mask 13 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 10140 mask 13 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 10140 mask 13 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 10140 mask 13 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 10140 mask 13 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 10140 mask 13 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 10140 mask 13 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 10140 mask 13 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 10140 mask 13 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 10140 mask 13 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 10140 mask 13 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 10140 mask 13 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 10140 mask 13 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 10140 mask 13 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 10140 mask 13 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 10140 mask 13 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 10140 mask 13 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 10140 mask 13 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 10140 mask 13 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 10140 mask 13 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 10140 mask 13 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 10140 mask 13 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 10140 mask 13 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 10140 mask 13 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 10140 mask 13 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 10140 mask 13 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 10140 mask 13 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 10140 mask 13 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 10140 mask 13 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 10140 mask 13 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 10140 mask 13 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 10140 mask 13 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 10140 mask 13 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 10140 mask 13 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 10140 mask 13 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 10140 mask 13 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 10140 mask 13 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 10140 mask 13 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 10140 mask 13 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 10140 mask 13 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 10140 mask 13 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 10140 mask 13 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 10140 mask 13 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 10140 mask 13 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 10140 mask 13 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 10140 mask 13 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 10140 mask 13 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 10140 mask 13 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 10140 mask 13 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 10140 mask 13 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 10140 mask 13 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 10140 mask 13 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 10140 mask 13 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 10140 mask 13 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 10140 mask 13 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 10140 mask 13 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 10140 mask 13 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 10140 mask 13 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 10140 mask 13 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 10140 mask 13 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 10140 mask 13 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 10140 mask 13 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 10140 mask 13 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 10140 mask 13 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 10140 mask 13 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 10140 mask 13 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 10140 mask 13 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 10140 mask 13 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 10140 mask 13 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 10140 mask 13 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 10140 mask 13 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 10140 mask 14 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 10140 mask 14 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 10140 mask 14 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 10140 mask 14 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 10140 mask 14 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 10140 mask 14 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 10140 mask 14 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 10140 mask 14 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 10140 mask 14 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 10140 mask 14 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 10140 mask 14 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 10140 mask 14 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 10140 mask 14 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 10140 mask 14 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 10140 mask 14 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 10140 mask 14 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 10140 mask 14 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 10140 mask 14 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 10140 mask 14 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 10140 mask 14 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 10140 mask 14 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 10140 mask 14 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 10140 mask 14 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 10140 mask 14 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 10140 mask 14 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 10140 mask 14 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 10140 mask 14 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 10140 mask 14 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 10140 mask 14 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 10140 mask 14 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 10140 mask 14 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 10140 mask 14 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 10140 mask 14 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 10140 mask 14 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 10140 mask 14 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 10140 mask 14 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 10140 mask 14 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 10140 mask 14 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 10140 mask 14 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 10140 mask 14 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 10140 mask 14 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 10140 mask 14 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 10140 mask 14 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 10140 mask 14 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 10140 mask 14 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 10140 mask 14 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 10140 mask 14 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 10140 mask 14 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 10140 mask 14 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 10140 mask 14 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 10140 mask 14 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 10140 mask 14 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 10140 mask 14 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 10140 mask 14 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 10140 mask 14 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 10140 mask 14 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 10140 mask 14 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 10140 mask 14 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 10140 mask 14 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 10140 mask 14 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 10140 mask 14 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 10140 mask 14 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 10140 mask 14 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 10140 mask 14 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 10140 mask 14 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 10140 mask 14 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 10140 mask 14 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 10140 mask 14 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 10140 mask 14 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 10140 mask 14 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 10140 mask 14 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 10140 mask 14 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 10140 mask 14 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 10140 mask 14 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 10140 mask 14 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 10140 mask 14 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 10140 mask 14 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 10140 mask 14 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 10140 mask 14 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 10140 mask 14 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 10140 mask 14 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 10140 mask 14 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 10140 mask 14 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 10140 mask 14 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 10140 mask 15 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 10140 mask 15 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 10140 mask 15 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 10140 mask 15 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 10140 mask 15 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 10140 mask 15 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 10140 mask 15 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 10140 mask 15 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 10140 mask 15 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 10140 mask 15 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 10140 mask 15 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 10140 mask 15 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 10140 mask 15 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 10140 mask 15 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 10140 mask 15 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 10140 mask 15 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 10140 mask 15 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 10140 mask 15 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 10140 mask 15 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 10140 mask 15 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 10140 mask 15 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 10140 mask 15 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 10140 mask 15 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 10140 mask 15 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 10140 mask 15 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 10140 mask 15 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 10140 mask 15 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 10140 mask 15 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 10140 mask 15 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 10140 mask 15 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 10140 mask 15 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 10140 mask 15 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 10140 mask 15 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 10140 mask 15 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 10140 mask 15 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 10140 mask 15 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 10140 mask 15 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 10140 mask 15 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 10140 mask 15 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 10140 mask 15 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 10140 mask 15 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 10140 mask 15 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 10140 mask 15 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 10140 mask 15 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 10140 mask 15 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 10140 mask 15 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 10140 mask 15 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 10140 mask 15 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 10140 mask 15 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 10140 mask 15 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 10140 mask 15 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 10140 mask 15 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 10140 mask 15 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 10140 mask 15 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 10140 mask 15 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 10140 mask 15 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 10140 mask 15 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 10140 mask 15 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 10140 mask 15 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 10140 mask 15 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 10140 mask 15 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 10140 mask 15 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 10140 mask 15 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 10140 mask 15 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 10140 mask 15 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 10140 mask 15 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 10140 mask 15 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 10140 mask 15 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 10140 mask 16 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 10140 mask 16 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 10140 mask 16 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 10140 mask 16 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 10140 mask 16 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 10140 mask 16 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 10140 mask 16 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 10140 mask 16 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 10140 mask 16 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 10140 mask 16 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 10140 mask 16 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 10140 mask 16 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 10140 mask 16 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 10140 mask 16 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 10140 mask 16 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 10140 mask 16 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 10140 mask 16 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 10140 mask 16 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 10140 mask 16 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 10140 mask 16 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 10140 mask 16 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 10140 mask 16 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 10140 mask 16 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 10140 mask 16 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 10140 mask 16 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 10140 mask 16 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 10140 mask 16 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 10140 mask 16 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 10140 mask 16 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 10140 mask 16 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 10140 mask 16 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 10140 mask 16 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 10140 mask 16 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 10140 mask 16 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 10140 mask 16 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 10140 mask 16 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 10140 mask 16 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 10140 mask 16 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 10140 mask 16 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 10140 mask 16 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 10140 mask 16 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 10140 mask 16 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 10140 mask 16 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 10140 mask 16 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 10140 mask 16 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 10140 mask 16 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 10140 mask 16 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 10140 mask 16 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 10140 mask 16 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 10140 mask 16 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 10140 mask 16 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 10140 mask 16 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 10140 mask 16 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 10140 mask 16 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 10140 mask 16 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 10140 mask 16 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 10140 mask 17 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 10140 mask 17 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 10140 mask 17 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 10140 mask 17 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 10140 mask 17 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 10140 mask 17 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 10140 mask 17 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 10140 mask 17 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 10140 mask 17 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 10140 mask 17 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 10140 mask 17 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 10140 mask 17 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 10140 mask 17 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 10140 mask 17 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 10140 mask 17 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 10140 mask 17 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 10140 mask 17 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 10140 mask 17 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 10140 mask 17 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 10140 mask 17 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 10140 mask 17 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 10140 mask 17 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 10140 mask 17 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 10140 mask 17 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 10140 mask 17 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 10140 mask 17 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 10140 mask 17 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 10140 mask 17 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 10140 mask 17 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 10140 mask 17 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 10140 mask 17 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 10140 mask 17 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 10140 mask 17 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 10140 mask 17 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 10140 mask 17 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 10140 mask 17 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 10140 mask 17 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 10140 mask 17 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 10140 mask 17 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 10140 mask 17 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 10140 mask 17 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 10140 mask 17 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 10140 mask 17 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 10140 mask 17 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 10140 mask 17 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 10140 mask 17 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 10140 mask 18 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 10140 mask 18 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 10140 mask 18 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 10140 mask 18 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 10140 mask 18 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 10140 mask 18 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 10140 mask 18 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 10140 mask 18 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 10140 mask 18 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 10140 mask 18 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 10140 mask 18 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 10140 mask 18 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 10140 mask 18 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 10140 mask 18 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 10140 mask 18 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 10140 mask 18 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 10140 mask 18 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 10140 mask 18 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 10140 mask 18 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 10140 mask 18 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 10140 mask 18 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 10140 mask 18 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 10140 mask 18 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 10140 mask 18 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 10140 mask 18 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 10140 mask 18 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 10140 mask 18 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 10140 mask 18 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 10140 mask 18 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 10140 mask 18 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 10140 mask 18 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 10140 mask 18 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 10140 mask 18 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 10140 mask 18 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 10140 mask 18 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 10140 mask 18 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 10140 mask 18 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 10140 mask 18 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 10140 mask 18 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 10140 mask 18 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 10140 mask 19 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 10140 mask 19 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 10140 mask 19 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 10140 mask 19 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 10140 mask 19 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 10140 mask 19 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 10140 mask 19 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 10140 mask 19 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 10140 mask 19 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 10140 mask 19 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 10140 mask 19 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 10140 mask 19 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 10140 mask 19 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 10140 mask 19 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 10140 mask 19 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 10140 mask 19 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 10140 mask 19 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 10140 mask 19 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 10140 mask 19 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 10140 mask 19 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 10140 mask 19 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 10140 mask 19 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 10140 mask 19 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 10140 mask 19 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 10140 mask 19 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 10140 mask 19 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 10140 mask 19 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 10140 mask 19 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 10140 mask 19 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 10140 mask 19 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 10140 mask 19 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 10140 mask 19 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 10140 mask 19 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 10140 mask 19 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 10140 mask 20 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 10140 mask 20 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 10140 mask 20 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 10140 mask 20 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 10140 mask 20 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 10140 mask 20 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 10140 mask 20 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 10140 mask 20 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 10140 mask 20 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 10140 mask 20 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 10140 mask 20 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 10140 mask 20 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 10140 mask 20 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 10140 mask 20 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 10140 mask 20 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 10140 mask 20 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 10140 mask 20 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 10140 mask 20 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 10140 mask 20 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 10140 mask 20 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 10140 mask 20 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 10140 mask 20 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 10140 mask 20 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 10140 mask 20 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 10140 mask 20 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 10140 mask 20 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 10140 mask 20 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 10140 mask 20 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 10140 mask 21 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 10140 mask 21 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 10140 mask 21 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 10140 mask 21 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 10140 mask 21 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 10140 mask 21 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 10140 mask 21 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 10140 mask 21 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 10140 mask 21 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 10140 mask 21 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 10140 mask 21 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 10140 mask 21 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 10140 mask 21 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 10140 mask 21 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 10140 mask 21 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 10140 mask 21 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 10140 mask 21 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 10140 mask 21 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 10140 mask 21 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 10140 mask 21 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 10140 mask 21 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 10140 mask 21 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 10140 mask 21 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 10140 mask 21 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 10140 mask 21 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 10140 mask 21 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 10140 mask 22 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 10140 mask 22 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 10140 mask 22 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 10140 mask 22 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 10140 mask 22 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 10140 mask 22 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 10140 mask 22 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 10140 mask 22 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 10140 mask 22 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 10140 mask 22 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 10140 mask 22 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 10140 mask 22 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 10140 mask 22 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 10140 mask 22 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 10140 mask 22 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 10140 mask 22 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 10140 mask 22 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 10140 mask 22 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 10140 mask 22 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 10140 mask 22 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 10140 mask 22 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 10140 mask 22 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 10140 mask 23 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 10140 mask 23 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 10140 mask 23 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 10140 mask 23 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 10140 mask 23 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 10140 mask 23 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 10140 mask 23 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 10140 mask 23 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 10140 mask 23 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 10140 mask 23 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 10140 mask 23 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 10140 mask 23 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 10140 mask 23 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 10140 mask 23 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 10140 mask 23 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 10140 mask 23 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 10140 mask 23 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 10140 mask 23 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 10140 mask 24 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 10140 mask 24 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 10140 mask 24 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 10140 mask 24 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 10140 mask 24 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 10140 mask 24 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 10140 mask 24 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 10140 mask 24 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 10140 mask 24 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 10140 mask 24 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 10140 mask 24 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 10140 mask 24 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 10140 mask 24 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 10140 mask 24 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 10140 mask 24 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 10140 mask 24 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 10140 mask 24 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 10140 mask 24 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 10140 mask 25 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 10140 mask 25 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 10140 mask 25 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 10140 mask 25 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 10140 mask 25 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 10140 mask 25 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 10140 mask 25 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 10140 mask 25 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 10140 mask 25 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 10140 mask 25 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 10140 mask 25 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 10140 mask 25 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 10140 mask 25 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 10140 mask 25 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 10140 mask 26 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 10140 mask 26 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 10140 mask 26 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 10140 mask 26 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 10140 mask 26 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 10140 mask 26 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 10140 mask 26 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 10140 mask 26 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 10140 mask 26 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 10140 mask 26 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 10140 mask 26 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 10140 mask 26 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 10140 mask 26 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 10140 mask 26 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 10140 mask 27 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 10140 mask 27 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 10140 mask 27 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 10140 mask 27 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 10140 mask 27 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 10140 mask 27 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 10140 mask 27 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 10140 mask 27 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 10140 mask 27 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 10140 mask 27 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 10140 mask 27 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 10140 mask 27 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 10140 mask 28 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 10140 mask 28 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 10140 mask 28 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 10140 mask 28 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 10140 mask 28 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 10140 mask 28 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 10140 mask 28 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 10140 mask 28 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 10140 mask 28 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 10140 mask 28 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 10140 mask 29 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 10140 mask 29 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 10140 mask 29 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 10140 mask 29 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 10140 mask 29 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 10140 mask 29 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 10140 mask 29 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 10140 mask 29 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 10140 mask 29 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 10140 mask 29 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 10140 mask 30 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 10140 mask 30 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 10140 mask 30 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 10140 mask 30 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 10140 mask 30 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 10140 mask 30 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 10140 mask 30 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 10140 mask 30 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 10140 mask 30 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 10140 mask 30 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 10140 mask 31 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 10140 mask 31 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 10140 mask 31 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 10140 mask 31 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 10140 mask 31 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 10140 mask 31 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 10140 mask 31 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 10140 mask 31 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 10140 mask 32 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 10140 mask 32 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 10140 mask 32 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 10140 mask 32 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 10140 mask 32 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 10140 mask 32 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 10140 mask 33 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 10140 mask 33 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 10140 mask 33 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 10140 mask 33 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 10140 mask 33 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 10140 mask 33 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 10140 mask 33 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 10140 mask 33 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 10140 mask 34 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 10140 mask 34 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 10140 mask 34 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 10140 mask 34 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 10140 mask 34 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 10140 mask 34 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 10140 mask 35 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 10140 mask 35 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 10140 mask 35 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 10140 mask 35 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 10140 mask 36 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 10140 mask 36 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 10140 mask 36 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 10140 mask 36 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 10140 mask 36 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 10140 mask 36 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 10140 mask 37 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 10140 mask 37 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 10140 mask 37 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 10140 mask 37 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 10140 mask 38 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 10140 mask 38 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 10140 mask 38 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 10140 mask 38 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 10140 mask 39 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 10140 mask 39 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 10140 mask 39 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 10140 mask 39 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 10140 mask 40 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 10140 mask 40 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 10140 mask 40 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 10140 mask 40 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 10140 mask 41 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 10140 mask 41 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 10140 mask 41 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 10140 mask 41 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 10140 mask 42 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 10140 mask 42 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 10140 mask 42 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 10140 mask 42 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 10140 mask 43 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 10140 mask 43 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 10140 mask 44 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 10140 mask 44 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 10140 mask 44 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 10140 mask 44 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 10140 mask 45 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 10140 mask 45 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 10140 mask 46 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 10140 mask 46 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 10140 mask 47 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 10140 mask 47 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 10140 mask 48 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 10140 mask 48 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 10140 mask 49 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 10140 mask 49 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 10140 mask 50 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 10140 mask 50 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 10140 mask 51 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 10140 mask 51 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 10140 mask 52 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 10140 mask 52 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 10140 mask 53 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 10140 mask 53 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 10140 mask 54 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 10140 mask 54 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 10140 mask 56 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 10140 mask 56 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 10140 mask 57 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 10140 mask 57 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 10140 mask 59 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 10140 mask 59 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 10140 mask 61 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 10140 mask 61 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 10140 mask 62 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 10140 mask 62 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 10140 mask 65 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 10140 mask 65 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 10140 mask 67 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 10140 mask 67 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 10140 mask 69 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 10140 mask 69 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 10140 mask 72 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 10140 mask 72 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 10140 mask 76 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 10140 mask 76 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 10140 mask 79 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 10140 mask 79 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 10140 mask 84 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 10140 mask 84 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 10140 mask 89 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 10140 mask 89 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 10140 mask 95 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 10140 mask 95 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 10140 mask 103 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 10140 mask 103 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 10140 mask 113 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 10140 mask 113 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 10140 mask 126 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 10140 mask 126 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 10140 mask 146 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 10140 mask 146 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 10140 mask 177 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 10140 mask 177 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 10140 mask 238 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 10140 mask 238 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 10140 mask 271 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 10140 mask 271 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 10140 mask 1 z465 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 15 26 26 156 P 10452 ops=true :=
  PivotSteps.verify_of_pass 15 26 26 156 P 10452 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 10140 mask 11 10441 z0 z1 step0 (PivotSteps.append 10140 mask 11 10430 z1 z2 step1 (PivotSteps.append 10140 mask 11 10419 z2 z3 step2 (PivotSteps.append 10140 mask 11 10408 z3 z4 step3 (PivotSteps.append 10140 mask 11 10397 z4 z5 step4 (PivotSteps.append 10140 mask 11 10386 z5 z6 step5 (PivotSteps.append 10140 mask 11 10375 z6 z7 step6 (PivotSteps.append 10140 mask 11 10364 z7 z8 step7 (PivotSteps.append 10140 mask 11 10353 z8 z9 step8 (PivotSteps.append 10140 mask 11 10342 z9 z10 step9 (PivotSteps.append 10140 mask 11 10331 z10 z11 step10 (PivotSteps.append 10140 mask 11 10320 z11 z12 step11 (PivotSteps.append 10140 mask 11 10309 z12 z13 step12 (PivotSteps.append 10140 mask 11 10298 z13 z14 step13 (PivotSteps.append 10140 mask 11 10287 z14 z15 step14 (PivotSteps.append 10140 mask 11 10276 z15 z16 step15 (PivotSteps.append 10140 mask 11 10265 z16 z17 step16 (PivotSteps.append 10140 mask 11 10254 z17 z18 step17 (PivotSteps.append 10140 mask 11 10243 z18 z19 step18 (PivotSteps.append 10140 mask 11 10232 z19 z20 step19 (PivotSteps.append 10140 mask 11 10221 z20 z21 step20 (PivotSteps.append 10140 mask 11 10210 z21 z22 step21 (PivotSteps.append 10140 mask 11 10199 z22 z23 step22 (PivotSteps.append 10140 mask 11 10188 z23 z24 step23 (PivotSteps.append 10140 mask 11 10177 z24 z25 step24 (PivotSteps.append 10140 mask 11 10166 z25 z26 step25 (PivotSteps.append 10140 mask 11 10155 z26 z27 step26 (PivotSteps.append 10140 mask 11 10144 z27 z28 step27 (PivotSteps.append 10140 mask 11 10133 z28 z29 step28 (PivotSteps.append 10140 mask 12 10121 z29 z30 step29 (PivotSteps.append 10140 mask 12 10109 z30 z31 step30 (PivotSteps.append 10140 mask 12 10097 z31 z32 step31 (PivotSteps.append 10140 mask 12 10085 z32 z33 step32 (PivotSteps.append 10140 mask 12 10073 z33 z34 step33 (PivotSteps.append 10140 mask 12 10061 z34 z35 step34 (PivotSteps.append 10140 mask 12 10049 z35 z36 step35 (PivotSteps.append 10140 mask 12 10037 z36 z37 step36 (PivotSteps.append 10140 mask 12 10025 z37 z38 step37 (PivotSteps.append 10140 mask 12 10013 z38 z39 step38 (PivotSteps.append 10140 mask 12 10001 z39 z40 step39 (PivotSteps.append 10140 mask 12 9989 z40 z41 step40 (PivotSteps.append 10140 mask 12 9977 z41 z42 step41 (PivotSteps.append 10140 mask 12 9965 z42 z43 step42 (PivotSteps.append 10140 mask 12 9953 z43 z44 step43 (PivotSteps.append 10140 mask 12 9941 z44 z45 step44 (PivotSteps.append 10140 mask 12 9929 z45 z46 step45 (PivotSteps.append 10140 mask 12 9917 z46 z47 step46 (PivotSteps.append 10140 mask 12 9905 z47 z48 step47 (PivotSteps.append 10140 mask 12 9893 z48 z49 step48 (PivotSteps.append 10140 mask 12 9881 z49 z50 step49 (PivotSteps.append 10140 mask 12 9869 z50 z51 step50 (PivotSteps.append 10140 mask 12 9857 z51 z52 step51 (PivotSteps.append 10140 mask 12 9845 z52 z53 step52 (PivotSteps.append 10140 mask 12 9833 z53 z54 step53 (PivotSteps.append 10140 mask 12 9821 z54 z55 step54 (PivotSteps.append 10140 mask 12 9809 z55 z56 step55 (PivotSteps.append 10140 mask 12 9797 z56 z57 step56 (PivotSteps.append 10140 mask 12 9785 z57 z58 step57 (PivotSteps.append 10140 mask 12 9773 z58 z59 step58 (PivotSteps.append 10140 mask 12 9761 z59 z60 step59 (PivotSteps.append 10140 mask 12 9749 z60 z61 step60 (PivotSteps.append 10140 mask 12 9737 z61 z62 step61 (PivotSteps.append 10140 mask 12 9725 z62 z63 step62 (PivotSteps.append 10140 mask 12 9713 z63 z64 step63 (PivotSteps.append 10140 mask 12 9701 z64 z65 step64 (PivotSteps.append 10140 mask 12 9689 z65 z66 step65 (PivotSteps.append 10140 mask 12 9677 z66 z67 step66 (PivotSteps.append 10140 mask 12 9665 z67 z68 step67 (PivotSteps.append 10140 mask 12 9653 z68 z69 step68 (PivotSteps.append 10140 mask 12 9641 z69 z70 step69 (PivotSteps.append 10140 mask 12 9629 z70 z71 step70 (PivotSteps.append 10140 mask 12 9617 z71 z72 step71 (PivotSteps.append 10140 mask 12 9605 z72 z73 step72 (PivotSteps.append 10140 mask 12 9593 z73 z74 step73 (PivotSteps.append 10140 mask 12 9581 z74 z75 step74 (PivotSteps.append 10140 mask 12 9569 z75 z76 step75 (PivotSteps.append 10140 mask 12 9557 z76 z77 step76 (PivotSteps.append 10140 mask 12 9545 z77 z78 step77 (PivotSteps.append 10140 mask 12 9533 z78 z79 step78 (PivotSteps.append 10140 mask 12 9521 z79 z80 step79 (PivotSteps.append 10140 mask 12 9509 z80 z81 step80 (PivotSteps.append 10140 mask 12 9497 z81 z82 step81 (PivotSteps.append 10140 mask 12 9485 z82 z83 step82 (PivotSteps.append 10140 mask 12 9473 z83 z84 step83 (PivotSteps.append 10140 mask 12 9461 z84 z85 step84 (PivotSteps.append 10140 mask 12 9449 z85 z86 step85 (PivotSteps.append 10140 mask 12 9437 z86 z87 step86 (PivotSteps.append 10140 mask 12 9425 z87 z88 step87 (PivotSteps.append 10140 mask 12 9413 z88 z89 step88 (PivotSteps.append 10140 mask 12 9401 z89 z90 step89 (PivotSteps.append 10140 mask 12 9389 z90 z91 step90 (PivotSteps.append 10140 mask 12 9377 z91 z92 step91 (PivotSteps.append 10140 mask 12 9365 z92 z93 step92 (PivotSteps.append 10140 mask 12 9353 z93 z94 step93 (PivotSteps.append 10140 mask 13 9340 z94 z95 step94 (PivotSteps.append 10140 mask 13 9327 z95 z96 step95 (PivotSteps.append 10140 mask 13 9314 z96 z97 step96 (PivotSteps.append 10140 mask 13 9301 z97 z98 step97 (PivotSteps.append 10140 mask 13 9288 z98 z99 step98 (PivotSteps.append 10140 mask 13 9275 z99 z100 step99 (PivotSteps.append 10140 mask 13 9262 z100 z101 step100 (PivotSteps.append 10140 mask 13 9249 z101 z102 step101 (PivotSteps.append 10140 mask 13 9236 z102 z103 step102 (PivotSteps.append 10140 mask 13 9223 z103 z104 step103 (PivotSteps.append 10140 mask 13 9210 z104 z105 step104 (PivotSteps.append 10140 mask 13 9197 z105 z106 step105 (PivotSteps.append 10140 mask 13 9184 z106 z107 step106 (PivotSteps.append 10140 mask 13 9171 z107 z108 step107 (PivotSteps.append 10140 mask 13 9158 z108 z109 step108 (PivotSteps.append 10140 mask 13 9145 z109 z110 step109 (PivotSteps.append 10140 mask 13 9132 z110 z111 step110 (PivotSteps.append 10140 mask 13 9119 z111 z112 step111 (PivotSteps.append 10140 mask 13 9106 z112 z113 step112 (PivotSteps.append 10140 mask 13 9093 z113 z114 step113 (PivotSteps.append 10140 mask 13 9080 z114 z115 step114 (PivotSteps.append 10140 mask 13 9067 z115 z116 step115 (PivotSteps.append 10140 mask 13 9054 z116 z117 step116 (PivotSteps.append 10140 mask 13 9041 z117 z118 step117 (PivotSteps.append 10140 mask 13 9028 z118 z119 step118 (PivotSteps.append 10140 mask 13 9015 z119 z120 step119 (PivotSteps.append 10140 mask 13 9002 z120 z121 step120 (PivotSteps.append 10140 mask 13 8989 z121 z122 step121 (PivotSteps.append 10140 mask 13 8976 z122 z123 step122 (PivotSteps.append 10140 mask 13 8963 z123 z124 step123 (PivotSteps.append 10140 mask 13 8950 z124 z125 step124 (PivotSteps.append 10140 mask 13 8937 z125 z126 step125 (PivotSteps.append 10140 mask 13 8924 z126 z127 step126 (PivotSteps.append 10140 mask 13 8911 z127 z128 step127 (PivotSteps.append 10140 mask 13 8898 z128 z129 step128 (PivotSteps.append 10140 mask 13 8885 z129 z130 step129 (PivotSteps.append 10140 mask 13 8872 z130 z131 step130 (PivotSteps.append 10140 mask 13 8859 z131 z132 step131 (PivotSteps.append 10140 mask 13 8846 z132 z133 step132 (PivotSteps.append 10140 mask 13 8833 z133 z134 step133 (PivotSteps.append 10140 mask 13 8820 z134 z135 step134 (PivotSteps.append 10140 mask 13 8807 z135 z136 step135 (PivotSteps.append 10140 mask 13 8794 z136 z137 step136 (PivotSteps.append 10140 mask 13 8781 z137 z138 step137 (PivotSteps.append 10140 mask 13 8768 z138 z139 step138 (PivotSteps.append 10140 mask 13 8755 z139 z140 step139 (PivotSteps.append 10140 mask 13 8742 z140 z141 step140 (PivotSteps.append 10140 mask 13 8729 z141 z142 step141 (PivotSteps.append 10140 mask 13 8716 z142 z143 step142 (PivotSteps.append 10140 mask 13 8703 z143 z144 step143 (PivotSteps.append 10140 mask 13 8690 z144 z145 step144 (PivotSteps.append 10140 mask 14 8676 z145 z146 step145 (PivotSteps.append 10140 mask 14 8662 z146 z147 step146 (PivotSteps.append 10140 mask 14 8648 z147 z148 step147 (PivotSteps.append 10140 mask 14 8634 z148 z149 step148 (PivotSteps.append 10140 mask 14 8620 z149 z150 step149 (PivotSteps.append 10140 mask 14 8606 z150 z151 step150 (PivotSteps.append 10140 mask 14 8592 z151 z152 step151 (PivotSteps.append 10140 mask 14 8578 z152 z153 step152 (PivotSteps.append 10140 mask 14 8564 z153 z154 step153 (PivotSteps.append 10140 mask 14 8550 z154 z155 step154 (PivotSteps.append 10140 mask 14 8536 z155 z156 step155 (PivotSteps.append 10140 mask 14 8522 z156 z157 step156 (PivotSteps.append 10140 mask 14 8508 z157 z158 step157 (PivotSteps.append 10140 mask 14 8494 z158 z159 step158 (PivotSteps.append 10140 mask 14 8480 z159 z160 step159 (PivotSteps.append 10140 mask 14 8466 z160 z161 step160 (PivotSteps.append 10140 mask 14 8452 z161 z162 step161 (PivotSteps.append 10140 mask 14 8438 z162 z163 step162 (PivotSteps.append 10140 mask 14 8424 z163 z164 step163 (PivotSteps.append 10140 mask 14 8410 z164 z165 step164 (PivotSteps.append 10140 mask 14 8396 z165 z166 step165 (PivotSteps.append 10140 mask 14 8382 z166 z167 step166 (PivotSteps.append 10140 mask 14 8368 z167 z168 step167 (PivotSteps.append 10140 mask 14 8354 z168 z169 step168 (PivotSteps.append 10140 mask 14 8340 z169 z170 step169 (PivotSteps.append 10140 mask 14 8326 z170 z171 step170 (PivotSteps.append 10140 mask 14 8312 z171 z172 step171 (PivotSteps.append 10140 mask 14 8298 z172 z173 step172 (PivotSteps.append 10140 mask 14 8284 z173 z174 step173 (PivotSteps.append 10140 mask 14 8270 z174 z175 step174 (PivotSteps.append 10140 mask 14 8256 z175 z176 step175 (PivotSteps.append 10140 mask 14 8242 z176 z177 step176 (PivotSteps.append 10140 mask 14 8228 z177 z178 step177 (PivotSteps.append 10140 mask 14 8214 z178 z179 step178 (PivotSteps.append 10140 mask 14 8200 z179 z180 step179 (PivotSteps.append 10140 mask 14 8186 z180 z181 step180 (PivotSteps.append 10140 mask 14 8172 z181 z182 step181 (PivotSteps.append 10140 mask 14 8158 z182 z183 step182 (PivotSteps.append 10140 mask 14 8144 z183 z184 step183 (PivotSteps.append 10140 mask 14 8130 z184 z185 step184 (PivotSteps.append 10140 mask 14 8116 z185 z186 step185 (PivotSteps.append 10140 mask 14 8102 z186 z187 step186 (PivotSteps.append 10140 mask 15 8087 z187 z188 step187 (PivotSteps.append 10140 mask 15 8072 z188 z189 step188 (PivotSteps.append 10140 mask 15 8057 z189 z190 step189 (PivotSteps.append 10140 mask 15 8042 z190 z191 step190 (PivotSteps.append 10140 mask 15 8027 z191 z192 step191 (PivotSteps.append 10140 mask 15 8012 z192 z193 step192 (PivotSteps.append 10140 mask 15 7997 z193 z194 step193 (PivotSteps.append 10140 mask 15 7982 z194 z195 step194 (PivotSteps.append 10140 mask 15 7967 z195 z196 step195 (PivotSteps.append 10140 mask 15 7952 z196 z197 step196 (PivotSteps.append 10140 mask 15 7937 z197 z198 step197 (PivotSteps.append 10140 mask 15 7922 z198 z199 step198 (PivotSteps.append 10140 mask 15 7907 z199 z200 step199 (PivotSteps.append 10140 mask 15 7892 z200 z201 step200 (PivotSteps.append 10140 mask 15 7877 z201 z202 step201 (PivotSteps.append 10140 mask 15 7862 z202 z203 step202 (PivotSteps.append 10140 mask 15 7847 z203 z204 step203 (PivotSteps.append 10140 mask 15 7832 z204 z205 step204 (PivotSteps.append 10140 mask 15 7817 z205 z206 step205 (PivotSteps.append 10140 mask 15 7802 z206 z207 step206 (PivotSteps.append 10140 mask 15 7787 z207 z208 step207 (PivotSteps.append 10140 mask 15 7772 z208 z209 step208 (PivotSteps.append 10140 mask 15 7757 z209 z210 step209 (PivotSteps.append 10140 mask 15 7742 z210 z211 step210 (PivotSteps.append 10140 mask 15 7727 z211 z212 step211 (PivotSteps.append 10140 mask 15 7712 z212 z213 step212 (PivotSteps.append 10140 mask 15 7697 z213 z214 step213 (PivotSteps.append 10140 mask 15 7682 z214 z215 step214 (PivotSteps.append 10140 mask 15 7667 z215 z216 step215 (PivotSteps.append 10140 mask 15 7652 z216 z217 step216 (PivotSteps.append 10140 mask 15 7637 z217 z218 step217 (PivotSteps.append 10140 mask 15 7622 z218 z219 step218 (PivotSteps.append 10140 mask 15 7607 z219 z220 step219 (PivotSteps.append 10140 mask 15 7592 z220 z221 step220 (PivotSteps.append 10140 mask 16 7576 z221 z222 step221 (PivotSteps.append 10140 mask 16 7560 z222 z223 step222 (PivotSteps.append 10140 mask 16 7544 z223 z224 step223 (PivotSteps.append 10140 mask 16 7528 z224 z225 step224 (PivotSteps.append 10140 mask 16 7512 z225 z226 step225 (PivotSteps.append 10140 mask 16 7496 z226 z227 step226 (PivotSteps.append 10140 mask 16 7480 z227 z228 step227 (PivotSteps.append 10140 mask 16 7464 z228 z229 step228 (PivotSteps.append 10140 mask 16 7448 z229 z230 step229 (PivotSteps.append 10140 mask 16 7432 z230 z231 step230 (PivotSteps.append 10140 mask 16 7416 z231 z232 step231 (PivotSteps.append 10140 mask 16 7400 z232 z233 step232 (PivotSteps.append 10140 mask 16 7384 z233 z234 step233 (PivotSteps.append 10140 mask 16 7368 z234 z235 step234 (PivotSteps.append 10140 mask 16 7352 z235 z236 step235 (PivotSteps.append 10140 mask 16 7336 z236 z237 step236 (PivotSteps.append 10140 mask 16 7320 z237 z238 step237 (PivotSteps.append 10140 mask 16 7304 z238 z239 step238 (PivotSteps.append 10140 mask 16 7288 z239 z240 step239 (PivotSteps.append 10140 mask 16 7272 z240 z241 step240 (PivotSteps.append 10140 mask 16 7256 z241 z242 step241 (PivotSteps.append 10140 mask 16 7240 z242 z243 step242 (PivotSteps.append 10140 mask 16 7224 z243 z244 step243 (PivotSteps.append 10140 mask 16 7208 z244 z245 step244 (PivotSteps.append 10140 mask 16 7192 z245 z246 step245 (PivotSteps.append 10140 mask 16 7176 z246 z247 step246 (PivotSteps.append 10140 mask 16 7160 z247 z248 step247 (PivotSteps.append 10140 mask 16 7144 z248 z249 step248 (PivotSteps.append 10140 mask 17 7127 z249 z250 step249 (PivotSteps.append 10140 mask 17 7110 z250 z251 step250 (PivotSteps.append 10140 mask 17 7093 z251 z252 step251 (PivotSteps.append 10140 mask 17 7076 z252 z253 step252 (PivotSteps.append 10140 mask 17 7059 z253 z254 step253 (PivotSteps.append 10140 mask 17 7042 z254 z255 step254 (PivotSteps.append 10140 mask 17 7025 z255 z256 step255 (PivotSteps.append 10140 mask 17 7008 z256 z257 step256 (PivotSteps.append 10140 mask 17 6991 z257 z258 step257 (PivotSteps.append 10140 mask 17 6974 z258 z259 step258 (PivotSteps.append 10140 mask 17 6957 z259 z260 step259 (PivotSteps.append 10140 mask 17 6940 z260 z261 step260 (PivotSteps.append 10140 mask 17 6923 z261 z262 step261 (PivotSteps.append 10140 mask 17 6906 z262 z263 step262 (PivotSteps.append 10140 mask 17 6889 z263 z264 step263 (PivotSteps.append 10140 mask 17 6872 z264 z265 step264 (PivotSteps.append 10140 mask 17 6855 z265 z266 step265 (PivotSteps.append 10140 mask 17 6838 z266 z267 step266 (PivotSteps.append 10140 mask 17 6821 z267 z268 step267 (PivotSteps.append 10140 mask 17 6804 z268 z269 step268 (PivotSteps.append 10140 mask 17 6787 z269 z270 step269 (PivotSteps.append 10140 mask 17 6770 z270 z271 step270 (PivotSteps.append 10140 mask 17 6753 z271 z272 step271 (PivotSteps.append 10140 mask 18 6735 z272 z273 step272 (PivotSteps.append 10140 mask 18 6717 z273 z274 step273 (PivotSteps.append 10140 mask 18 6699 z274 z275 step274 (PivotSteps.append 10140 mask 18 6681 z275 z276 step275 (PivotSteps.append 10140 mask 18 6663 z276 z277 step276 (PivotSteps.append 10140 mask 18 6645 z277 z278 step277 (PivotSteps.append 10140 mask 18 6627 z278 z279 step278 (PivotSteps.append 10140 mask 18 6609 z279 z280 step279 (PivotSteps.append 10140 mask 18 6591 z280 z281 step280 (PivotSteps.append 10140 mask 18 6573 z281 z282 step281 (PivotSteps.append 10140 mask 18 6555 z282 z283 step282 (PivotSteps.append 10140 mask 18 6537 z283 z284 step283 (PivotSteps.append 10140 mask 18 6519 z284 z285 step284 (PivotSteps.append 10140 mask 18 6501 z285 z286 step285 (PivotSteps.append 10140 mask 18 6483 z286 z287 step286 (PivotSteps.append 10140 mask 18 6465 z287 z288 step287 (PivotSteps.append 10140 mask 18 6447 z288 z289 step288 (PivotSteps.append 10140 mask 18 6429 z289 z290 step289 (PivotSteps.append 10140 mask 18 6411 z290 z291 step290 (PivotSteps.append 10140 mask 18 6393 z291 z292 step291 (PivotSteps.append 10140 mask 19 6374 z292 z293 step292 (PivotSteps.append 10140 mask 19 6355 z293 z294 step293 (PivotSteps.append 10140 mask 19 6336 z294 z295 step294 (PivotSteps.append 10140 mask 19 6317 z295 z296 step295 (PivotSteps.append 10140 mask 19 6298 z296 z297 step296 (PivotSteps.append 10140 mask 19 6279 z297 z298 step297 (PivotSteps.append 10140 mask 19 6260 z298 z299 step298 (PivotSteps.append 10140 mask 19 6241 z299 z300 step299 (PivotSteps.append 10140 mask 19 6222 z300 z301 step300 (PivotSteps.append 10140 mask 19 6203 z301 z302 step301 (PivotSteps.append 10140 mask 19 6184 z302 z303 step302 (PivotSteps.append 10140 mask 19 6165 z303 z304 step303 (PivotSteps.append 10140 mask 19 6146 z304 z305 step304 (PivotSteps.append 10140 mask 19 6127 z305 z306 step305 (PivotSteps.append 10140 mask 19 6108 z306 z307 step306 (PivotSteps.append 10140 mask 19 6089 z307 z308 step307 (PivotSteps.append 10140 mask 19 6070 z308 z309 step308 (PivotSteps.append 10140 mask 20 6050 z309 z310 step309 (PivotSteps.append 10140 mask 20 6030 z310 z311 step310 (PivotSteps.append 10140 mask 20 6010 z311 z312 step311 (PivotSteps.append 10140 mask 20 5990 z312 z313 step312 (PivotSteps.append 10140 mask 20 5970 z313 z314 step313 (PivotSteps.append 10140 mask 20 5950 z314 z315 step314 (PivotSteps.append 10140 mask 20 5930 z315 z316 step315 (PivotSteps.append 10140 mask 20 5910 z316 z317 step316 (PivotSteps.append 10140 mask 20 5890 z317 z318 step317 (PivotSteps.append 10140 mask 20 5870 z318 z319 step318 (PivotSteps.append 10140 mask 20 5850 z319 z320 step319 (PivotSteps.append 10140 mask 20 5830 z320 z321 step320 (PivotSteps.append 10140 mask 20 5810 z321 z322 step321 (PivotSteps.append 10140 mask 20 5790 z322 z323 step322 (PivotSteps.append 10140 mask 21 5769 z323 z324 step323 (PivotSteps.append 10140 mask 21 5748 z324 z325 step324 (PivotSteps.append 10140 mask 21 5727 z325 z326 step325 (PivotSteps.append 10140 mask 21 5706 z326 z327 step326 (PivotSteps.append 10140 mask 21 5685 z327 z328 step327 (PivotSteps.append 10140 mask 21 5664 z328 z329 step328 (PivotSteps.append 10140 mask 21 5643 z329 z330 step329 (PivotSteps.append 10140 mask 21 5622 z330 z331 step330 (PivotSteps.append 10140 mask 21 5601 z331 z332 step331 (PivotSteps.append 10140 mask 21 5580 z332 z333 step332 (PivotSteps.append 10140 mask 21 5559 z333 z334 step333 (PivotSteps.append 10140 mask 21 5538 z334 z335 step334 (PivotSteps.append 10140 mask 21 5517 z335 z336 step335 (PivotSteps.append 10140 mask 22 5495 z336 z337 step336 (PivotSteps.append 10140 mask 22 5473 z337 z338 step337 (PivotSteps.append 10140 mask 22 5451 z338 z339 step338 (PivotSteps.append 10140 mask 22 5429 z339 z340 step339 (PivotSteps.append 10140 mask 22 5407 z340 z341 step340 (PivotSteps.append 10140 mask 22 5385 z341 z342 step341 (PivotSteps.append 10140 mask 22 5363 z342 z343 step342 (PivotSteps.append 10140 mask 22 5341 z343 z344 step343 (PivotSteps.append 10140 mask 22 5319 z344 z345 step344 (PivotSteps.append 10140 mask 22 5297 z345 z346 step345 (PivotSteps.append 10140 mask 22 5275 z346 z347 step346 (PivotSteps.append 10140 mask 23 5252 z347 z348 step347 (PivotSteps.append 10140 mask 23 5229 z348 z349 step348 (PivotSteps.append 10140 mask 23 5206 z349 z350 step349 (PivotSteps.append 10140 mask 23 5183 z350 z351 step350 (PivotSteps.append 10140 mask 23 5160 z351 z352 step351 (PivotSteps.append 10140 mask 23 5137 z352 z353 step352 (PivotSteps.append 10140 mask 23 5114 z353 z354 step353 (PivotSteps.append 10140 mask 23 5091 z354 z355 step354 (PivotSteps.append 10140 mask 23 5068 z355 z356 step355 (PivotSteps.append 10140 mask 24 5044 z356 z357 step356 (PivotSteps.append 10140 mask 24 5020 z357 z358 step357 (PivotSteps.append 10140 mask 24 4996 z358 z359 step358 (PivotSteps.append 10140 mask 24 4972 z359 z360 step359 (PivotSteps.append 10140 mask 24 4948 z360 z361 step360 (PivotSteps.append 10140 mask 24 4924 z361 z362 step361 (PivotSteps.append 10140 mask 24 4900 z362 z363 step362 (PivotSteps.append 10140 mask 24 4876 z363 z364 step363 (PivotSteps.append 10140 mask 24 4852 z364 z365 step364 (PivotSteps.append 10140 mask 25 4827 z365 z366 step365 (PivotSteps.append 10140 mask 25 4802 z366 z367 step366 (PivotSteps.append 10140 mask 25 4777 z367 z368 step367 (PivotSteps.append 10140 mask 25 4752 z368 z369 step368 (PivotSteps.append 10140 mask 25 4727 z369 z370 step369 (PivotSteps.append 10140 mask 25 4702 z370 z371 step370 (PivotSteps.append 10140 mask 25 4677 z371 z372 step371 (PivotSteps.append 10140 mask 26 4651 z372 z373 step372 (PivotSteps.append 10140 mask 26 4625 z373 z374 step373 (PivotSteps.append 10140 mask 26 4599 z374 z375 step374 (PivotSteps.append 10140 mask 26 4573 z375 z376 step375 (PivotSteps.append 10140 mask 26 4547 z376 z377 step376 (PivotSteps.append 10140 mask 26 4521 z377 z378 step377 (PivotSteps.append 10140 mask 26 4495 z378 z379 step378 (PivotSteps.append 10140 mask 27 4468 z379 z380 step379 (PivotSteps.append 10140 mask 27 4441 z380 z381 step380 (PivotSteps.append 10140 mask 27 4414 z381 z382 step381 (PivotSteps.append 10140 mask 27 4387 z382 z383 step382 (PivotSteps.append 10140 mask 27 4360 z383 z384 step383 (PivotSteps.append 10140 mask 27 4333 z384 z385 step384 (PivotSteps.append 10140 mask 28 4305 z385 z386 step385 (PivotSteps.append 10140 mask 28 4277 z386 z387 step386 (PivotSteps.append 10140 mask 28 4249 z387 z388 step387 (PivotSteps.append 10140 mask 28 4221 z388 z389 step388 (PivotSteps.append 10140 mask 28 4193 z389 z390 step389 (PivotSteps.append 10140 mask 29 4164 z390 z391 step390 (PivotSteps.append 10140 mask 29 4135 z391 z392 step391 (PivotSteps.append 10140 mask 29 4106 z392 z393 step392 (PivotSteps.append 10140 mask 29 4077 z393 z394 step393 (PivotSteps.append 10140 mask 29 4048 z394 z395 step394 (PivotSteps.append 10140 mask 30 4018 z395 z396 step395 (PivotSteps.append 10140 mask 30 3988 z396 z397 step396 (PivotSteps.append 10140 mask 30 3958 z397 z398 step397 (PivotSteps.append 10140 mask 30 3928 z398 z399 step398 (PivotSteps.append 10140 mask 30 3898 z399 z400 step399 (PivotSteps.append 10140 mask 31 3867 z400 z401 step400 (PivotSteps.append 10140 mask 31 3836 z401 z402 step401 (PivotSteps.append 10140 mask 31 3805 z402 z403 step402 (PivotSteps.append 10140 mask 31 3774 z403 z404 step403 (PivotSteps.append 10140 mask 32 3742 z404 z405 step404 (PivotSteps.append 10140 mask 32 3710 z405 z406 step405 (PivotSteps.append 10140 mask 32 3678 z406 z407 step406 (PivotSteps.append 10140 mask 33 3645 z407 z408 step407 (PivotSteps.append 10140 mask 33 3612 z408 z409 step408 (PivotSteps.append 10140 mask 33 3579 z409 z410 step409 (PivotSteps.append 10140 mask 33 3546 z410 z411 step410 (PivotSteps.append 10140 mask 34 3512 z411 z412 step411 (PivotSteps.append 10140 mask 34 3478 z412 z413 step412 (PivotSteps.append 10140 mask 34 3444 z413 z414 step413 (PivotSteps.append 10140 mask 35 3409 z414 z415 step414 (PivotSteps.append 10140 mask 35 3374 z415 z416 step415 (PivotSteps.append 10140 mask 36 3338 z416 z417 step416 (PivotSteps.append 10140 mask 36 3302 z417 z418 step417 (PivotSteps.append 10140 mask 36 3266 z418 z419 step418 (PivotSteps.append 10140 mask 37 3229 z419 z420 step419 (PivotSteps.append 10140 mask 37 3192 z420 z421 step420 (PivotSteps.append 10140 mask 38 3154 z421 z422 step421 (PivotSteps.append 10140 mask 38 3116 z422 z423 step422 (PivotSteps.append 10140 mask 39 3077 z423 z424 step423 (PivotSteps.append 10140 mask 39 3038 z424 z425 step424 (PivotSteps.append 10140 mask 40 2998 z425 z426 step425 (PivotSteps.append 10140 mask 40 2958 z426 z427 step426 (PivotSteps.append 10140 mask 41 2917 z427 z428 step427 (PivotSteps.append 10140 mask 41 2876 z428 z429 step428 (PivotSteps.append 10140 mask 42 2834 z429 z430 step429 (PivotSteps.append 10140 mask 42 2792 z430 z431 step430 (PivotSteps.append 10140 mask 43 2749 z431 z432 step431 (PivotSteps.append 10140 mask 44 2705 z432 z433 step432 (PivotSteps.append 10140 mask 44 2661 z433 z434 step433 (PivotSteps.append 10140 mask 45 2616 z434 z435 step434 (PivotSteps.append 10140 mask 46 2570 z435 z436 step435 (PivotSteps.append 10140 mask 47 2523 z436 z437 step436 (PivotSteps.append 10140 mask 48 2475 z437 z438 step437 (PivotSteps.append 10140 mask 49 2426 z438 z439 step438 (PivotSteps.append 10140 mask 50 2376 z439 z440 step439 (PivotSteps.append 10140 mask 51 2325 z440 z441 step440 (PivotSteps.append 10140 mask 52 2273 z441 z442 step441 (PivotSteps.append 10140 mask 53 2220 z442 z443 step442 (PivotSteps.append 10140 mask 54 2166 z443 z444 step443 (PivotSteps.append 10140 mask 56 2110 z444 z445 step444 (PivotSteps.append 10140 mask 57 2053 z445 z446 step445 (PivotSteps.append 10140 mask 59 1994 z446 z447 step446 (PivotSteps.append 10140 mask 61 1933 z447 z448 step447 (PivotSteps.append 10140 mask 62 1871 z448 z449 step448 (PivotSteps.append 10140 mask 65 1806 z449 z450 step449 (PivotSteps.append 10140 mask 67 1739 z450 z451 step450 (PivotSteps.append 10140 mask 69 1670 z451 z452 step451 (PivotSteps.append 10140 mask 72 1598 z452 z453 step452 (PivotSteps.append 10140 mask 76 1522 z453 z454 step453 (PivotSteps.append 10140 mask 79 1443 z454 z455 step454 (PivotSteps.append 10140 mask 84 1359 z455 z456 step455 (PivotSteps.append 10140 mask 89 1270 z456 z457 step456 (PivotSteps.append 10140 mask 95 1175 z457 z458 step457 (PivotSteps.append 10140 mask 103 1072 z458 z459 step458 (PivotSteps.append 10140 mask 113 959 z459 z460 step459 (PivotSteps.append 10140 mask 126 833 z460 z461 step460 (PivotSteps.append 10140 mask 146 687 z461 z462 step461 (PivotSteps.append 10140 mask 177 510 z462 z463 step462 (PivotSteps.append 10140 mask 238 272 z463 z464 step463 (PivotSteps.append 10140 mask 271 1 z464 z465 step464 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex10140

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness10140 : BoundedSquare 15 26 :=
  LiftTwo.bounded 15 26 Ex10140.P 10452 Ex10140.ops (by decide) (by decide) Ex10140.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness10140
