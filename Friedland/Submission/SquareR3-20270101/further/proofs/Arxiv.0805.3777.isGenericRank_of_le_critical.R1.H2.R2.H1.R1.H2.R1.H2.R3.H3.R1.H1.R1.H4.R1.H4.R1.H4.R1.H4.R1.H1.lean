import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
namespace Friedland.Binary.Ex13872
def P : Array Point := #[(3459,8374176373,5726945414),(1578,6784738419,7686372942),(3105,6230121090,3085931549),(3647,11425666897,14337700221),(1723,12868829426,2665190899),(166,16823134417,4471932616),(1061,7702272603,703775688),(3955,4648756593,12807223399),(2095,2631883399,5538492856),(1991,10679196533,14580520535),(1659,7001429512,2355722128),(3762,3629580547,1260173502),(3211,1043830062,10643206703),(3400,7436689587,13914431677),(1243,9093022547,4502226800),(3965,5241838101,13656221512),(1953,3412707897,10836418218),(1467,5723199198,4599321063),(2390,3504320068,14616500186),(3653,13317007886,5705953021),(3720,13513506811,1781215745),(895,2996472583,9016855780),(2068,13079180722,8197621782),(571,11054670442,6330801770),(1155,16793390899,16496317962),(573,10884297390,17077775461),(3096,2923108077,1475972383),(389,114661865,2057660953),(2533,2727303857,7299706189),(3275,15489105537,1831955275),(1027,2473699104,5591631325),(4044,1680231638,11745666060),(3727,14474640831,3841417823),(2182,4211286946,3950033510),(4026,8746237204,11281771169),(2889,92928120,14497968538),(3319,17012499778,17070607448),(2466,9384383019,2743962365),(3696,4827092987,13167659670),(602,9494353819,363653026),(1271,3439180444,3220665295),(405,12614186489,4557630982),(2990,8687785012,33719837),(303,10417953558,10281326868),(3682,13320842014,6524071335),(3484,1116347427,14811384926),(2802,948454522,14983503658),(1353,7073492121,11102012430),(1934,5799468441,2917582314),(2293,774459494,1816934710),(413,6458069615,1581971555),(1450,8759064843,17130301199),(1779,9023388017,9710562590),(1296,8539404930,3337619764),(2503,5151193903,1852080196),(2624,14424885183,1539833324),(3740,7437158092,13159169677),(838,16485487043,16593945191),(3960,12534785015,3015084888),(2264,9317607731,12468336056),(1954,2888969235,14824559753),(1814,17036197817,2907353430),(3545,13134228780,4805683098),(2136,2904264545,6004165012),(1067,3631070994,9479989134),(256,10060155762,13065726133),(3298,1076693936,16956364896),(3763,15448101382,9517193829),(2248,10489658886,628587761),(3752,750843994,5145242145),(58,10615550326,5918602222),(383,14645432160,15231634495),(2948,15329222494,649976181),(3442,15069322788,12836325327),(1634,9927584961,8516873818),(2910,5828922088,9227316415),(3379,12187661929,10333291364),(3216,1077747588,7215242185),(2737,10997694200,12359440924),(2562,4348380875,10717686832),(5,3185037724,16823587333),(2507,10032685199,14269858370),(2022,8786199537,15025689204),(3392,1206384020,10731605387),(3554,13916254114,15762822662),(1365,8388626648,9457480655),(1000,10102731868,15503846709),(2992,9826360814,939623322),(1333,10132691973,10051169699),(2883,16951831467,12724126057),(3566,15606828190,8156177412),(258,2667504741,7808758991),(783,7368529008,8742269614),(3757,10256455928,13522132798),(2325,14664813597,9693234010),(909,2795305862,3367969788),(978,8596481072,7912761405),(3291,9415897784,6798710671),(3964,1436244342,11674286541),(584,1028283730,7761243761),(3290,7032576880,13169912190),(2225,10216215666,8953474082),(1835,12349849425,16616778828),(374,15325093643,169289720),(330,1779861934,966757008),(4069,14612625802,4469480527),(1311,11604269869,12950551043),(3585,14681171259,7919725085),(2081,11434044258,14304793862),(4088,200917232,13575060441),(3821,1912773092,13524076730),(2005,9703305729,7112825181),(447,4972225973,8455065216),(1235,15150811213,6463924469),(2258,14977691686,12460088735),(1193,11001150380,2157914404),(2895,3244782400,2464763530),(512,3796214881,15799343670),(2243,6419183696,12047855659),(1363,14225181851,11844860028),(3337,2005286886,4254304989),(3778,16359727377,7503159228),(2214,16643068390,16775200473),(833,7784262878,5180180811),(3948,9397394013,15184497393),(2471,17177379639,6865995975),(2242,15603997382,16431241834),(2407,13243390130,14955993356),(1179,3116232238,16282393712),(1823,4238366007,10258825270),(376,14610691989,2518519248),(2443,7209167052,16541278860),(3269,1357970476,3427639330),(1577,917081461,15706629036),(1299,15965785611,8590968382),(2358,12895027548,5076517867),(992,12123539092,10766872217),(1190,10859163282,5387862108),(754,419980566,4576806674),(776,9100622931,7988138466),(3365,2788573789,16934828505),(765,8047281902,14185438918),(136,9792451319,6047628204),(2510,4202690752,7774052004),(4020,4725240092,267399353),(2690,16552538136,15637910896),(1066,10293731711,546838738),(1952,349375933,9822969627),(283,14064788833,7859535417),(368,14830428377,13123388711),(2781,3403080981,4449301943),(3104,7994479912,1794720993),(534,9162971502,14997299765),(3592,15122002283,12297888001),(613,11385027297,3080302223),(3783,1490581367,11482783225),(159,3744626686,13535047272),(3451,14080662943,8532836986),(329,79776131,1765833704),(3679,174647439,6922503156),(2865,7219826176,5955758165),(3781,6693086933,202004840),(3398,8360164825,14907355639),(2215,12620498539,650119557),(2800,16792682932,8729372698),(1603,13065309966,2651714652),(3432,16102411434,7000651930),(2149,11602101756,9042163840),(1129,7109725064,10948489113),(2138,11649487399,1488927647),(3325,8172077859,14531652797),(965,7044352828,16219599949),(3480,14484559286,2105906982),(882,2310386537,3785054264),(3667,5187650938,11210378923),(2784,6816652152,10596493539),(2416,38212704,15600663976),(3381,4943606886,10041055331)]
def ops : ℕ := 0xbfff00000010014003001000800180070034009003800b002800c003c0100048011004c0150053fff0058017006001a006c01c007401f006401e00880210080023009c025009802400a002b00a402a00b003500b402f00c002e00d803100cc03800c803900d003a00f003b00f403e00dc041011403ffffc040010c04901100480108047011804a013404b013c04c01380500144054014c05501480560160057016405c017405b0168061017c060018805e018c065019c06a0190069019806ffffc06d01a006b01b806c01c007201c407401cc07501d807901dc07801e807c01f807d01ec08101fc08002080830210087021408a02180880230089023408e022c091fffc090023c092024c0940270095025c096026009a0274099026c09f02780a0028c0a102900a202980a702940a802a80a902cc0ad02c40ab02b00ae02d3fff02c80b002bc0b502d80b702e40ba02f00b802f40be03040bf030c0bb03000c403080c503200c703180c9032c0cd03300ca03440ce03540d403400cf035c0d303480d603700d803640de03680e2fffc0db038c0dd03800df039c0e103900e503b40eb03980ea03a40e803b00ee03bc0f103c00f203d00f303e00f603d40fb03dc0fc03e40fd03e80fe0407fff03fc100040c105040810c0410106041c108042410a042c10e0434110043c114044411304481180454119045c116046c11a047411c047c120047812304841280488124049c12c04a812504a412e04b412ffffc12b04c013504c413204cc13a04e0137050413404e413c049813b04f413e04fc136051014005081430520146051c145052414b052814c053c14dfffc14e05401510548153055c154056c1550558159057015a057815d057c1600584158058c16205981640594169059c16805ac16a05b016d05c016e05bc17105d017305c817605d417805dc17905f417b05ebfff05f017e05fc180060c18406041820620185061c189061818a062c18e064018d0630191063c192064c19406581950660197066c199fffc19c066819d067819f06841a306801a206901a606a81a506a01b3069c1ab06a41ac06b81ad06bc1b106c01b206d01b706d81ba06e41b506e01bd06ec1bc06f81c007041c2070c1bf07101c507181c7fffc1ca07201c9072c1cc07381d3073c1d007501cd07441d507481d707581d9076c1d807881da07701e507781dd07841e407801ee079c1e3077c1e607a3fff07a81e907b41ef07cc1ec07d01eb07c01f607c41f207dc1f507e01f907e81fb07f41fc08081fe08001ff081420308102010818207082420d082020a083c20c082c20e084021208502110858213fffc215085c2180868219086c220087021e087422108a4227089021f088c22b088822508bc22808a822d08b0230089823108c823408b823308d423608e7fff08dc23a08ec23d08e023f08f82400908244090424508f024309182470928248092424d092c24c094424f09382500948257095025309542560968258096425b097025d0978260097c262098c26409942660987fff099c26a09a426809b026b09c426e09b426f09c827009d027609cc27509dc27909e827b09e027c09f427e09fc2810a002830a10282fffc2850a1828a0a242880a3c2870a3428e0a4028b0a302920a502950a442960a642970a702930a6c2980a6829f0a7829d0a942a00a882a60a842a70a8c2a80a902ac0aa42aa0abc2ad0aac2ae0ac42b0fffc2b20adc2b40acc2b50ad82b90ae02ba0af02bf0af42be0b002c70b082c10aec2c90b102c60b142cb0b0c2ca0b202cd0b402cc0b382d10b482d30b57fff0b3c2d70b602d40b6c2d60b682dd0b642df0b802dc0b842de0b882e30b902e60bac2e50ba02e70ba42ea0bb02ed0bb82ef0bc82f30bc02f10bd82f50be02f40bdc2f90bf02fa0bf42fb0bfc2fefffc3020c003040c0c3010c243050c1c30b0c3030d0c183080c2830f0c4830e0c443100c543130c5c3140c583180c6431d0c6831b0c7831c0c7c320fffc3210c883230c903260c943280ca43270cb032e0cc032a0cb432b0cbc3340cc43330cc83370cd43360ce433a0cec33c0cf83380cfc3400cf43450d043420d103460d1c3430d2834d0d243480d2c34c0d43fff0d4c3510d3834f0d503550d483570d6035a0d6435c0d7435b0d583600d783620d843640d7c3660d8c3650d9c3680da436b0da836c0db436ffffc3700dc836e0dc43790dd03760dcc3780ddc37b0df03750df837a0dfc3820e003830df43810e103870e143860e343880e2438a0e2c38c0e3838f0e443930e683960e5c3940e7039b0e6039d0e643a10e7c39efffc3a00e8c3a20ea03a50e983a40ea43b10eac3ac0e9c3ae0ea83ad0ebc3b00ec83b40ecc3b80eec3b50ee43bc0ef83ba0ef43c10f0c3c0fffc3c20f183bf0f143c70f103ca0f203cf0f243cd0f303cb0f443ce12184850f40484121c3da1220489123848b122848d12304941244497123c4951240492124c496126049a128049b127449c12643d2fffc49f128449e128c4a512884a412984a812b44af129c4a912ac4aa12b04b012b84b212cc4b112d44b712e04b412d84bc12e44bb12f44be12e84c0fffc4bf13044c413244c2130c4c5131c4c613284c8132c4cc133c4cd13384d313404d113604d213504d513584d913704d713684dd137c4db13784e113884e513804ea139c4e313a04e413a44e613bc3d40f4c4eb13b84ecfffc4f013c84ed13c44f613cc4f413d44ff13e44f713e84f813f04fd14004fb14104fe14045021418503141c505142050a142450bfffc3d5143c50c144050d143851114485141464515144c516147051a146c526145c518147451e147c5221490523148052114a052514a452a149c52b14b052d14bc53414b853114c053214cc53714d83d6fffc53b14d453914e853c14f453e150053f14e0542150c544151454715045461520549153054a153454f153854b1544550154c55215545541558559155ffff1568558157455c156c55e158055f15885611594569159856315a056d159056715a856b15b057015b856f15c857115d057515cc57615dc57f15e857815f057b15e458115f457e160c58516183db16105801608587162058bfffc589163458a163058e163c590164859316545941644597165859c1660599166c59d167859a167c5a016845a4168c5a91697fff16885a6169c5aa16a05ab16b05b116bc5b016b45ae16d05b316dc5b216d45b616e05b916f05bb16f45ba16f85c016fc5c217045c517185c3171c5cb17105c817245cc17345d017385ca173c3de1747fff174c5d217505d517585da17645d7176c5dd17605e117705df17785e0178c5e417885e617945e8179c5ea17a45ee17ac5ec17b45ef17d45f117cbfff17d05f017cc5f717d85f817e85fd17ec5fc17e4603180460217fc60017f86081838604181c605182460a183060b183c6111818612183461318586101850617185461a186461c187c61818783dd188ffff1874620186c6211890625188862618a062918b062b18b862a18bc62718b463118c063318c863418d863718e063518e863b18f863918f063f18f4640190c6411914642fffc6461910647192064c1928649192c64e1934650193c6511954653195065719606521968656196465c197465b197865f19846601988664198c66b1998665199c66919b03b619a066d19abfff19b867019cc66f19c467619dc67219d067519e067919e867b19f067d19fc67e1a006821a106811a146881a0c6891a186871a2c6931a2868d1a3068e1a4068f1a4bfff1a506911a546961a5c6991a6c6981a6869d1a886a11a7069e1a9069f1a946a01a986a31a9c6a81aa46aa1ab46ab1ab86ac1ac86b11abc6b01acc6b51ad06b71ae03901aebfff1ad86bc1aec6bd1ae46c21af86c01b186bf1b046c41b0c6c71b246c51b206ca1b346cc1b2c6ce1b3c6d11b4c6d21b406d41b546d61b606d7fffc6d91b6c6da1b706de1b746e21b806e11b906e31b7c6e61ba06e51b9c6e91ba86eb1bb46ec1bb86f61bbc6f11bc06f21bcc6f41bdc6f91be06f51be86fb1bf07011bf46fe1c007021c106ff1c183e0fffc7071c207051c3070a1c387031c2c7091c3470f1c507121c407111c547131c587171c6c7191c6071a1c7071d1c7871f1c807211c887241c987271c94728fffc7231cb07291cb472a1cac72e1cbc7301cc87311ccc7341cd47381cdc7361ce87391cec73d1d1073c1d0873e1d007411d1873f1d1c7431d207491d2874b1d1474c1d3874d1d4474f1d403dcfffc7521d507551d4c7571d687561d707581d6475b1d7c75e1d8075d1d847621d947641d8c7661da87681dac7671db076e1da476d1dc07711dbc7731dd47721ddbfff1dd077a1ddc77b1df877c1de07791e0877f1df47811e007831e107881e187871e247851e2c78a1e3878c1e3c7931e4078d1e507911e547921e587981e5c79c1e6c7991e6879e1e743e91e807a1fffc7a41e7c7a81e9c7a21e987a51e8c7a91ea87ac1eac7ad1eb87b31ebc7b21ec47b01ed47b61ed07b81edc7b91eec7bc1ee87bf1ef47befffc7c01f087c41f147c31f187c81f047cc1f247ca1f1c7cb1f387cd1f3c7d11f407d51f4c7d21f587d41f5c7d81f687dc1f747de1f6c7df1f847d91f8c7e01f887e41f987e51fa47e81f9c7ee1fa83e1fffc7eb1fb47f01fbc7ec1fc87f41fcc7f51fd87f11fe47f71fe07fa1ff07fd1ffc7fb20048001ff880320108022014809202080d201880a201c80bfffc812203080f2038810204c8182044817206881b205481c20508212074823209081f207882020888262094829209c82820b482f20a882b20b883220c082c20c483520cc83920d083620dc83a20e03dffffc83c20fc83e20f48422100841210c845211c8462110848212484c212884b213484e214884f214085421548512158857214c85f216085b2168860fffc85e2188865218c86621a08692184864242486a242890d242090b219c90f2440912244c917243090e244491524589142460919246c91a247491c247c9212478920248c92724a8925248892621b43e224909280f8ffff24b492b24b892c24c092f24cc93124d093224e493724d493624e093e24e893c250893b24f493f250094125149432510946251c94a2523fff0f9094c253894d253c95325249552540952254495725589542560959257095a256c95f25749602578965258496225a0964259c966258c96a25a496b25b096e25bc97025c497325d497421ac3e625cbfff25d897725e497c25e897825fc97b260098125f8982260c98425f49872628985261898b262498c2654988263898d2644999264099326489982650996fffc997266c99d267c99c268099e26689a126949a426989a2268c9a726a09a926a89ab26b09ae26b49b026bc9b226d09b326d49b726e09bc26e49bd26d89ba26ec9be26fc9c027089c421c03e5fffc9c1270c9c627209c727149cc27249ca27489ce272c9cd273c9d127409d5275c9d427589d927709d827689dd276c9df27789e127889e0278c9ebfffc9e627949e727909ec27a89e927a09ed27bc9f127c09f227cc9f727d09f927b89f827e89f627ec9fc27f4a0227f8a002804a0427fca032824a05281ca062820a0c2828a0b2838a0d2844a0f21b03e7284ffff2850a102848a162854a182868a1b2870a192874a1e287ca20288ca24289ca212898a222894a2928a0a2e28bca3028a8a3128aca2d28b0a32fffca3328d0a3528d8a3828dca3b28f0a3d28f8a4528fca3a2900a41290ca422920a472910a462924a4b2928a4e2930a4f2940a522934a512950a56295ca532960a592970a552968a602978a5f21b83eafffc8590f5ca64298ca5d2988a612994a66299ca6829a8a6d29b0a6929aca7029b8a6f29c4a7329c8a7429e4a7a29d4a7e29d8a772a0ca7b29e0a7c2a00a810fa086f2a17fff2a10a822a1ca862a24a8a2a20a7f2a2ca8d2a30a8e2a40a8f2a50a912a54a992a4ca922a6ca962a5ca9d2a60a9e2a68a9c2a80aa32a88aa12aa0aa52a90aa62a9caaa21743d90fbcaab2ab0aa9fffcaad2ab8aaf2ac4ab32ac0ab22ad8ab42ae0abe2ae8ab52adcabc2ae4abb2afcac02b0cac42b08abd2b1cac62b14aca2b24ac8fffcacb0fb4acd2b30acf2b38ad12b48ad02b4cad42b60ad52b58ada2b6cad72b64adc2b74ae02b84adf2b78ae52ba0ae22b9cae62b90aed2bb0aea2bbcae92bacaee2bc8af02bd0af12bccaf521c43ebfffcaf72bd8af82be8af92becafc2bf4afe2bfcb022c10b032c00b012c1cb062c20b092c30b0b2c28b0e2c34b0f2c40b142c44b132c48b172c60b1bfffcb192c68b152c58b1c2c74b1e2c7cb202c84b242c88b292c8cb252c98b282cacb2c2ca8b2d2cbcb2e2cc0b312cc8b342cd4b372ce0b332ce4b3a2cd8b3b2d04b3d2cf0b3e2d00b3f2d08b4321d43ec2d14b462d10b4b2d28b47fffcb482d34b4e2d3cb502d30b512d48b572d4cb542d60b552d58b5a2d70b592d74b632d6cb5e2d7cb602d84b652da4b622d93fff2d9cb662da8b6d2db8b6c2da0b6f2dc0b722dc4b732dd4b792dd8b772de8b7c2de0b7d2dd0b812dfcb7b2e0cb7e2e00b842e08b852e1cb882e18b892e28b8b2e30b8f2e38b912e40b9221c83f22e5bfff2e4cb942e54b982e5cb992e6cb9a2e78ba02e70b9d2e7cba32e84ba52e88ba62ea0ba42e9cba92eb0bab2ea8bae2ec0bad2ed0bb32ec4bb22ed8bb5fffcbbc2ee4bb72efcbbe2ee8bbb2f00bbd2ee0bc32f04bc22f10bc62f14bc72f20bc92f28bcb2f34bd02f30bce2f3cbd42f54bd22f58bd82f4cbd72f6cbda2f64bde2f7cbe12f8cbdd21d83ee2f8bfff2f80be52f70be42fa4be72f98bea2facbec2fa0bed2fc4bf62fbcbee2fc0bf22fd4bf42fe0bf72fe4bfa2ff0bfe2ffcbfb3000bfd3004c04fffcc02300cc053018c08301cc0a3038c103024c0b3044c0d3048c0c303cc133060c203050c173058c193068c1d3070c23307cc213088c1b3078c243094c2a3098c2730a0c2c30a4c2d30acc3022043f0fffcc2e30c4c2f30c8c3530d0c3330e4c3630e0c3b30e8c3c30f4c4030fcc4130f8c433108c443118c45311cc493134c4a312cc483148c4c3138c4f3147fff314cc553158c5b3140c573150c583168c5f3180c613170c5d3178c633188c653190c673198c6a31a0c6931b8c6d31acc6c31bcc7331c0c7131c8c7431d4c7731d8c7831e4c7c31f4c7f21cc3f4fffcc8431f8c7a3204c80320cc823214c883224c863228c87322cc8c3238c8f3240c923244c8d324cc953258c973250c9c3278ca2327cca5328cca03284ca4fffccaa329cca832a4ca632b0cae32accad32bccb232c0cb332c4cb532d8cba32d0cb732e4cc13308cb83300cc53310cc63320cc7330ccca3630d8d3334d8e363cd903644d933650ccc21e43f1332ffff3654d963648d98365cd993668d9d366cd9c3678da03684da4367cda23694da636acdaa36a0da3369cda936b0daf36b4dae36ccdb036c8db1fffccc936d0db736d4db936f8db636f0dba36f4dbf36ecdc136e0dc33710dc03708dc73720dc6372cdc53724dce373cdcd3728dcc3740dd1374cdd23760dd53750dd63768dd73764ddb3774cce21d03ff3773fff3780dde377cde13790de6378cde237a8de537a0de737bcdf037acdec37b8de937b4df337c8df437c4df537dcdf937ecdf637e8dfc37e0dfd37fce0037f8e03380bfff3804e053818e073810e0b3824e0c3820e0a3834e0e383ce123850e133840e153844e18385ce163894e19386ce1c3868e1d3890e1e388ce1f3880e273884e2638a4ccf21703d838abfff3888e2c38a0e2f38ace3338b4e2e38c0e3538d8e3938c4e3a38fce3238d0e3738f0e3838ece4038f4e4338f8e423910e413914e473918e49fffce48392ce4d3948e4f3944e4a3938e533958e4c3950e503954e573960e59396ce623968e613970e5e3980e5d398ce66399ce5f39a4e6439a0e6539c4e6c39a8e6d39bce6b39b8e7239c0cd021dc3f3fffce7439cce7639d4e7739e0e7a39e4e7c39f4e7e39ece8039fce813a10e823a18e833a14e883a1ce8a3a2ce8c3a34e893a3ce8e3a40e913a54e92fffce933a58e943a5ce993a6ce983a70e9d3a80ea33a84e9f3a68e9e3a88ea53a98ea73aa0eaa3a90eab3ab0ea93ac0eae3ad4eb13ab4eb23acceaf3ad8eb43ae4ebb3ae0eb73af4eba3af0cd122003fc3afbfff3afcec13b00ec33b10ec83b08ec63b14eca3b24ec73b30ece3b2cecd3b3ced33b48ed13b40ed43b64ed53b58ed83b68edf3b5cedb3b70eddfffcee33b78ee03b88ee53b84ee83ba4ee63b90ee73ba8eeb3bb4eee3bb0eef3bc0ef13bc8ef83bd8ef43bccef73be4ef53be8efb3bf8f013bf0efd3bfcf053c0cf023c18f003c10f0a3c20cd5220c3f5fffcf0c2208f0e3c1cf093c2cf123c34f103c4cf153c58f0f3c60f113c50f173c70f1a3c64f1d3c84f1e3c80f1b3c8cf263c88f243c94f1f3c9cf29fffc8853cb4f2b3cb0f2a3ca0f353cb8f343cdcf303cc4f323ce4f333cbcf383cd8f3a3cecf3c3cf4f403cfcf3e3d04f433d08f453d28f463d20f473d2cf443d30f493d34f4e3d50f513d48cd22210403fffc8783d3cf533d54f593d40f563d60f573d68f5b3d70f5e3d7cf603d90f613d74f623d94f633d98f693da8f683db0f6e3d9cf6f3db4f723dc4f6b3dc088a3dccf74fffcf753dd8f773de4f783de8f7c3df4f7b3e00f7e3dfcf813e0cf843e18f823e14f893e20f8b3e38f873e30f8d3e40f8a3e3cf913e50f983e48f933e54f9a3e58f993e7ccd321e83f63e5cf9cfffcf9b3e78f9d3e90fa03e88fa13e8cfa53e9cfa63ea8fab3ea4fad3ea0fae3ec0faf3eb0fb43ec8fb33ed8fb13ed4fb73ee4fb83ee8fbe3eecfbc3ef7fff3f08fbf3f00fc13f18fc53f0cfc73f10fc93f20fcb3f34fcf3f28fd03f38fcc3f44fd23f4cfd63f60fd43f54fd73f64fdb3f70fda3f78fdf3f74fe03f84fe33f94fe23f90cd422203fdfffcfe93f98fe73fa8fe83facfec3fb4ff03fbcff23fc4fee3fccff53fdcff83fd0ff63fe4ffb3fe8ffc3ff90004004ffd4008fff400d00440150074023fff4019009403500a403100b4039010404500f4049019404d018405101640710154075017407d01a406d01e4091020408902140a1023409502740a502a409903240b502c40c502b40b8cd722183fe32ed02ffffd03040cd03440d903940d503b40dd03a40e104140f103d410103e411504640fd042411104b410d047412504c4135048415d04a4139058fffd04f4141051414905532f1054414d056416505a416d05c417d05e418105d41850624191063419906741a106b419506941a906c41c106d41cd06e41c906f41d907841d107541c507941dccdd221c401fffd07a41f507b41f907f420107c420508242150864211088420d087422908b422508c423508f423909342490944245097424109a4255096426d09e427d09cfffd099426109d42810a442890a342950a142990a742a10a942a90ab42c10ac42b50ae42c50af42d10b242cd0b642d50bc42dd0b942e10bf42e90bd43010bb42f90c1430d0c44308ce22224402fffd0ca43190c5431d0c843250cc432d0cd43410ce433d0d143490d343510d543590d743610da43810d943710e1436d0e243750de43910df43990e343a10e5fffd0e9439d0f043ad0ea43b50ee43b10ef43cd0f143d50f743ed0f243d10f843f50f643e90f943f90fc43fd101440910444011034419105442110b441d10a443510944391114430c992230405fffd10f444111b44491144459113445d1194471115446111f447511a44891234495124449d12644a512844a912b44b112d44c112e44bd13344c5134fffd13544dd13244e113944d913d44f113a44ed13e44fd1404505142451914445151494529147453514c452114b4539152454514f454d150455115745551594559158456915d457915b4584ce6222c404fffc40a457d1604589163457116745a5164459516645a916845b916b45b116d45bd17045c517345c92104849215484521348652144859217486121dfffc40045d121a486d21e487121f488522048892234891226489522848a922748b123248a522f48b522e48ad23048cd23448d923148dd23848d523b48e923948f923d48fd242490124345d4cd822344064913fff3359246491524148f12474921249492924b493124e4935253494124f494925449612554945256495d259496d25d497925a497125f4981262fffcce3498d2644999261499526749a126a49ad26c49a526d49b927049bd27149cd27249d927849d127a49d527c49dd27949f927b49fd27d4a012824a052834a112854a192874a2528845d8ce7223c407fffd28a4a2d28c4a3928d4a3d2924a412964a4d2914a552944a612974a6529a4a6d29d4a7929c4a7d2a14a8d2a04a892a44a992a54a9d2a84aa52acfffd2ab4aa92ad4ac52b24acd2b04abd2b44ae52b54ab92be4ad92ba4add2b84aed2bc4afd2c04b092bd4b112c54b0d2c64b052c94b212ca4b2d2c74b412cf4b352cc4b492d74b452d845e8ce5224840933a3fff4b4d2ce4b512da4b592d54b752dc4b652de4b852db4b812e34b912df4b952e74ba12e24b992e94bc12ee4bcd2ea4bad2ed4bb12f24bbd2f533b3fff4bc52f44bd92f74be52f84bf52fc4be92fb4c092fe4c0d3004bfd3074c113014c153064c2130b4c2530c4c3530a4c3d30e4c413114c493134c513154c593174c653184c6d31f45e4ce9223840cfffd31a4c7131e4c813214c753264c893234c913254c9d3294ca132b4ca932c4cb932d4cc132f4cc53324ccd3394ce93354cd13364ce133b4cf133efffd3374cfd33d4d053464d093434d113404d153494d1d34c4d213504d2934d4d3934b4d453554d3d3564d493544d5d3534d6135d4d693594d7d35b4d793644d893604d8535c4d8d36545e0cea22444084d9bfff4d9d36a4da13694dad36c4db53704dbd36e4dcd3714dd53724dd13764ddd3784de537a4ded37c4df537e4dfd3824e013814e0d3864e11385fffd3884e1d3894e2d38e4e4138a4e3538f4e4938c4e453934e613944e5d3954e813994e6d39a4e753964e7939c4e7d3a14e8d3a44e953a24e993a84eb13a74ea53aa4ebd3ab4eb93b145dcceb224040b4ec13b3fffd3ad4ec93b44ed53b74ee93bc4ed93bb4ee13b94ef53be4efd3c04f053c44f093c84f0d3c54f193c94f1d3cb4f313cd4f393cf4f293d14f413d54f4ffff4f513d64f6d3d94f5d3d84f713da4f753e04f493de4f7d3e44f953e24f993ea4f8d3e14f9d3e94fa13eb4fb53ec4fb93ef4fc53f64fc13f24fd53f34fd13f74fe53fa45ecce4224c414fffd3f833bd3fb4ffd3fe50013fc5005403501140250193fd50394075015408502d4115029409503d40c5035410504d412505941b5051415505d419fffcced507141a506141d508141e507d4225091421509542350b9427509942950ad42850b142a50b543150d142f50cd43750e543250e143a50c143550ed43650f143e510143d50fd44145fccf0225c40efffd442510d44445f1446511d448512544a5131445513544b5139451513d4505151452514d455515d4595169458515945b517145d517945f518146245f7fff51854635191466519d46551a946951a146e51ad46c51bd47051b547251d947151d547351e947451dd47951e147b51f147d51f948051fd483520548552094875211488522948645f8cee2288413fffd48c522548e522d48d524d492523d49052594915265495525d494526149a527149b527549f52794a052914a252954a352a14a152994a752a54aa52ad4adfffd4af52c14ac52b94b252d14b152d94b352f54b752e14ba52d54b952f94bb52f14c352fd4c053094c153114c553194c753294cb53214cc53254cd53394cf53414d1534d4d24600cf3225040f33c5189fffd4d753554d4536d4de53594d853654dc53694e053854e2538d4e4537d4dd53954e6539d4e853a54eb53b54ea53b94f053b14f153bd4f2462d4f7fffd4f553e54fa53d0c9853d94f353f14f853ed4fd53fd50253f9503541d500540550454215055419509542950b5435513543d50e543151054515125445515545d51854715164620cf4228c40d5469519fffd51d546d51e5481521547d5235491522549d52b549952554a552854a952c54bd52e54b553154c153354d553254e953454d953854f5537fffd53b54f154054f954154e553f5509544550d545551954b5521547552954d552554e5531550553d551554d552555155755595585555559556955b557155e558155f558d56155895644634d052290410fffd5675575568559556655a956955ad18f55b556c55b957155cd56f55d1572560157955c157655d557b55dd57855f157e55fd57a55f5581560d584fffd18c561558756095885625586562958b563158d563d5915641593564958e566959556515965661597566559b567959d567159f568d5a756995a856a95a956ad5ad56c15ae56bd5b14628d06229441256cffff46455ac56c95b456d55b756ed5b656e95b856e55bd56f95bf56f15c057055c2570d5c557215cb57255ca57355cc573d5ce57415d257515d1fffd19657555d757655d357595d857695db57715dd57795df57855e357895e057915e757a15e657a95e557a55ef57b55eb57b15ee57c15f257d15f157dd5f657cd5f557e15f95a555fa4640cf622644155a5bfff5a5d6945a6169a5a7d6995a7169b5a756a25a796a05a8d6a15a916a75a956aa5aa16a65aad6a95ab56af5ab16b05ab96b25ac56b55acd6b65adffff5ae16b95aed6bc5b056ba5af96bd5b016bf5b096c35b116ca5b156c65b1d6cb5b216cd5b396d25b316c95b3d6d05b4d6d45b5d6d15b616d95b696d55b6d6dc5b896de5b8d5fd4638cf2229842157effff5b7d6e05b756e15b9d6e65b956e45ba16ec5bb56ea5ba56eb5bc16ef5bb96f15bc96f55bd96f35bdd6f45be96f95bed6fc5bf57005c056fefffd6ff5c0d70857f97055c197025c117095c1d70d5c2970c5c2d70e5c3d7125c417165c5171b5c5d7135c457155c617195c7571c5c797215c7d7205c997225c8d7255c9d7245ca15fc4648cf5229c41efffd72b5ca572d5cb17315cb972a5cbd7305cd17325ccd7375ce17365cd573b5ce573a5cf573f5cf97415d197405d097435d1d7455d117485d297495d2d74c5d37fff5d397505d3d7535d457545d557565d5d7525d657585d6975b5d717615d8175d5d7d7645d997655d8976c5d8d7675da576f5dc17685dc576a5db976d5dd17735dad5ff4650cf72254411fffd5c65dd57725de17795dd97775de977b5df177e5df57815dfd7835e097855e117865e1d7885e2578a5e3178b5e3578f5e397905e497935e5179158017955e5d7985e59799fffd79a5e7179d5e8179f5e6d7a15e797a65e8d7a55e917a75ea57aa5ead7ae5eb17a85eb57b05ebd7b25ed57b75ec57b85ed17ba5ecd7bb5ee57b65ef55c7450ccbd20ec3b7fffd1935ef17c15f097be5f197bf5f017c35f157c85f257c75f297cb5f317cf5f417cd5f397d25f457d35f517d55f5d7d65f617dc5f797db5f657ddfffd7da46557df5f817e35f897e45f957e85f857e75fa57ea5fb57ec5fad7f05fbd7f15fb97f25fcd7f55fd97f45fdd7fa5fe17f95fed7fd5ff17fe60118035ffd80160098006019601465cd0922a04226017fff6029807602580b603980f60358116041814604980c604d816605d819606181a605581c606d82160758246079822608d820607d82560a1826fffd82960ad82760b982f60b183160b583260c183660d183760cd83860e983f60e583560ed83c60f583e6101845610584961198426129844611d848610d84b614584d613985061496104664d042268420fffd8554669858614d854613d8566165857617185d617d85a618d85e6195860616d8616199862619186d619d86a61a186961ad87061b186f61c9871fffd19b61dd87361d187661e587561e187d61ed87c61e987e620187f62058836211882621588b621d886622988c622188962358916239899624d892625588f62698966261894625d6034660cf822a441f6273fff626d89d627989f62898a1628d8a062958a662b98a762918a862a58ad62ad8ac62bd8b062d18aa62d58b162cd8b662e18b762e58bb62f58befffd8bc63018ba62fd8c163098c363158cd63118c763218c963198cb63298cc63498cf63398d563598d063458d363618d963698db63718d763858de63758e0637d8e3639d8e2639560c4670d0b22a842363918e663a58ecfffd8ea63a18ee63ad8f063c58f263b58f863cd8f463dd8ef63e98f563f18f963ed8fd63f990363fd901640190664119026415909642190b642bfff643190e641d914643590f6445912644d910645591a6459917646d91c646591d6479920647d921648d9246489926649d928649592964a992c64ad92d64c192e64c960d4690d082258416467592f64c593364e5934fffd93564dd93664f193864ed93d64f9941651194064fd9436515942652994765259466531948653594f654194b6539954fffd95146799556549953657595e655d9566561959657d95a656d9626585963658196465a1967659996c65ad96565b596a65a597165b996f65c197565c997365d997765e597a661160e467cd0a22ac424fffd97465fd978660597c66019836619982662598e662d9856621990663198a661d98d6651993665598f6645992665d99a6659999666199b667199dfffd9a166799a2668d9a4669d9a5667d9a966999a866b19ae66bd9aa66c19ab66c59ad66c99ba66d19b366d59b866d99bb66dd9bc66e59bd66f99bf67059c467019c867199c967156144680cfb22b4425fffd9ca671d9ce672d9cf67459cc67419d767359d267559d367519d967599dd676d9d867699de677d9dc67819e167899e567a99e6678d9e867a59e7fffd9ed67c59eb67c99ee67b19f067e19ef67d19f367d99f567dd9f967ed9fa67f59ff67f19fe6805a006815a02680da07682da086811a0a6825a0c6835a0f6839a116841a12684d60f46a8d0d22b0426fffc427670d5c46851a176861a1c6855a166865a1a686da1d687da1e6881a25688da2a68ada2d68c9a2c68bda3068b9a3168e1a3368d1a3668d5a3910a3fff68f1a3768f5a3b5845a3e6901a3f6909b1a6c71a3a6c61b196c6db1e6c7db1d6c85b246c89b236c81b256cadb296cb5b266ca9b276ca1b2c6cbdb2e6cc1b316cc9b37691161346b0d07231042a6ccffff6cd9b356cd16026ce5b386ce9b3c6d05b3b6d01b3e6cfdb4f6cf5b426d15b446d25b436d19b486d1db4b6d29b4c6d39b4d6d45b526d4db505859b556d5db54fffdb5b6d61b566d65b5c6d69b5e6d75b626d7db616d81b646d8db656d9db696d99b686da9b6b6db5b6f6db1b716dcdb6e6dd1b706de5b776dc9b756de1b7669056054608cf921f43f9fffc418343d1a16df1b7b6e0db7d6df9b7f6de9b806e11b826e15b816e19b876e21b896e41b8d6e2db8a6e39b8c6e3db946e45b926e4db966e5db98343842b6e57fff46b9b9b6e65b9c6e69b9f6e75b9e6e9dba06ea1ba46e85ba26e99ba36e95ba96eadbae6ea9bac6ebdbb16ec9bad6ed5bb36eddbb06ed9bb46ee5bba6ee1bbb690d6124688d12226c4176917fff6ef16176ef5bbf6935bbe6f01bc26f05bc36f15bc66f11bc96f21bc76f2dbca6f35bcc6f41bce6f3dbd16f4dbd26f51bd76f55bdd6f61bd6fffd61d6f71a496941bd96f69bde6f81bdf6f6dbe16f89be36f91be66fa1be56f9dbe96fa9bec6fadbee6fd1bed6fbdbf06fc5bf36fc9bf66fd5bf86fe5bf76ff9bfa6ffdbfb691961946acd1822c4429693ffff6ff5bfc700dc007005c027011c067015c0a701dc0c7025c0b7021c0d7051c0f7039c117041c15705dc167049c18704dc197071c1e7069c20fffdc1f7089a4b7091c1b7075c21708dc2770a1c297095c2a70b1c2b70b5c2670b9c2f70c5c3070c9c3570cdc3670e5c3470ddc3870e9c3e70fdc3b7101c4170f1c4370f5c48693961846b4d1022b842d7111c42fffdc497119c477135c4a712dc4c7115c4e7141c53713dc517151c527159c557165c5a7161c5e715dc5b7181c5c717dc617175c62718dc647199c68fffdc69719dc6571adc6a71b1c6d71bdc7071b9c7271c5c7671d1c7571ddc7a71cdc7871edc7971f1c7f71f5c8171f9c837219c807209c887215c8c7211c89721dc8a694961546c4cd922bc42efffdc90722dc8d723dc947239c937245c957249c99725dc967261c9b7271c9d7269c9e727dca1728dca27299ca07295ca472a5ca872adcaf72b1cadfffdcaa72b9cb072c5cb372c9ca772e1cb472d5cb972ddcb672edcbd72e9cbf72f1cc27315cbe7305cc0730dccd7319cc87329cc97331cc7732dcce7311ccf7345cd07349cd4693161a46bcd1122c042cfffcd0c688561b5871a55734dcd67355a51735dcd87365cdd7369ce57371cdf736dce07379ce47385ce273bdce673a1cea738dceb739dcf073b5ce9fffd62f5879a5333e9a546959cec73c9cf373b9cf473ddcf873e5cf573edcfa73c5cf673f1d0273fdcfd73f9d08740dd007405d057419d0b7411d077435d097431d0e7429d0f696562e46c0d4a2318440fffdd107445d127455d137451d16745dd197469d18746dd1d7479d1c747dd207485d237499d227491d297495d2774a1d3674a9d2c74b9d2b74b5d3074cffff74bdd3574c5d3274ddd3874e5d3a74d1d3c74edd3e74fdd4074f5d427505d44750dd487515d46751dd497529d4d7531d4f752dd507539d51754dd527559d597551d55695d63046c8d1322cc44222cbfff6961d577571d5a7561d5b7575d62757dd667581d5e7585d637591d6a75add65759dd6875a5d6c75b5d6e75c9d6f75c1d7175d1d767601d772321d75fffdd736979d7875e5d7a75edd7d7611d8275f1d7e7605d7f7629d837615d86761dd89762dd8d7621d8c7639d90763dd927645d94764dd967665d987655d977669d9d696963346d4cfd22dc42f46d3fff696dd9b768dd9c7679da1767dda07691da27695da6769ddab76a1dac76a5dad76b9daa76bddb076c5db376d5db676dddb876c9db476e9db9fffddbc46cddbd6971dbb76fddc1770ddbe7701dc27711dc57719dc77725dca7745dc87731dcb7735dce773ddd2774ddd07759dd97751dd7776ddda7761dd57779ddd7789ddc697563146dcd162314441fffd1b958c9de4777dde5778dde6779dde877a5deb77a9def77b1dee77b5df277c5df377c1df477d5df677dddf877e5dfa77eddfc77fddfd77f9e01fffd6347819e007809e0478211207825e05781de0a782de0e7841e11783de0c7835e137849e15785de1b7859e197869e147861e1c7875e1f7881e1e788de2178ade247889e26698163746e0d1422d4431fffde256985e2778a9e2878a5e2d78b9e2f78c5e3278c1e3578b1e3478cde3678e1e3978ede3a78dde3e78f5e3f78f1e407909e467905e437911e47fffda637929e457925e4f7921e4c792de4d7941e51794de547965e557939e577959e527961e5b7969e5d797de607971e5e7985e65798de627999e64799de6879a5e6a79ade6c697d63546d8d4f232c44779b5e6e79c5e72fffda6279d1e6f587de7579cde7679c1e7779e1e7a79ede7979f9e7d79fde8079f1e847a09e877a05e857a0de8a7a21e867a25e8cfffda647a2d6227a35e917a49e8e7a3de947a41e957a5de967a61e937a79e9b7a65e9f7a75ea07a69e9c7a85ea27a8dea57a91ea77aa5ea87aadeaf7a99eae7ab1eb17ac1eb2699963646e8d1a231c443fffdeb47acdeb77ad5eb67ae1ebd7aedeb97ae9ebc7b01ebe7b0debf7b11ec57b05ec67b2dec87b09ecc7b39eca7b25ed17b1ded07b51ed37b5ded5fffded67b65ed27b61eda7b71edf7b6dede7b75ee07b85ee47b8dee57b89ee67b9dee87ba5eea7badeed7bc1eef7bb9ef27bd5ef37bd1f9e7e8df9c7e85f9f7e81f9d7e95ef769a163846ecd482324444fffdfa25881ecd7e91fa67e9dfa87eadfa97ebdfaa7eb5fae7ec1fb17ecdfac7eddfb27ed1fb67ed5fb87ee5fba7eedfbe7f05fc07f11fc77ef5fc27efffff7f0d6217f15fc87b3dfc67f39fd07f29fc97f31fd27f2dfcf7f35fd17f5dfd37f59fd57f51fd97f69fd87f6dfe17f75fdc7f81fe57f7dfe27f8dfe67f9dfe87fa5ef669a963a4730d502330448fffda6e7be5ef87f91fea7fb1ff57fb5fee7fbdff27fadff17fddff47fcdff07fd9ff97fe1ffc7ff5ffb8011ffe7fea0027ffe0018016009800e006fffdefa801defd6996008802a00c802e00d803a010804600f804a014804e015805a018805e019806e01d807201a807e01e808e02080860248096026809e02880a602b80bdefb69a563946f4d522338445fffd1a3689e02a80b5efe80c202e80b203180ce03280da03580d203780e203a80e603c80ee03d80fa0408106042810e045811a03f811e049812204a69c91d37bfffff813204b813e04d814204e814e05281620518152059815605b816a05d815e060815a05c817a05f81920638186062819606a81a606781ae06c81ba07081d5f0069bd6234694d152270419fffdf037bf206881b5a747c0607181be07681ca07381d207781e207981ea07c81f607b81fa08081fe084820e0828206085821a087823208a822e089fffdf057c59a24823df02823608e824a0908252098824e091825e09c825a095826a09b826609d827a0a382860a2827e0a082920a6829e0a882960a982ae0af82b20ad82c5f1469c163e473cd4d2334449fffda717c5d1d582ce0b082ca0ae82da0b482d60b982de0b882f20ba82ee0bd82fa0bf830a0c483060c3831e0c0831a0c983160c8832a0cb83360cefffd1ce69cdf15833e0d583460d2834e0d683520d0837a0d8836e0d783720d9837e0da83820dd83860e3838a0e4839e0e8839a0e583aa0e983be0ec83b60f283ae0f083d1f1969d563c4750d56234844afffccbe3368cde33f8cdb337ccfc3464d173474d1b34ecd1c34e4d2134dcd3634d4d3434ccd3234c4d3034bcd2e34b4d2c34acd2a34a4d28349cd26352cd4cfffcd203404cdc32fcc9b31ecc5930dcc152fccbd12ebcb8d2dacb492c9cb052b8cac12a7ca7d296ca39285c9f5274c9b1263c96d252c92983c60f383de0fc83d5f1b69dd63b4700d3c22e0433fffe0f683e1f1883e60fb83ea0fd84160fe84020ff84061028412103841a109842a107842e108843210d843e10e84561128446113845211684661177c6bfff846211a846e11d8472121848211e849e11f849212284a212584a612f84aa12684b212d848e12b84ba13084c613384d213584e213984de13b84da13c84fe13a84f9f1d69d963d4734d492328446fffdf1c850613d8512142850e1478502149851a14a8516148852e14c853e14d854214e855e1528546153855615c856215a856e159857615f857a156fffe16085861627c1a1668596163859e16a85a216985ae16d859216c85c217185be16e85d217385ca17585e217785e617a85f617e85ee180860617c860a18385fe1848625f1f69e563f4758d51234044c5893fff8629f21778618d7c8e185861a188861e18e862e18c863e19286421918652196864e195866619a865e19e866e19c86761a0867e1a286861a37c821a5869ffff5825f0886a21a686921aa86a61ab86b5de086be1ac86d61ae86c21b186ca1b486ce1bc86e61b686ee1b786f61b886fa1c086fe1c1870a1c387121c6871df2269e96254698d1e227841afffdf1e7c961cc872e1c587261cf872a1c887361ce87461d287421d387521d887661d5875a1d7876a1dd876e1de877e1e387821e187921e287961e6fffdf267c921e787a61e887aa1eb87b21f287b61ee87be1f387c21f687c61f487de1f587ee1f887e61fc87fe1fa87f620088062028812207881a2038816208882a2098831f2769ed6414740d53233c44bfffd651882e20d883e2128846210883a2148862215884e216885e21a887a21b887221f886621d888a22388862248896226889e22988ba22a88a222b88b3fff88c223288be23188cd5a088b623588d223888e623688ea23788f223d88ee23e890224188fe243892224789122458926246892e24a8932250893624f893a2528945f2a69e1643475cd54234444d894ffff59422547ca2255896a25b8962259895a257897225e897e25d89822628986266899626389a226f89a626d89aa26b899e26e89ca27489b2270fffd65289c62737cb627589da27889de27a89f627989fe27b89f227e8a022888a2628a8a3a2968a3228b8a3e2908a362918a562948a4a2938a622978a6629b8a7a29d8a69f3a69f56534760d552358452fffda7f8a7e2a18a722a08a8a2a38a922a58a9a2a78aaa2af8ab22ab8ab62ae8ac22b18ad62b28ad22b68ace2b88ade2ba8af22b98aee2be8af62c0fffda7e8afe2c18b0a2c38b122c58b222c78b1a2c98b3e2d08b322cd8b2e2ce8b462d38b4a2d48b5e2dd8b562da8b622d98b5a2dc8b6e2df8b7a2e08b922e18b8e2e28b9df366a016564744d6b239c4638b962e88bae2eafffe2e98bc22ee69f22f28bce2f48bbe2f18bda2f88bd62fb8bde2f98bea2fc8bfa2fd8c022ff8c0e3018c0a3068c12420908e421fffda90909242590a2422909e30790b642690ae42990c642a90b242e90c242f90ca43490ce43590e243a911643690de43b910a44390e64469112447912244a912644c8c15f3b6a456544768d5a2360454fffdf297cf22e68c22309912e44d9142452914644f913a454914e4569162457916a45991724649156465916e466917646791a246991aa46b91b246dfffdf378c2a46f7c1247191ba31091c22ed91ce47491ca47591de47891fa47691ee47a91e648691f247f91f6488921e48b922a489923e483918643f923248d923a4908c49f386a4d6554764d5c23a4465688bfff6a51a48691da83699da9269b5a826a55a966a61a9a6a6da976a71a9f6a75a996a79aa06a89aa16ac9aa36ad5ab86ad1ac16acdab66addad4fffdaba6af5aa46a15a6c6929a2868199e467099a065ed95c64e991863d98d462c989061b984c60a98085f997c45e897805d7973c5c696f85b596b4924e491924a4958c51f396b5d65747b8d6a239844e5813fff6a056066a1da848c4e494925a3158c5e4978c5a49a9272498926649b927e49e92824a192964ab92a249d92a64af92aa4ac92b64ae92ce4b15961ad95911aacfffdad68c6a3188c464b092d24b28a0a4b592da4b792e24b992f64bb92ea4bc92fa4bf93064c0930e4ca930a4c7932e4cc933a4cd93424cf934a4d18c6df0e6a256074604cff21ec3f7589a31e7cb9aa5fffe4d58c724d4934e4d68c664d8935e4d9936e4da93764de93724e0937e4e293864e593b24e4938e4ee93a64ed93be4f193ca4f3fffe3217d056296a2e31d8c7e4f093d24f693de4f893d64fc93ea4f993ee4fd940e4ff94025029406506941650b941e50e93fa504943e511944a510944e514945e5158c81f5a6b5565a47bcd6d23b4469fffdad869ac4626aaa3238c92518945a3228c96519946a51c947651b947e520948a52594a251e94865239492529949a52794c252d94ca53194de534fffdadb10d1aa78c99ab98c9e32894ce53694f25358a0653a94e253b94e653d94fe546950653e9502545950a544951e54f9522549952e543952a553955e55295525588cc9f5c6b69659476cd57234c44ffffdef18cd5a868cd2555589e556956655a958655b957255e958a55d959255f958e560959a56595a256a95ae56795a656c95b657195d257995d6576596e3378ce3fff6b79f0795f657795ee57895ea57e95f257f960a581960e585960258b961a584961e58a962258d9632593963a589963e59696628a4965e59b966659c8ccdf326aa1628469cd1f227c41bfffda8896763398cda33d966a59f968a5a1968259e968e5a4969a5a5969e5a996b25aa96ae5af96b65a896c25b196d65ae96e65b896ea5bd96ee5c2fffe33a8cf25bf6a2a5c096fa32c97065c4970e5c696f25c597225c797265ca972e5cc973e5cd96ca59095ba54c94aa508939a4c4928a480917a43c974a5d0a2965d18cf9f446b8167547c8d6e23a8466fffdaab8cee33f46fe340974e5ce97525d7976a5db977a5df97765e397725e9978a5e197925e597b25e697825e797ae5e8a2aa5eaa29e8a9a29a5ed8c351e0fffdaa98d0634397ba5f097c65f397ca5ef97d65f697d25f997fe5fd97f25fe980260398066029812605a326608981a8cba3328eaa31a8a8982a607a31e6098d19f3d6b1164046f0d3822d04308d13fff7cfa3477c2660c8d2660b983e60d983a6129842611984e6159852617986e618985a61e9886624987e6209896623988a626989e62c98a26297d66342fffe34a7c3234b98ae62d98aa62f98c262e98ce63198da63598de63298d263898ea63d98e6640990a644990e6419926648991e645991a64a993264b993664f8d21f3f6af164246f8d3a22d84327d77fff9939f589942652994634e994e6559962656995265b9972659995e65a998e65f999266299a2667999a66599b28e9a3b68eba3b28eea4328e8fffdf6099bdf2c99a666a8d1666b99b667099ba67199ca67499ce67699e667799d667c99e267b99f667a9a06685a4368c89a1e90aa42e8f2a32a8ae9a2a68ba43e6898d41f676b7167347c0d6c23a04648d32356fffe6869a363549a3a6849a226908d5e68f9a466929a5268c9a4e6959a5a6989a6a6979a6669e9a6e69f9a8269c9aae69d9a8e6a79a9a6a8fffe34d8d563599aa632f9ada6aa9ab26af9ab66b09aba6b29ac66b49ad66b39ade6b89ae66bc9aea6bb9afe6bd9b266c89b328ab9b366cb9b3a8aca2be8b0a4ca6d18d6df5b6bd967247d0d7023b0468fffc89d6a9a6cf9b29f2f9b426d2a2b68b1a2ca8b3a2da8b4a2d68b8a2de8bba2e68bca2f68cfa30a8baa2fe8bea3368cea34a8d0a34e8d4a3568d67de9ae2fffc8989b4e6d5a3626d69b5e8d1a36a8dba35e8dca3668dda37a8e0a37e8e4a3c28e1a3be8f3a3da8f1a3d28f5a3e28faa3f68f9a3ee8f7a3f2901a4b66d98d69f426aed6454704d3d22e4435fffe3587d7daf78d766dca3fa6d49b626dba3fe900a41a910a40e902a44690ea44a913a452917a466918a45691ba45a91da47291ea46ad28a482d29fffe35c7d0e35e6a366dfa4866da9bb66e1a47e923a492922a4a2925a4ba931a4d292fa4b2933a4c2935a4da937a4e293ca4ea939b4cad4ab532d2aa4fedb0a4ee6ec8d81f7b6be167747ccd6f23ac46735c51f5fffe3619bba3519b766f0a4f66f19bda6eb9bca93e9baa941a512943a502942a516946a52a947a53a950a53e951a54a954a54e957a556956fffcd4e8d9a35f474a6c19bd26ef9b8e6f79bce6f59be295aa562959a56e95da57e960a57a95ca586964a596963a58a966a59e96ca5a2969a5c6970a5d6d6ca5ca6f98d89f5e6be967447dcd7323bc46bfffdaf99bea9739bee6fea5d2976a5de979a5e297aa5ee97da5f297fa60297ea60a983a616986a61298aa606987a652995a62298ba64e996a63a99bfffe6fc6b0e997a6267059bf6992a66299ea672999a66a99da67e9a1a68a9a3a6929a0a6969a6a6a29a9a6aa9a7a6b698da5ae949a49e905a38e8c1a6bed4fa6ae70d8d91f616bf167b47c4d7423c046cfffe365597965c6b763638da26dea6c26e48caa6e29b9e9b5a6b29b4a6da9b9a6f29bba6ea9b7a6e29bda6fa9bfa7069c3a7029c7a70a9c4a7169c859dbfff6af962a8da66e08d3e3789bfe701a7267008a1e9c6a72a9cba7369cca73a9d1a7629cfa7669d7a75a9dba76a9dca7769dfa7869dea7829e2a78ed54a79270c8dd9f626b8d65f4770d5823504508dde9d2a797fffa79e703a79a9e89c3e9e9a7b69eca7ae9efa7ba9eaa7c69f0a7ea9f8a7ee9f3a7f6d4ba7d29f9a802a02b4b69feb4ae9fcb536d6dfffe710a7fea018deaa03a81e711a81aa04a822a0ba826a0aa832a10a836a0fa846a05a83aa12a856a1aa85aa13a876a1bb642d6fa87ad6eb53ad2ca87ed70a87270e8de5f7c6bed67c47e0d8023f04788e01ae67d8ffff9c4e714a882a219c56712a896a22a88ea26a8a2a29a892a2aa8b2a27a8b6a2ea8cad8ea8aea34a8bea30b646d8fb64ad98b6cad937dfffff6afe37c9c5e716a8ce71b9c66a31a8dea3ea8d6a38a8f6a41a8f2a3fa916a44a90ea40a90aa47a91ad71b4badb4b6c6db6b6531acb5431adc6badb5a9227188df5f646b7d6624778d5b235c4537cc636afffe37b9c6a71f9c72a4c9c76a49a92ea4a9c82a4da93ea4ea942a51a94ea56a94aa59a952db3a97aa57a956dbab7d2dd2b756dd3b85edf58db3fff8df9f2b9c8671e9c8a7239cd6a5fa98aa5aa992a60a996a63a9aaa61a9a2a66a9a6a6da99eaa4aa0aa6cb862df6b752dbbb666d77b556d33c73ae20a9ae7308dfdf666b8565d4774d592354451fffe3827d1672e9cc63819ca2a6fa9baa71a9daa70a9caa73a9d2a75a9e6a78a9eea80a9dea81b75add7aa16a7caa12dd8b772df7b7e6e16b86ae19fffe3837d1e72f8e12732aa1a733aa0ea87aa22a89aa2aa8baa32a8eaa36a8faa4aa90aa46a93aa5aa94aa6ae38b872dfbb766db7b656d73b546d2fc6c2e3aaa627378e6df7e6bf567e47e8d7623c846efffd6789cd23989ce27369d46a979ceaa95aa66a9baa76a9eaa8aaa6aa8eaa7aaaaaa5aaa2aa9b776e1daab6aacb8eed72b86ee39b976e3cb96ee5afffd6608e6a7399cf273e9cf6aab9ceeaaeaabeab0aacaab3aad2ab7aae2ab1ab16ac4ab1aac8ab1ee5fab26e42b88adfab77adbcb66ad76b55ad34c73ee5cab2a73f8e19f7d6bfd67947f4d7923d44718aa51df9b17fff598e6c29c926c09c966be9d0a7269c9e7409d067439d1e7539d167449d427529d527599d567569d6e75c9d5e7699d6a75e9d7e7724813fff8cb67589dce7759dd95a19dde75d9d2e7299c126e59b0e6a199fa65d98ee61997de5d596ce59195be54d94ae509939e4c5928e481917e43dc7c6e3daba27748e65f686b91661478cd5f236c4579dea3877c2ffff8e22778ab32acdab2e779ab3ead0ab4aaceab52ad1ab5ead3b5e2e21b4c6e64b8fae5eab5ae60b996e44b9f31f4b9fae7dc7c31d08e2677b7d0239cfffe77eab5677cab66ad8ab6aadcab6eae6ab7ad53ab9ed58ab76d36b6fad7ab782e81b986e43b892dfec7cf234b6731f2c74b1afc8daf6bad3277d8e15f0a6a31608460cd0021f03f86ba1f65fffeaea9cae77f9e02ae9ab7eab6ab8aaebabbaaecabceaf0abbeaf4abc6df8abb6e7fb7fee80abcaaf5b8fee68ba0ae86bb0eec2ba0eec07e13fff6b027819e1eaf6ab86782abe2afbabdeafaabf2b08ac26afdbdb6b0aac2eb0dac32b13ac3ae89b99ee45b88ee00b77edbdb66ed79b55ed35c95aec5ac3e7838e7df696b9d6654784d5d2364455fffe39d9ee27b69ede7849ee6b11abe6b12ac52b17ac56b10ac5ab1cac62b19acaee02bbbee46bb06eecacaad52ba1eee8bb2aee6bb12ee4bb8eee29d23fff8e8a7889eeab2d9eeeb2f9ef2b2eacb2b30ad36b4fad3ad30bb9ed3bad46d74ad4aec8b576e84b98ae40b87adfcb76adb8b65ad75b566d37c6e6ee5ad5a7bd8e79f6a6ba96664788d5e2368456fffeafeaccab01acd27bead4eb509efeb54ad56b58ad6eb70b686e01bb1aecbbb1eeccbba6f05bbb6f0ebbaaf04bc1ef08bc1b1fdc857214c84f2129f6eaffac76b57fffeb33ad66786ad72b5eadbab5dadc6d38b56ad7cbdc6ddbb4fadb9bbaeec9ba17235b98ee41b87edfdc95f238b65f1f5c7471b1c85eeeeadbe7d88e29f0d6a3960a4610d0221f83fafffd62b9f023539f067c39f227c2ad6ab31ad82b61ad8ab72ad92b77add2b76ad9ab73c87eb75afdadc0b5fed82ade2d7bc74f216c8df239c96725b9d816649e33fff9f167c48eeab00aad67d9ac6ab7cadf6b7aacd6b67adeeb90ade6b91ae4eb9bb573258afe2d3ab5fadc2c90723cc86b1f8c75b1b4c97af09ae4a7dc8e85f346abd62c46a0d24228041c5a23fff65f5e038a0e2858a12702ac82706ac8a7079c26b21ac0eb1eac8ed60ac7eb96c98eb97ae52d9eb70f25ab676e47c9f727cc9ef27ac9e7278fffd6677db23718e3e76a8e827859f1a7faace2ba165fab7eae56b9eae62b9dae66d39aecadbfb56f29ab5f6d9fca02e48c97f23dc86f1f9c75f1b5ca06e66aed28618e91f806bf967a47d8d7223b846afffe3bb9d1a3dd99fe7629d267899d9a7619d8e7679d9678e9f2678b9f3278a9f3e7da9f7e7e09f7a7e29f867e49f8e7dd9f9a7e59f9e7e89fa67fbfffe7eb8ef27fd9ffa7ea9f1e32b9e367649d3672d9c2e6e99b1e6a59a0e66198fe61d97ee5d996de59595ce55194be50d93ae4c9929e485918e441cc02ef0ae727fc8f71f876c0167f47ecd7723cc46f8efeb80ae6aba6ba22bb3aedabb5fffebbbba7abb8ba7eea0ba8aea1baaeea3ba2aea6c76eea7baa6ea8ca6f2e6ba96ea4cb8f29ccb872e0cb7f2defffebb7ae7ebbaaee6b65b602329b57abbdaf52d3cb682de4b81ada2bdaae28b712f0abbd2ecdba3b304b9b2e4aca7727ec97323ac8631f6c7531b2cb8aeaaaf5a7ff8f79f836c0567d47e4d7523c446d9dc7fff9dbd6819db674a9dae7ec9fc67689fbe7ee9db27cb9fb67f09fca800a00a803a012801a01e81da07281fa07a844a0fa821a082827a0fe882fffe864a10e822a0167f59f295a49e3e7709d3a72c9c2a6e89b1a6a49a0a66098fa61c97ea5d896da59495ca55094ba50c93aa4c8929a484918a440cb92f6caefa8608e99f826c0968047f0d7823d04707d19ac5fffe3a58f02824ae82bc2aef2bbfaf0ede8b4f6de6b796f0cb78ede2b786ecebc2ef0dbdcaf0fbe56f6ebdbef92be46f90bdc2f8ebe36f8c6c0df81fffe3a38f7ebd5a18abfbafdeba2b1fed5fb606ce5b79eda3bdcee4bb706f10bbdeed5bab2e91b9bee4db8aee09b7a6dc5b696d83b586d3fcc0af8fb2868418ef5f4a6b25647470cd3f22ec4377d25f4c9f42ac0aafffffaaf6abcaaeeabaaae6b26ae0aba4ac6eba3adfeba5af12b81aea2bd7af1abd8af66bdcaf6abfcaf8abdbaf7ec3caf76bfafffebf97d22bc0b201eeca116bdeaffebe0af06ba9ae1ab68acdab24ac0aae0aafaa9ca9eaa58a8daa14a7ca9d0a6ba98ca5aa948a49a904a38a8c0ca7aed2aff68848f91f856c1968247f8d7a23d8472fffdae58db9f4b8ea67cd8e9eb37ad0e7ceacee7d19f4ab3aac96b3cb692e6aace6e6bca7ee6db9c6e6eca8f2a2b9a72a0cc07306cc0f346cd173446c13fff7e1a36b8eb68068efa7d3a08e868ad02c3bb002be6b206ca2af2af26bd22f75bebaf96bfcb305cb97014ca8727fc97723bc8671f7c7571b3cd1f07ab3b68698f81f6e6bad66a4798d62237845a8f95f89fffe863bd2e883bd26bc5bd32885bd2af4dbd76f51bd3ef5abd56f4ebd42f56cbaef54bd4ef52cb9f32acca7309cc9f326cc97324cc8f322fffe8657d363c2a102826b896bfebab6f13bbc6e03bb3ee8bbd5ef93bdd2e70bc46f28bec334abfd330acba2f94ca93282c98323ec8731fac7631b6ccb3016b0f68868f89f886c1d68347fcd7b23dc473fffdf338db5aad8d9e7d7a096baaaf86becaf1ebe4afa6be5af9edc7b8b2e26af8ee27ca16e29b8ab328ccaf307cdb72a7cd23349cd2f368cd9f366fffe3e38f05ab07c3e82aa19aba7b00eb83af22be8b06ac3eb20af2ab28eff6be5f038becb34cccc730fcbb7018caa7287c997243c8871ffc7771bbcdb307cb39a8878dc1f8d6c156854804d7d23e4475fffec1bb006c1cbc5ac19bacec21bc4af77bddaf78becef98be66f9ebed2fafcb2efb1cb26fb6bedf2c6cb172c4cb0f2c2cb072c0caff2becaf72bcb392e05ad7eca0b1fac3ab927fffbc9eeafbbcef9bbb46e8dbc56fb8bde6f59c0dafb9cda734dccb7308cba7015ca97283c98723fc8771fbc7671b7cb1f07bb0627918cc5ead68a55a54484c9d2064395fffe3c39e4a3c49f55f8b9fceb63ae16842ae12b8aa222b88acf6e04b82ae07cd3ae0bcc2ee08cd3f32fcd4736acdc736bcdbb3aeceb73acceaf3aafffe3c5a11df308e3280ca0a68679e4eb42afaec41b00aca7bcaefbab39eff3beef037cdc3354cccb30dcbbb2cccaab288c99b244c88b200c77b1bcced7019b2168898f85f8a6c256894814d8123f4479a03636ffffe3aebac2828bcb2f29bcbaf31bccef2dbceef2fbcc2f35bcdf376cd4ef34cdcef32cebf3b4cdbf3b1cf4f3d2cf47375cf3f3cecf373cc8dcee4cfffe3a8a02a82eba42ed4bacaf18bbdaf3abd72fc2c05ef9abdfaff5cecf039cdcb350ccbb30ccbab2c8ca9b284c98b240c87b1fcc76b1b8cf5307db2928488f19f516b196494714d4122f44398eae3aafffcd226aba74f9fd2bcbaeaeb87af26bcc9fdebcdb8b6e8cba4b398ce5ee8fce57394ce4f392ce47390ce3f38ece3738cce2f38ace27388fffe3e86b20d238ec2808a0be86bb076b3eb20ebeab0fefbdc06aff7b2973d5cec3080cdd3352ccc330ecbb32cacaa3286c993242c8831fec7731bace5b03ab3a688d8f21f8e6c296864808d7e23e8476fffe3aca0b23b4a0b682ba0cac05af42bceb01ac09b93ec04b71ae93babb310cecb3b7cf5f3b6cf6b3d8cf5b3dcd05f416d0573d0d04f412d047410a22a3e9a127fff8e2e80ea1aaf38b01eb3fb212c1eb102ffbc07703bb3ab3decef339acde3356ccd3312cbc32cecab328ac9a3246c893202c7831bed063083b29a8308ebdf356ac562d46a4d25228441d8f27fffb07e3c76b1e7d6b082c22b08ec24bb5ee4ebc66fa0bb4ef7fbe76ed0befefb5bfe2ffebff6fc0c0feffabfe703cc1ff0a0c27f09ec27709c8c31aeefffeca88f9ebcfa1b6c25c232c42c123026bffececbf06f9fbdf2f5bbce6f17bbd6ed6bac6e94b9cae50b8bae0cb7aadc8b69ad84b58ad40d06f0a2b21a84b8f31f4e6b296464708d3e22e84367e4688e8ec7fff8ece88bad06b04ad12b47ad16b46bad2ef8bbcb400bb633fecf6f3fccf673facfe73f8cfdf3f6cfd73f4cfcf3f2cfc73f0cfbf3eefffe3e68f2a8317c4286eaeb2fc3b21ebeec0f6c26b2a7081c06f419b1173ddceef399cddf355cccf311cbbf2cdcaaf289c99f245c88f201c77f1bdcfef0a3b3ae88c8ed5f8c6c216844800d7c23e04748ecbfffa026834c002f7dbe8701cc08701fc07b020c08f022c097422d0873bad05341ed07741cd0f741ad0ef43ad0e7438d0df436d0d7434d0cf432a246eb6fffe3b7a02ef36bc52f7abd6303ebef2f9cc0070a1c09341fcff73dfcee339bcde7357ccd7313cbc72cfcab728bc9a7247c897203c7871bfd0fb082b10e84d8f35f506b316484710d4022f04389ed67b49ecffff9ec67b09ebe7ae9eb67ac9eae7aa9ea67a89e9e7a69e967a49e8e7a29e867a09e7e79e9e7679c9e6e79a9e667989e5e7969e56794a242872a11a836a03e7f69f53fff9e4276e9d3272a9c226e69b126a29a0265e98f261a97e25d696d259295c254e94b250a93a24c69292482918243ed0f30a5b0a27b28cb9eaa68995a24478c9a20583928f3a7f86b0bfffaeb6837ae26c11b0aac2bb0a6ef9bad6efacef7440cfff420d217484d08f443d107480d1ff43fd1f747cd1ef47ad1e7478d1df476afbdae9fffe8338e3a86cadab028b222c44c106ce8b2ab07ed11b424d00b3e0cefb39ccdeb358ccdb314cbcb2d0cabb28cc9ab248c89b204c78b1c0d20b0a7b09e84a8f3df526b2d64a4718d4222f843afffcce09fe6b8cae2ebaeb0bac0ab11ec46b0b2c50b122c4ab136c4cb12ec6cb126c6ab1a6c68b19ec66b196c64b18ec62b186c60b17ec5eb176c5cfffeceea13acabb224ce1b13ec31b022bedaf46bafae36b69ad26b27ac16ae3ab06a9fa9f6a5ba8e6a17a7d69d3a6c698fa5b694ba4a6907a3968c3d113004b1ae8948fa9f936c3168b481cd8323fc47bfffdf6bb02ec0c8c2e815b04ac15b036f1cbc6af3cbf96fe4bf8efe2bdeefe0bf7efdebf76fdcbf6efdabf66fd8bf5efd6bf56fd4bf4efd2bf46fd0fffdf6fa1becad8faec2db22b0a4c216c6ec10b02ac00ab6bbefafa2be02f5ebcf6f1ebbf2edabae2e96b9d2e52b8c2e0eb7b2dcab6a2d86b592d42d1fafe6b3c688f8c3df8f6c2d687480cd7f23ec477a24bfffafceb48afc6bf0afcac10b1d6c0eb0bec4eb1c6c70b1b6c6fb1cecf0b456cefb44ed12b446d10b43ed0eb436d0cb42ed0ab426d08b41ed06fffecf6a142cb2b242c76b146c32b04ebf4af4abb0ae3ab6cad2ab28ac1aae4ab0aaa0a9faa5ca8eaa18a7da9d4a6ca990a5ba94ca4aa908a39a8c4d2230aeb4628958fb9f906c3568d4824d85240447da25ffff6c46ffcc017006c10f04ac117029c103047c113483d1174ccd21f481cee7489d31f4c6d3174c4d30f4c2d3074c0d2ff4bed2f74bcd2ef4bafffef406b36858bd8afa6c032f84c212feabf2302ed21b0a6d123426d0073e2cf0339ecdf335acce3316cbd32d2cac328ec9b324ac8a3206c7931c2d32f04bb45a8988f49f956c3d68e4828d86240847efffec38b0dec36b0d6c34b0cec54b14ec30b156c52b24ec56b246cd4b162c8eb236c8cb22ecacb336cccb32eccab326cc8b31ecc6b316cc4b30ecc2b452cf3fffecafb23ec74b15ec39b052bf5af4ebb1ae3eb6dad2eb29ac1eae5ab0eaa1a9fea5da8eea19a7de9d5a6ce991a5be94da4ae909a39e8c5d22b0a8b33a8518f2df536b3964b471cd4322fc43b8dd6372a053fff6c4a813bc6ec59b03ec16b1cb404bcfb4ced3374eed343442d3234ead32b4e8d39f4e6d3974e4d38f4e2d3874e0d37f4ded3774dcfffe3ec6b3e8708e46811b2c3086b256cd2d33ecf4d22f046d11f425d00f3e1ceff39dcdef359ccdf315cbcf2d1cabf28dc9af249c89f205c78f1c1d3a70acb45e8968f4df926c3968a4818d8223f847a7dcbfffa0d6392a0e2c5bbe06c77b2bacb6be0b46ad1a7468d19f466d197464d18f462d187460d17f45ed17745cd16f45ad167458d15f456d157454fffdf6d8e52873a042c92b2cf049b3474ebd326cf7d237089d127427d0173e3cf0739fcdf735bcce7317cbd72d3cac728fc9b724bc8a7207c7971c3d1af0abb4668998f45f966c516904830d882410480fffe83ac022fc4c2a7007c1330b6c2b7027d3474ecd4d74f0d3b7532d4c7530d4bf52ed4b752cd4af52ad4a7528d49f526d497524d48f522d487520bd82fc6fffe83cbe92fe8c00f04ec21f4f2d34b02cd23346cd12b428d01b3e4cf0b3a0cdfb35ccceb318cbdb2d4cacb290c9bb24cc8ab208c79b1c4d4df0aab33e84c8f5df4f6b4564d4724d45230443db2d3fffb2decd3a156875b357050b343070bf9f06ec1b706cc1af06abf87068c19f066c197064c18f062c187060c17f05ec17705cc16f05ac167058a24ffffa13ecb1b25acd7b16b0afc222d1cc13702bc026febbf16fa3be16f5fbd06f1fbbf6edbbae6e97b9d6e53b8c6e0fb7b6dcbb6a6d87b596d43d4e3069b3ca8718fb5f766bc966e47a8d66238845efffdf55a0e6c78a14a854be9f072b1e708ac1bf090c23f08ec2370f2c22f0f0c3bf0eec3b70ecc3af0eac3a70e8c39f0e6c3970e4c38f0e2c3870e07e62877fffe89aa066cf5b47f0b0c24b071c13f02dc02efe9bf1efa5be0ef61bcfef1dbbeeed9badee95b9cee51b8bee0db7aedc9b69ed85b58ed41d23b0f1b36a8538f41f576b4d64f472cd47230c43ffffd185b1ee812a05ec94bd8ec98b1f3516d3cf514d44f512d3bf510d43f50ed43750cd42f50ad427508d41f506d417504d40f502d407500d3ff4fea26ffffa15ecb9461ac97c2d7539b05f4f5d34ecdbd23f46dd12f429d01f3e5cf0f3a1cdff35dccef319cbdf2d5cacf291c9bf24dc8af209c79f1c5d4470f9b3f68798fbdf716bb56694794d612374459b2d7fffb366d1b8e36d1abf27093c35f00ac2c70d4c2cb0d2c3470d0c33f0cec3370ccc32f0cac3270c8c31f0c6c3170c4c30f0c2c3070c0c2ff0befffe390b35acb8b2670f3b3e70b3c247076c153032c042feebf32faabe22f66bd12f22bc02edebaf2e9ab9e2e56b8d2e12b7c2dceb6b2d8ab5a2d46d4cf0d3b47a89c8fc5f946c4168c4820d84240047cfffe3b6a0eec7ab1f683dc036cbad45f4f1d457534d55f556d557554d54f552d547550d53f54ed53754cd52f54ad527548d51f546d517544d50f542b483fffa1663b9a05acddc2d353bd4674f7d356cbbd24746fd13742bd0273e7cf173a3ce0735fccf731bcbe72d7cad7293c9c724fc8b720bc7a71c7d5630f4b3e28748fc1f736bbd66b479cd63237c45bfffe8188e4ec9cb26b02fd2cec9dd2c74b0d2bf4aed2b74acd2af4aad2a74a8d29f4a6d2974a4d28f4a2d2874a0d27f49ed27749cd26f49ad267498b4863f2a1dacd8ffff0f6d567536d46f4f4d35ecfad24f471d13f42dd02f3e9cf1f3a5ce0f361ccff31dcbef2d9cadf295c9cf251c8bf20dc7af1c9d2d70dcb27e81a8e5df136a3d60b461cd0321fc3fb8f6e856b27bfffd4f7051d576cdcd56f55ad57f59cd66f59ad667598d65f596d657594d64f592d647590d63f58ed63758cd62f58ad627588d61f5868fda87afffecbeb3fb0f5d57353ad4634f6d3534b2d24346ed13342ad0233e6cf133a2ce0335eccf331acbe32d6cad3292c9c324ec8b320ac7a31c6d67b0bab38285c8f51f546b4164c4720d44230043ca06df12ffff120b26e395c2df11cc46f0d6c357118c45f116c457114c44f112c447110c43f10ec43710cc42f10ac427108c41f106c417104c40f1028f57fffa27acbc7c470fbc3670b8c253073c14b030c03afecbf2afa8be1af64bd0af20bbfaedcbaeae98b9dae54b8cae10b7badccb6aad88b59ad44d67f11db3fe87b8fd5f746bc166c47a0d64238045cfffe8a0a16f098b37f096c2570fac57f0f8c3df15cc56f15ac567158c55f156c557154c54f152c547150c53f14ec53714cc52f14ac527148c51f146fffe87ca17ed00c48f0fec3630bdc26f079c15f035c04eff1bf3efadbe2ef69bd1ef25bc0eee1bafee9db9eee59b8dee15b7cedd1b6bed8db5aed49d683160b48a89d8fddf976c4d68f482cd87240c47fc407fffc467161d60715ed5ff57ed5f757cd5ef57ad5e7578d5df576d5d7574d5cf572d5c7570d5bf56ed5b756cd5af56ad5a7568d59f566d597564c36b074ffff11ed6870fcd57b53cd46b4f8d35b4b4d24b470d13b42cd02b3e8cf1b3a4ce0b360ccfb31ccbeb2d8cadb294c9cb250c8bb20cc7ab1c8d603162b37a85a8f59f566b4964e4728d46230843efffe87eb2fece1d3e75c4d70f5c2d70759dd6ff5bed6f75bcd6ef5bad6e75b8d6df5b6d6d75b4d6cf5b2d6c75b0d6bf5aed6b75acd6af5aad6a75a8a27ffffb38acc1d68b582d58353ed4734fad3634b6d253472d14342ed0333eacf233a6ce13362cd0331ecbf32dacae3296c9d3252c8c320ec7b31cad71b167b40a8818fe1f796bd567147b4d692394461c37ecc0b3ef142ffff140c4ff13ec4f711ac4ef13ac4e7138c4df136c4d7134c4cf132c4c7130c4bf12ec4b712cc4af12ac4a7128c49f126c497124b477fffc576cbdc47f0fdc36f0b9c25f075c14f031c03efedbf2efa9be1ef65bd0ef21bbfeeddbaeee99b9dee55b8cee11b7bedcdb6aed89b59ed45d68f141b3f28788fcdf706bb16684790d6023704588ff7fff8f663d8906e41a9066418905e4169056414904e4129046410903e40e903640c902e40a9026408901e4069016404900e40290064008ffe3fefffe3fa8f6a3b88e5a3748d4a3308c3a2ec8b2a2a88a1a264890a22087fa1dc86ea19885da15484ca11083ba0cc82aa088819a044808a0007f79fbcd693164b4928a29071f9a6c596924838d8a2418482c51641effff1a8c69f1a6c6971a4c68f1a2c6871a0c67f19ec67719cc66f19ac667198c65f196c657194c64f192c647190c63f18ec63718cc62f18afffe3f4c58f13cc4870ffc3770bbc267077c157033c046fefbf36fabbe26f67bd16f23bc06edfbaf6e9bb9e6e57b8d6e13b7c6dcfb6b6d8bb5a6d47d7031a9b48e8a19075f996c556914834d892414481fffed26b49762cd8af62ad8a7628d89f626d897624d88f622d887620d87f61ed87761cd86f61ad867618d85f616d857614d84f612d847610d83f60efffed05b38f5c9d69f585d58f541d47f4fdd36f4b9d25f475d14f431d03f3edcf2f3a9ce1f365cd0f321cbff2ddcaef299c9df255c8cf211c7bf1cdd8bf1abb49e8a3907df9b6c5d693483cd8b241c483d7ae85effff5e8d79f5e6d7975e4d78f5e2d7875e0d77f5ded7775dcd76f5dad7675d8d75f5d6d7575d4d74f5d2d7475d0d73f5ced7375ccd72f5cad8b7fffa1775c5d697583d58753fd4774fbd3674b7d257473d14742fd0373ebcf273a7ce17363cd0731fcbf72dbcae7297c9d7253c8c720fc7b71cbd7a7165b40687d8fe5f756bc566d47a4d65238445dc627fffc50f186c617184c60f182c607180c5ff17ec5f717cc5ef17ac5e7178c5df176c5d7174c5cf172c5c7170c5bf16ec5b716cc5af16ac5a7168c6abfffc59b144c48b100c37b0bcc26b078c15b034c04aff0bf3afacbe2af68bd1af24bc0aee0bafae9cb9eae58b8dae14b7cadd0b6bad8cb5aad48d71f187b40e87f8fedf776bcd66f47acd67238c45fd837fffd82f60ad827608d81f606d817604d80f602d807600d7ff5fed7f75fcd7ef5fad7e75f8d7df5f6d7d75f4d7cf5f2d7c75f0d7bf5eed7b75ecd8bbfffd7ab5c8d69b584d58b540d47b4fcd36b4b8d25b474d14b430d03b3eccf2b3a8ce1b364cd0b320cbfb2dccaeb298c9db254c8cb210c7bb1ccd833188b4128808ff1f786bd167047b0d682390460
open Friedland.Binary.PivotSteps
def mask := geometric 13872 14240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n111 := eval% (catRows 13872 (row 12 34 34 P) 111 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n111eq : catRows 13872 (row 12 34 34 P) 111 0 = block0n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block111n111 := eval% (catRows 13872 (row 12 34 34 P) 111 111)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block111n111eq : catRows 13872 (row 12 34 34 P) 111 111 = block111n111 := by decide +kernel
def block0n222 := block0n111 + (block111n111 <<< 1539792)
theorem block0n222eq : catRows 13872 (row 12 34 34 P) 222 0 = block0n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 0 block0n111 block111n111 block0n111eq block111n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block222n111 := eval% (catRows 13872 (row 12 34 34 P) 111 222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block222n111eq : catRows 13872 (row 12 34 34 P) 111 222 = block222n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block333n112 := eval% (catRows 13872 (row 12 34 34 P) 112 333)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block333n112eq : catRows 13872 (row 12 34 34 P) 112 333 = block333n112 := by decide +kernel
def block222n223 := block222n111 + (block333n112 <<< 1539792)
theorem block222n223eq : catRows 13872 (row 12 34 34 P) 223 222 = block222n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 222 block222n111 block333n112 block222n111eq block333n112eq
def block0n445 := block0n222 + (block222n223 <<< 3079584)
theorem block0n445eq : catRows 13872 (row 12 34 34 P) 445 0 = block0n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 0 block0n222 block222n223 block0n222eq block222n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block445n111 := eval% (catRows 13872 (row 12 34 34 P) 111 445)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block445n111eq : catRows 13872 (row 12 34 34 P) 111 445 = block445n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block556n111 := eval% (catRows 13872 (row 12 34 34 P) 111 556)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block556n111eq : catRows 13872 (row 12 34 34 P) 111 556 = block556n111 := by decide +kernel
def block445n222 := block445n111 + (block556n111 <<< 1539792)
theorem block445n222eq : catRows 13872 (row 12 34 34 P) 222 445 = block445n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 445 block445n111 block556n111 block445n111eq block556n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block667n111 := eval% (catRows 13872 (row 12 34 34 P) 111 667)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block667n111eq : catRows 13872 (row 12 34 34 P) 111 667 = block667n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block778n112 := eval% (catRows 13872 (row 12 34 34 P) 112 778)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block778n112eq : catRows 13872 (row 12 34 34 P) 112 778 = block778n112 := by decide +kernel
def block667n223 := block667n111 + (block778n112 <<< 1539792)
theorem block667n223eq : catRows 13872 (row 12 34 34 P) 223 667 = block667n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 667 block667n111 block778n112 block667n111eq block778n112eq
def block445n445 := block445n222 + (block667n223 <<< 3079584)
theorem block445n445eq : catRows 13872 (row 12 34 34 P) 445 445 = block445n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 445 block445n222 block667n223 block445n222eq block667n223eq
def block0n890 := block0n445 + (block445n445 <<< 6173040)
theorem block0n890eq : catRows 13872 (row 12 34 34 P) 890 0 = block0n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 0 block0n445 block445n445 block0n445eq block445n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block890n111 := eval% (catRows 13872 (row 12 34 34 P) 111 890)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block890n111eq : catRows 13872 (row 12 34 34 P) 111 890 = block890n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1001n111 := eval% (catRows 13872 (row 12 34 34 P) 111 1001)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1001n111eq : catRows 13872 (row 12 34 34 P) 111 1001 = block1001n111 := by decide +kernel
def block890n222 := block890n111 + (block1001n111 <<< 1539792)
theorem block890n222eq : catRows 13872 (row 12 34 34 P) 222 890 = block890n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 890 block890n111 block1001n111 block890n111eq block1001n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1112n111 := eval% (catRows 13872 (row 12 34 34 P) 111 1112)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1112n111eq : catRows 13872 (row 12 34 34 P) 111 1112 = block1112n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1223n112 := eval% (catRows 13872 (row 12 34 34 P) 112 1223)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1223n112eq : catRows 13872 (row 12 34 34 P) 112 1223 = block1223n112 := by decide +kernel
def block1112n223 := block1112n111 + (block1223n112 <<< 1539792)
theorem block1112n223eq : catRows 13872 (row 12 34 34 P) 223 1112 = block1112n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 1112 block1112n111 block1223n112 block1112n111eq block1223n112eq
def block890n445 := block890n222 + (block1112n223 <<< 3079584)
theorem block890n445eq : catRows 13872 (row 12 34 34 P) 445 890 = block890n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 890 block890n222 block1112n223 block890n222eq block1112n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1335n111 := eval% (catRows 13872 (row 12 34 34 P) 111 1335)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1335n111eq : catRows 13872 (row 12 34 34 P) 111 1335 = block1335n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1446n111 := eval% (catRows 13872 (row 12 34 34 P) 111 1446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1446n111eq : catRows 13872 (row 12 34 34 P) 111 1446 = block1446n111 := by decide +kernel
def block1335n222 := block1335n111 + (block1446n111 <<< 1539792)
theorem block1335n222eq : catRows 13872 (row 12 34 34 P) 222 1335 = block1335n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 1335 block1335n111 block1446n111 block1335n111eq block1446n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1557n111 := eval% (catRows 13872 (row 12 34 34 P) 111 1557)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1557n111eq : catRows 13872 (row 12 34 34 P) 111 1557 = block1557n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1668n112 := eval% (catRows 13872 (row 12 34 34 P) 112 1668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1668n112eq : catRows 13872 (row 12 34 34 P) 112 1668 = block1668n112 := by decide +kernel
def block1557n223 := block1557n111 + (block1668n112 <<< 1539792)
theorem block1557n223eq : catRows 13872 (row 12 34 34 P) 223 1557 = block1557n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 1557 block1557n111 block1668n112 block1557n111eq block1668n112eq
def block1335n445 := block1335n222 + (block1557n223 <<< 3079584)
theorem block1335n445eq : catRows 13872 (row 12 34 34 P) 445 1335 = block1335n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 1335 block1335n222 block1557n223 block1335n222eq block1557n223eq
def block890n890 := block890n445 + (block1335n445 <<< 6173040)
theorem block890n890eq : catRows 13872 (row 12 34 34 P) 890 890 = block890n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 890 block890n445 block1335n445 block890n445eq block1335n445eq
def block0n1780 := block0n890 + (block890n890 <<< 12346080)
theorem block0n1780eq : catRows 13872 (row 12 34 34 P) 1780 0 = block0n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 0 block0n890 block890n890 block0n890eq block890n890eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1780n111 := eval% (catRows 13872 (row 12 34 34 P) 111 1780)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1780n111eq : catRows 13872 (row 12 34 34 P) 111 1780 = block1780n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1891n111 := eval% (catRows 13872 (row 12 34 34 P) 111 1891)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1891n111eq : catRows 13872 (row 12 34 34 P) 111 1891 = block1891n111 := by decide +kernel
def block1780n222 := block1780n111 + (block1891n111 <<< 1539792)
theorem block1780n222eq : catRows 13872 (row 12 34 34 P) 222 1780 = block1780n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 1780 block1780n111 block1891n111 block1780n111eq block1891n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2002n111 := eval% (catRows 13872 (row 12 34 34 P) 111 2002)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2002n111eq : catRows 13872 (row 12 34 34 P) 111 2002 = block2002n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2113n112 := eval% (catRows 13872 (row 12 34 34 P) 112 2113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2113n112eq : catRows 13872 (row 12 34 34 P) 112 2113 = block2113n112 := by decide +kernel
def block2002n223 := block2002n111 + (block2113n112 <<< 1539792)
theorem block2002n223eq : catRows 13872 (row 12 34 34 P) 223 2002 = block2002n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 2002 block2002n111 block2113n112 block2002n111eq block2113n112eq
def block1780n445 := block1780n222 + (block2002n223 <<< 3079584)
theorem block1780n445eq : catRows 13872 (row 12 34 34 P) 445 1780 = block1780n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 1780 block1780n222 block2002n223 block1780n222eq block2002n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2225n111 := eval% (catRows 13872 (row 12 34 34 P) 111 2225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2225n111eq : catRows 13872 (row 12 34 34 P) 111 2225 = block2225n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2336n111 := eval% (catRows 13872 (row 12 34 34 P) 111 2336)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2336n111eq : catRows 13872 (row 12 34 34 P) 111 2336 = block2336n111 := by decide +kernel
def block2225n222 := block2225n111 + (block2336n111 <<< 1539792)
theorem block2225n222eq : catRows 13872 (row 12 34 34 P) 222 2225 = block2225n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 2225 block2225n111 block2336n111 block2225n111eq block2336n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2447n111 := eval% (catRows 13872 (row 12 34 34 P) 111 2447)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2447n111eq : catRows 13872 (row 12 34 34 P) 111 2447 = block2447n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2558n112 := eval% (catRows 13872 (row 12 34 34 P) 112 2558)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2558n112eq : catRows 13872 (row 12 34 34 P) 112 2558 = block2558n112 := by decide +kernel
def block2447n223 := block2447n111 + (block2558n112 <<< 1539792)
theorem block2447n223eq : catRows 13872 (row 12 34 34 P) 223 2447 = block2447n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 2447 block2447n111 block2558n112 block2447n111eq block2558n112eq
def block2225n445 := block2225n222 + (block2447n223 <<< 3079584)
theorem block2225n445eq : catRows 13872 (row 12 34 34 P) 445 2225 = block2225n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 2225 block2225n222 block2447n223 block2225n222eq block2447n223eq
def block1780n890 := block1780n445 + (block2225n445 <<< 6173040)
theorem block1780n890eq : catRows 13872 (row 12 34 34 P) 890 1780 = block1780n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 1780 block1780n445 block2225n445 block1780n445eq block2225n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2670n111 := eval% (catRows 13872 (row 12 34 34 P) 111 2670)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2670n111eq : catRows 13872 (row 12 34 34 P) 111 2670 = block2670n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2781n111 := eval% (catRows 13872 (row 12 34 34 P) 111 2781)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2781n111eq : catRows 13872 (row 12 34 34 P) 111 2781 = block2781n111 := by decide +kernel
def block2670n222 := block2670n111 + (block2781n111 <<< 1539792)
theorem block2670n222eq : catRows 13872 (row 12 34 34 P) 222 2670 = block2670n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 2670 block2670n111 block2781n111 block2670n111eq block2781n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2892n111 := eval% (catRows 13872 (row 12 34 34 P) 111 2892)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2892n111eq : catRows 13872 (row 12 34 34 P) 111 2892 = block2892n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3003n112 := eval% (catRows 13872 (row 12 34 34 P) 112 3003)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3003n112eq : catRows 13872 (row 12 34 34 P) 112 3003 = block3003n112 := by decide +kernel
def block2892n223 := block2892n111 + (block3003n112 <<< 1539792)
theorem block2892n223eq : catRows 13872 (row 12 34 34 P) 223 2892 = block2892n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 2892 block2892n111 block3003n112 block2892n111eq block3003n112eq
def block2670n445 := block2670n222 + (block2892n223 <<< 3079584)
theorem block2670n445eq : catRows 13872 (row 12 34 34 P) 445 2670 = block2670n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 2670 block2670n222 block2892n223 block2670n222eq block2892n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3115n111 := eval% (catRows 13872 (row 12 34 34 P) 111 3115)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3115n111eq : catRows 13872 (row 12 34 34 P) 111 3115 = block3115n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3226n111 := eval% (catRows 13872 (row 12 34 34 P) 111 3226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3226n111eq : catRows 13872 (row 12 34 34 P) 111 3226 = block3226n111 := by decide +kernel
def block3115n222 := block3115n111 + (block3226n111 <<< 1539792)
theorem block3115n222eq : catRows 13872 (row 12 34 34 P) 222 3115 = block3115n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 3115 block3115n111 block3226n111 block3115n111eq block3226n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3337n111 := eval% (catRows 13872 (row 12 34 34 P) 111 3337)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3337n111eq : catRows 13872 (row 12 34 34 P) 111 3337 = block3337n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3448n112 := eval% (catRows 13872 (row 12 34 34 P) 112 3448)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3448n112eq : catRows 13872 (row 12 34 34 P) 112 3448 = block3448n112 := by decide +kernel
def block3337n223 := block3337n111 + (block3448n112 <<< 1539792)
theorem block3337n223eq : catRows 13872 (row 12 34 34 P) 223 3337 = block3337n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 3337 block3337n111 block3448n112 block3337n111eq block3448n112eq
def block3115n445 := block3115n222 + (block3337n223 <<< 3079584)
theorem block3115n445eq : catRows 13872 (row 12 34 34 P) 445 3115 = block3115n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 3115 block3115n222 block3337n223 block3115n222eq block3337n223eq
def block2670n890 := block2670n445 + (block3115n445 <<< 6173040)
theorem block2670n890eq : catRows 13872 (row 12 34 34 P) 890 2670 = block2670n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 2670 block2670n445 block3115n445 block2670n445eq block3115n445eq
def block1780n1780 := block1780n890 + (block2670n890 <<< 12346080)
theorem block1780n1780eq : catRows 13872 (row 12 34 34 P) 1780 1780 = block1780n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 1780 block1780n890 block2670n890 block1780n890eq block2670n890eq
def block0n3560 := block0n1780 + (block1780n1780 <<< 24692160)
theorem block0n3560eq : catRows 13872 (row 12 34 34 P) 3560 0 = block0n3560 :=
  PivotSteps.join 13872 (row 12 34 34 P) 1780 1780 0 block0n1780 block1780n1780 block0n1780eq block1780n1780eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3560n111 := eval% (catRows 13872 (row 12 34 34 P) 111 3560)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3560n111eq : catRows 13872 (row 12 34 34 P) 111 3560 = block3560n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3671n111 := eval% (catRows 13872 (row 12 34 34 P) 111 3671)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3671n111eq : catRows 13872 (row 12 34 34 P) 111 3671 = block3671n111 := by decide +kernel
def block3560n222 := block3560n111 + (block3671n111 <<< 1539792)
theorem block3560n222eq : catRows 13872 (row 12 34 34 P) 222 3560 = block3560n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 3560 block3560n111 block3671n111 block3560n111eq block3671n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3782n111 := eval% (catRows 13872 (row 12 34 34 P) 111 3782)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3782n111eq : catRows 13872 (row 12 34 34 P) 111 3782 = block3782n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3893n112 := eval% (catRows 13872 (row 12 34 34 P) 112 3893)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3893n112eq : catRows 13872 (row 12 34 34 P) 112 3893 = block3893n112 := by decide +kernel
def block3782n223 := block3782n111 + (block3893n112 <<< 1539792)
theorem block3782n223eq : catRows 13872 (row 12 34 34 P) 223 3782 = block3782n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 3782 block3782n111 block3893n112 block3782n111eq block3893n112eq
def block3560n445 := block3560n222 + (block3782n223 <<< 3079584)
theorem block3560n445eq : catRows 13872 (row 12 34 34 P) 445 3560 = block3560n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 3560 block3560n222 block3782n223 block3560n222eq block3782n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4005n111 := eval% (catRows 13872 (row 12 34 34 P) 111 4005)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4005n111eq : catRows 13872 (row 12 34 34 P) 111 4005 = block4005n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4116n111 := eval% (catRows 13872 (row 12 34 34 P) 111 4116)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4116n111eq : catRows 13872 (row 12 34 34 P) 111 4116 = block4116n111 := by decide +kernel
def block4005n222 := block4005n111 + (block4116n111 <<< 1539792)
theorem block4005n222eq : catRows 13872 (row 12 34 34 P) 222 4005 = block4005n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 4005 block4005n111 block4116n111 block4005n111eq block4116n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4227n111 := eval% (catRows 13872 (row 12 34 34 P) 111 4227)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4227n111eq : catRows 13872 (row 12 34 34 P) 111 4227 = block4227n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4338n112 := eval% (catRows 13872 (row 12 34 34 P) 112 4338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4338n112eq : catRows 13872 (row 12 34 34 P) 112 4338 = block4338n112 := by decide +kernel
def block4227n223 := block4227n111 + (block4338n112 <<< 1539792)
theorem block4227n223eq : catRows 13872 (row 12 34 34 P) 223 4227 = block4227n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 4227 block4227n111 block4338n112 block4227n111eq block4338n112eq
def block4005n445 := block4005n222 + (block4227n223 <<< 3079584)
theorem block4005n445eq : catRows 13872 (row 12 34 34 P) 445 4005 = block4005n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 4005 block4005n222 block4227n223 block4005n222eq block4227n223eq
def block3560n890 := block3560n445 + (block4005n445 <<< 6173040)
theorem block3560n890eq : catRows 13872 (row 12 34 34 P) 890 3560 = block3560n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 3560 block3560n445 block4005n445 block3560n445eq block4005n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4450n111 := eval% (catRows 13872 (row 12 34 34 P) 111 4450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4450n111eq : catRows 13872 (row 12 34 34 P) 111 4450 = block4450n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4561n111 := eval% (catRows 13872 (row 12 34 34 P) 111 4561)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4561n111eq : catRows 13872 (row 12 34 34 P) 111 4561 = block4561n111 := by decide +kernel
def block4450n222 := block4450n111 + (block4561n111 <<< 1539792)
theorem block4450n222eq : catRows 13872 (row 12 34 34 P) 222 4450 = block4450n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 4450 block4450n111 block4561n111 block4450n111eq block4561n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4672n111 := eval% (catRows 13872 (row 12 34 34 P) 111 4672)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4672n111eq : catRows 13872 (row 12 34 34 P) 111 4672 = block4672n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4783n112 := eval% (catRows 13872 (row 12 34 34 P) 112 4783)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4783n112eq : catRows 13872 (row 12 34 34 P) 112 4783 = block4783n112 := by decide +kernel
def block4672n223 := block4672n111 + (block4783n112 <<< 1539792)
theorem block4672n223eq : catRows 13872 (row 12 34 34 P) 223 4672 = block4672n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 4672 block4672n111 block4783n112 block4672n111eq block4783n112eq
def block4450n445 := block4450n222 + (block4672n223 <<< 3079584)
theorem block4450n445eq : catRows 13872 (row 12 34 34 P) 445 4450 = block4450n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 4450 block4450n222 block4672n223 block4450n222eq block4672n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4895n111 := eval% (catRows 13872 (row 12 34 34 P) 111 4895)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4895n111eq : catRows 13872 (row 12 34 34 P) 111 4895 = block4895n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5006n111 := eval% (catRows 13872 (row 12 34 34 P) 111 5006)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5006n111eq : catRows 13872 (row 12 34 34 P) 111 5006 = block5006n111 := by decide +kernel
def block4895n222 := block4895n111 + (block5006n111 <<< 1539792)
theorem block4895n222eq : catRows 13872 (row 12 34 34 P) 222 4895 = block4895n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 4895 block4895n111 block5006n111 block4895n111eq block5006n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5117n111 := eval% (catRows 13872 (row 12 34 34 P) 111 5117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5117n111eq : catRows 13872 (row 12 34 34 P) 111 5117 = block5117n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5228n112 := eval% (catRows 13872 (row 12 34 34 P) 112 5228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5228n112eq : catRows 13872 (row 12 34 34 P) 112 5228 = block5228n112 := by decide +kernel
def block5117n223 := block5117n111 + (block5228n112 <<< 1539792)
theorem block5117n223eq : catRows 13872 (row 12 34 34 P) 223 5117 = block5117n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 5117 block5117n111 block5228n112 block5117n111eq block5228n112eq
def block4895n445 := block4895n222 + (block5117n223 <<< 3079584)
theorem block4895n445eq : catRows 13872 (row 12 34 34 P) 445 4895 = block4895n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 4895 block4895n222 block5117n223 block4895n222eq block5117n223eq
def block4450n890 := block4450n445 + (block4895n445 <<< 6173040)
theorem block4450n890eq : catRows 13872 (row 12 34 34 P) 890 4450 = block4450n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 4450 block4450n445 block4895n445 block4450n445eq block4895n445eq
def block3560n1780 := block3560n890 + (block4450n890 <<< 12346080)
theorem block3560n1780eq : catRows 13872 (row 12 34 34 P) 1780 3560 = block3560n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 3560 block3560n890 block4450n890 block3560n890eq block4450n890eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5340n111 := eval% (catRows 13872 (row 12 34 34 P) 111 5340)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5340n111eq : catRows 13872 (row 12 34 34 P) 111 5340 = block5340n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5451n111 := eval% (catRows 13872 (row 12 34 34 P) 111 5451)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5451n111eq : catRows 13872 (row 12 34 34 P) 111 5451 = block5451n111 := by decide +kernel
def block5340n222 := block5340n111 + (block5451n111 <<< 1539792)
theorem block5340n222eq : catRows 13872 (row 12 34 34 P) 222 5340 = block5340n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 5340 block5340n111 block5451n111 block5340n111eq block5451n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5562n111 := eval% (catRows 13872 (row 12 34 34 P) 111 5562)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5562n111eq : catRows 13872 (row 12 34 34 P) 111 5562 = block5562n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5673n112 := eval% (catRows 13872 (row 12 34 34 P) 112 5673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5673n112eq : catRows 13872 (row 12 34 34 P) 112 5673 = block5673n112 := by decide +kernel
def block5562n223 := block5562n111 + (block5673n112 <<< 1539792)
theorem block5562n223eq : catRows 13872 (row 12 34 34 P) 223 5562 = block5562n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 5562 block5562n111 block5673n112 block5562n111eq block5673n112eq
def block5340n445 := block5340n222 + (block5562n223 <<< 3079584)
theorem block5340n445eq : catRows 13872 (row 12 34 34 P) 445 5340 = block5340n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 5340 block5340n222 block5562n223 block5340n222eq block5562n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5785n111 := eval% (catRows 13872 (row 12 34 34 P) 111 5785)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5785n111eq : catRows 13872 (row 12 34 34 P) 111 5785 = block5785n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5896n111 := eval% (catRows 13872 (row 12 34 34 P) 111 5896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5896n111eq : catRows 13872 (row 12 34 34 P) 111 5896 = block5896n111 := by decide +kernel
def block5785n222 := block5785n111 + (block5896n111 <<< 1539792)
theorem block5785n222eq : catRows 13872 (row 12 34 34 P) 222 5785 = block5785n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 5785 block5785n111 block5896n111 block5785n111eq block5896n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6007n111 := eval% (catRows 13872 (row 12 34 34 P) 111 6007)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6007n111eq : catRows 13872 (row 12 34 34 P) 111 6007 = block6007n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6118n112 := eval% (catRows 13872 (row 12 34 34 P) 112 6118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6118n112eq : catRows 13872 (row 12 34 34 P) 112 6118 = block6118n112 := by decide +kernel
def block6007n223 := block6007n111 + (block6118n112 <<< 1539792)
theorem block6007n223eq : catRows 13872 (row 12 34 34 P) 223 6007 = block6007n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 6007 block6007n111 block6118n112 block6007n111eq block6118n112eq
def block5785n445 := block5785n222 + (block6007n223 <<< 3079584)
theorem block5785n445eq : catRows 13872 (row 12 34 34 P) 445 5785 = block5785n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 5785 block5785n222 block6007n223 block5785n222eq block6007n223eq
def block5340n890 := block5340n445 + (block5785n445 <<< 6173040)
theorem block5340n890eq : catRows 13872 (row 12 34 34 P) 890 5340 = block5340n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 5340 block5340n445 block5785n445 block5340n445eq block5785n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6230n111 := eval% (catRows 13872 (row 12 34 34 P) 111 6230)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6230n111eq : catRows 13872 (row 12 34 34 P) 111 6230 = block6230n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6341n111 := eval% (catRows 13872 (row 12 34 34 P) 111 6341)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6341n111eq : catRows 13872 (row 12 34 34 P) 111 6341 = block6341n111 := by decide +kernel
def block6230n222 := block6230n111 + (block6341n111 <<< 1539792)
theorem block6230n222eq : catRows 13872 (row 12 34 34 P) 222 6230 = block6230n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 6230 block6230n111 block6341n111 block6230n111eq block6341n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6452n111 := eval% (catRows 13872 (row 12 34 34 P) 111 6452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6452n111eq : catRows 13872 (row 12 34 34 P) 111 6452 = block6452n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6563n112 := eval% (catRows 13872 (row 12 34 34 P) 112 6563)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6563n112eq : catRows 13872 (row 12 34 34 P) 112 6563 = block6563n112 := by decide +kernel
def block6452n223 := block6452n111 + (block6563n112 <<< 1539792)
theorem block6452n223eq : catRows 13872 (row 12 34 34 P) 223 6452 = block6452n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 6452 block6452n111 block6563n112 block6452n111eq block6563n112eq
def block6230n445 := block6230n222 + (block6452n223 <<< 3079584)
theorem block6230n445eq : catRows 13872 (row 12 34 34 P) 445 6230 = block6230n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 6230 block6230n222 block6452n223 block6230n222eq block6452n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6675n111 := eval% (catRows 13872 (row 12 34 34 P) 111 6675)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6675n111eq : catRows 13872 (row 12 34 34 P) 111 6675 = block6675n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6786n111 := eval% (catRows 13872 (row 12 34 34 P) 111 6786)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6786n111eq : catRows 13872 (row 12 34 34 P) 111 6786 = block6786n111 := by decide +kernel
def block6675n222 := block6675n111 + (block6786n111 <<< 1539792)
theorem block6675n222eq : catRows 13872 (row 12 34 34 P) 222 6675 = block6675n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 6675 block6675n111 block6786n111 block6675n111eq block6786n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6897n111 := eval% (catRows 13872 (row 12 34 34 P) 111 6897)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6897n111eq : catRows 13872 (row 12 34 34 P) 111 6897 = block6897n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7008n112 := eval% (catRows 13872 (row 12 34 34 P) 112 7008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7008n112eq : catRows 13872 (row 12 34 34 P) 112 7008 = block7008n112 := by decide +kernel
def block6897n223 := block6897n111 + (block7008n112 <<< 1539792)
theorem block6897n223eq : catRows 13872 (row 12 34 34 P) 223 6897 = block6897n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 6897 block6897n111 block7008n112 block6897n111eq block7008n112eq
def block6675n445 := block6675n222 + (block6897n223 <<< 3079584)
theorem block6675n445eq : catRows 13872 (row 12 34 34 P) 445 6675 = block6675n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 6675 block6675n222 block6897n223 block6675n222eq block6897n223eq
def block6230n890 := block6230n445 + (block6675n445 <<< 6173040)
theorem block6230n890eq : catRows 13872 (row 12 34 34 P) 890 6230 = block6230n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 6230 block6230n445 block6675n445 block6230n445eq block6675n445eq
def block5340n1780 := block5340n890 + (block6230n890 <<< 12346080)
theorem block5340n1780eq : catRows 13872 (row 12 34 34 P) 1780 5340 = block5340n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 5340 block5340n890 block6230n890 block5340n890eq block6230n890eq
def block3560n3560 := block3560n1780 + (block5340n1780 <<< 24692160)
theorem block3560n3560eq : catRows 13872 (row 12 34 34 P) 3560 3560 = block3560n3560 :=
  PivotSteps.join 13872 (row 12 34 34 P) 1780 1780 3560 block3560n1780 block5340n1780 block3560n1780eq block5340n1780eq
def block0n7120 := block0n3560 + (block3560n3560 <<< 49384320)
theorem block0n7120eq : catRows 13872 (row 12 34 34 P) 7120 0 = block0n7120 :=
  PivotSteps.join 13872 (row 12 34 34 P) 3560 3560 0 block0n3560 block3560n3560 block0n3560eq block3560n3560eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7120n111 := eval% (catRows 13872 (row 12 34 34 P) 111 7120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7120n111eq : catRows 13872 (row 12 34 34 P) 111 7120 = block7120n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7231n111 := eval% (catRows 13872 (row 12 34 34 P) 111 7231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7231n111eq : catRows 13872 (row 12 34 34 P) 111 7231 = block7231n111 := by decide +kernel
def block7120n222 := block7120n111 + (block7231n111 <<< 1539792)
theorem block7120n222eq : catRows 13872 (row 12 34 34 P) 222 7120 = block7120n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 7120 block7120n111 block7231n111 block7120n111eq block7231n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7342n111 := eval% (catRows 13872 (row 12 34 34 P) 111 7342)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7342n111eq : catRows 13872 (row 12 34 34 P) 111 7342 = block7342n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7453n112 := eval% (catRows 13872 (row 12 34 34 P) 112 7453)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7453n112eq : catRows 13872 (row 12 34 34 P) 112 7453 = block7453n112 := by decide +kernel
def block7342n223 := block7342n111 + (block7453n112 <<< 1539792)
theorem block7342n223eq : catRows 13872 (row 12 34 34 P) 223 7342 = block7342n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 7342 block7342n111 block7453n112 block7342n111eq block7453n112eq
def block7120n445 := block7120n222 + (block7342n223 <<< 3079584)
theorem block7120n445eq : catRows 13872 (row 12 34 34 P) 445 7120 = block7120n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 7120 block7120n222 block7342n223 block7120n222eq block7342n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7565n111 := eval% (catRows 13872 (row 12 34 34 P) 111 7565)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7565n111eq : catRows 13872 (row 12 34 34 P) 111 7565 = block7565n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7676n111 := eval% (catRows 13872 (row 12 34 34 P) 111 7676)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7676n111eq : catRows 13872 (row 12 34 34 P) 111 7676 = block7676n111 := by decide +kernel
def block7565n222 := block7565n111 + (block7676n111 <<< 1539792)
theorem block7565n222eq : catRows 13872 (row 12 34 34 P) 222 7565 = block7565n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 7565 block7565n111 block7676n111 block7565n111eq block7676n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7787n111 := eval% (catRows 13872 (row 12 34 34 P) 111 7787)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7787n111eq : catRows 13872 (row 12 34 34 P) 111 7787 = block7787n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7898n112 := eval% (catRows 13872 (row 12 34 34 P) 112 7898)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7898n112eq : catRows 13872 (row 12 34 34 P) 112 7898 = block7898n112 := by decide +kernel
def block7787n223 := block7787n111 + (block7898n112 <<< 1539792)
theorem block7787n223eq : catRows 13872 (row 12 34 34 P) 223 7787 = block7787n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 7787 block7787n111 block7898n112 block7787n111eq block7898n112eq
def block7565n445 := block7565n222 + (block7787n223 <<< 3079584)
theorem block7565n445eq : catRows 13872 (row 12 34 34 P) 445 7565 = block7565n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 7565 block7565n222 block7787n223 block7565n222eq block7787n223eq
def block7120n890 := block7120n445 + (block7565n445 <<< 6173040)
theorem block7120n890eq : catRows 13872 (row 12 34 34 P) 890 7120 = block7120n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 7120 block7120n445 block7565n445 block7120n445eq block7565n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8010n111 := eval% (catRows 13872 (row 12 34 34 P) 111 8010)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8010n111eq : catRows 13872 (row 12 34 34 P) 111 8010 = block8010n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8121n111 := eval% (catRows 13872 (row 12 34 34 P) 111 8121)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8121n111eq : catRows 13872 (row 12 34 34 P) 111 8121 = block8121n111 := by decide +kernel
def block8010n222 := block8010n111 + (block8121n111 <<< 1539792)
theorem block8010n222eq : catRows 13872 (row 12 34 34 P) 222 8010 = block8010n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 8010 block8010n111 block8121n111 block8010n111eq block8121n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8232n111 := eval% (catRows 13872 (row 12 34 34 P) 111 8232)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8232n111eq : catRows 13872 (row 12 34 34 P) 111 8232 = block8232n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8343n112 := eval% (catRows 13872 (row 12 34 34 P) 112 8343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8343n112eq : catRows 13872 (row 12 34 34 P) 112 8343 = block8343n112 := by decide +kernel
def block8232n223 := block8232n111 + (block8343n112 <<< 1539792)
theorem block8232n223eq : catRows 13872 (row 12 34 34 P) 223 8232 = block8232n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 8232 block8232n111 block8343n112 block8232n111eq block8343n112eq
def block8010n445 := block8010n222 + (block8232n223 <<< 3079584)
theorem block8010n445eq : catRows 13872 (row 12 34 34 P) 445 8010 = block8010n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 8010 block8010n222 block8232n223 block8010n222eq block8232n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8455n111 := eval% (catRows 13872 (row 12 34 34 P) 111 8455)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8455n111eq : catRows 13872 (row 12 34 34 P) 111 8455 = block8455n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8566n111 := eval% (catRows 13872 (row 12 34 34 P) 111 8566)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8566n111eq : catRows 13872 (row 12 34 34 P) 111 8566 = block8566n111 := by decide +kernel
def block8455n222 := block8455n111 + (block8566n111 <<< 1539792)
theorem block8455n222eq : catRows 13872 (row 12 34 34 P) 222 8455 = block8455n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 8455 block8455n111 block8566n111 block8455n111eq block8566n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8677n111 := eval% (catRows 13872 (row 12 34 34 P) 111 8677)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8677n111eq : catRows 13872 (row 12 34 34 P) 111 8677 = block8677n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8788n112 := eval% (catRows 13872 (row 12 34 34 P) 112 8788)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8788n112eq : catRows 13872 (row 12 34 34 P) 112 8788 = block8788n112 := by decide +kernel
def block8677n223 := block8677n111 + (block8788n112 <<< 1539792)
theorem block8677n223eq : catRows 13872 (row 12 34 34 P) 223 8677 = block8677n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 8677 block8677n111 block8788n112 block8677n111eq block8788n112eq
def block8455n445 := block8455n222 + (block8677n223 <<< 3079584)
theorem block8455n445eq : catRows 13872 (row 12 34 34 P) 445 8455 = block8455n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 8455 block8455n222 block8677n223 block8455n222eq block8677n223eq
def block8010n890 := block8010n445 + (block8455n445 <<< 6173040)
theorem block8010n890eq : catRows 13872 (row 12 34 34 P) 890 8010 = block8010n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 8010 block8010n445 block8455n445 block8010n445eq block8455n445eq
def block7120n1780 := block7120n890 + (block8010n890 <<< 12346080)
theorem block7120n1780eq : catRows 13872 (row 12 34 34 P) 1780 7120 = block7120n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 7120 block7120n890 block8010n890 block7120n890eq block8010n890eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8900n111 := eval% (catRows 13872 (row 12 34 34 P) 111 8900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8900n111eq : catRows 13872 (row 12 34 34 P) 111 8900 = block8900n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9011n111 := eval% (catRows 13872 (row 12 34 34 P) 111 9011)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9011n111eq : catRows 13872 (row 12 34 34 P) 111 9011 = block9011n111 := by decide +kernel
def block8900n222 := block8900n111 + (block9011n111 <<< 1539792)
theorem block8900n222eq : catRows 13872 (row 12 34 34 P) 222 8900 = block8900n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 8900 block8900n111 block9011n111 block8900n111eq block9011n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9122n111 := eval% (catRows 13872 (row 12 34 34 P) 111 9122)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9122n111eq : catRows 13872 (row 12 34 34 P) 111 9122 = block9122n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9233n112 := eval% (catRows 13872 (row 12 34 34 P) 112 9233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9233n112eq : catRows 13872 (row 12 34 34 P) 112 9233 = block9233n112 := by decide +kernel
def block9122n223 := block9122n111 + (block9233n112 <<< 1539792)
theorem block9122n223eq : catRows 13872 (row 12 34 34 P) 223 9122 = block9122n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 9122 block9122n111 block9233n112 block9122n111eq block9233n112eq
def block8900n445 := block8900n222 + (block9122n223 <<< 3079584)
theorem block8900n445eq : catRows 13872 (row 12 34 34 P) 445 8900 = block8900n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 8900 block8900n222 block9122n223 block8900n222eq block9122n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9345n111 := eval% (catRows 13872 (row 12 34 34 P) 111 9345)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9345n111eq : catRows 13872 (row 12 34 34 P) 111 9345 = block9345n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9456n111 := eval% (catRows 13872 (row 12 34 34 P) 111 9456)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9456n111eq : catRows 13872 (row 12 34 34 P) 111 9456 = block9456n111 := by decide +kernel
def block9345n222 := block9345n111 + (block9456n111 <<< 1539792)
theorem block9345n222eq : catRows 13872 (row 12 34 34 P) 222 9345 = block9345n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 9345 block9345n111 block9456n111 block9345n111eq block9456n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9567n111 := eval% (catRows 13872 (row 12 34 34 P) 111 9567)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9567n111eq : catRows 13872 (row 12 34 34 P) 111 9567 = block9567n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9678n112 := eval% (catRows 13872 (row 12 34 34 P) 112 9678)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9678n112eq : catRows 13872 (row 12 34 34 P) 112 9678 = block9678n112 := by decide +kernel
def block9567n223 := block9567n111 + (block9678n112 <<< 1539792)
theorem block9567n223eq : catRows 13872 (row 12 34 34 P) 223 9567 = block9567n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 9567 block9567n111 block9678n112 block9567n111eq block9678n112eq
def block9345n445 := block9345n222 + (block9567n223 <<< 3079584)
theorem block9345n445eq : catRows 13872 (row 12 34 34 P) 445 9345 = block9345n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 9345 block9345n222 block9567n223 block9345n222eq block9567n223eq
def block8900n890 := block8900n445 + (block9345n445 <<< 6173040)
theorem block8900n890eq : catRows 13872 (row 12 34 34 P) 890 8900 = block8900n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 8900 block8900n445 block9345n445 block8900n445eq block9345n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9790n111 := eval% (catRows 13872 (row 12 34 34 P) 111 9790)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9790n111eq : catRows 13872 (row 12 34 34 P) 111 9790 = block9790n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9901n111 := eval% (catRows 13872 (row 12 34 34 P) 111 9901)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9901n111eq : catRows 13872 (row 12 34 34 P) 111 9901 = block9901n111 := by decide +kernel
def block9790n222 := block9790n111 + (block9901n111 <<< 1539792)
theorem block9790n222eq : catRows 13872 (row 12 34 34 P) 222 9790 = block9790n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 9790 block9790n111 block9901n111 block9790n111eq block9901n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10012n111 := eval% (catRows 13872 (row 12 34 34 P) 111 10012)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10012n111eq : catRows 13872 (row 12 34 34 P) 111 10012 = block10012n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10123n112 := eval% (catRows 13872 (row 12 34 34 P) 112 10123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10123n112eq : catRows 13872 (row 12 34 34 P) 112 10123 = block10123n112 := by decide +kernel
def block10012n223 := block10012n111 + (block10123n112 <<< 1539792)
theorem block10012n223eq : catRows 13872 (row 12 34 34 P) 223 10012 = block10012n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 10012 block10012n111 block10123n112 block10012n111eq block10123n112eq
def block9790n445 := block9790n222 + (block10012n223 <<< 3079584)
theorem block9790n445eq : catRows 13872 (row 12 34 34 P) 445 9790 = block9790n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 9790 block9790n222 block10012n223 block9790n222eq block10012n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10235n111 := eval% (catRows 13872 (row 12 34 34 P) 111 10235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10235n111eq : catRows 13872 (row 12 34 34 P) 111 10235 = block10235n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10346n111 := eval% (catRows 13872 (row 12 34 34 P) 111 10346)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10346n111eq : catRows 13872 (row 12 34 34 P) 111 10346 = block10346n111 := by decide +kernel
def block10235n222 := block10235n111 + (block10346n111 <<< 1539792)
theorem block10235n222eq : catRows 13872 (row 12 34 34 P) 222 10235 = block10235n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 10235 block10235n111 block10346n111 block10235n111eq block10346n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10457n111 := eval% (catRows 13872 (row 12 34 34 P) 111 10457)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10457n111eq : catRows 13872 (row 12 34 34 P) 111 10457 = block10457n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10568n112 := eval% (catRows 13872 (row 12 34 34 P) 112 10568)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10568n112eq : catRows 13872 (row 12 34 34 P) 112 10568 = block10568n112 := by decide +kernel
def block10457n223 := block10457n111 + (block10568n112 <<< 1539792)
theorem block10457n223eq : catRows 13872 (row 12 34 34 P) 223 10457 = block10457n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 10457 block10457n111 block10568n112 block10457n111eq block10568n112eq
def block10235n445 := block10235n222 + (block10457n223 <<< 3079584)
theorem block10235n445eq : catRows 13872 (row 12 34 34 P) 445 10235 = block10235n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 10235 block10235n222 block10457n223 block10235n222eq block10457n223eq
def block9790n890 := block9790n445 + (block10235n445 <<< 6173040)
theorem block9790n890eq : catRows 13872 (row 12 34 34 P) 890 9790 = block9790n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 9790 block9790n445 block10235n445 block9790n445eq block10235n445eq
def block8900n1780 := block8900n890 + (block9790n890 <<< 12346080)
theorem block8900n1780eq : catRows 13872 (row 12 34 34 P) 1780 8900 = block8900n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 8900 block8900n890 block9790n890 block8900n890eq block9790n890eq
def block7120n3560 := block7120n1780 + (block8900n1780 <<< 24692160)
theorem block7120n3560eq : catRows 13872 (row 12 34 34 P) 3560 7120 = block7120n3560 :=
  PivotSteps.join 13872 (row 12 34 34 P) 1780 1780 7120 block7120n1780 block8900n1780 block7120n1780eq block8900n1780eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10680n111 := eval% (catRows 13872 (row 12 34 34 P) 111 10680)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10680n111eq : catRows 13872 (row 12 34 34 P) 111 10680 = block10680n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10791n111 := eval% (catRows 13872 (row 12 34 34 P) 111 10791)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10791n111eq : catRows 13872 (row 12 34 34 P) 111 10791 = block10791n111 := by decide +kernel
def block10680n222 := block10680n111 + (block10791n111 <<< 1539792)
theorem block10680n222eq : catRows 13872 (row 12 34 34 P) 222 10680 = block10680n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 10680 block10680n111 block10791n111 block10680n111eq block10791n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10902n111 := eval% (catRows 13872 (row 12 34 34 P) 111 10902)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10902n111eq : catRows 13872 (row 12 34 34 P) 111 10902 = block10902n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11013n112 := eval% (catRows 13872 (row 12 34 34 P) 112 11013)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11013n112eq : catRows 13872 (row 12 34 34 P) 112 11013 = block11013n112 := by decide +kernel
def block10902n223 := block10902n111 + (block11013n112 <<< 1539792)
theorem block10902n223eq : catRows 13872 (row 12 34 34 P) 223 10902 = block10902n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 10902 block10902n111 block11013n112 block10902n111eq block11013n112eq
def block10680n445 := block10680n222 + (block10902n223 <<< 3079584)
theorem block10680n445eq : catRows 13872 (row 12 34 34 P) 445 10680 = block10680n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 10680 block10680n222 block10902n223 block10680n222eq block10902n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11125n111 := eval% (catRows 13872 (row 12 34 34 P) 111 11125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11125n111eq : catRows 13872 (row 12 34 34 P) 111 11125 = block11125n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11236n111 := eval% (catRows 13872 (row 12 34 34 P) 111 11236)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11236n111eq : catRows 13872 (row 12 34 34 P) 111 11236 = block11236n111 := by decide +kernel
def block11125n222 := block11125n111 + (block11236n111 <<< 1539792)
theorem block11125n222eq : catRows 13872 (row 12 34 34 P) 222 11125 = block11125n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 11125 block11125n111 block11236n111 block11125n111eq block11236n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11347n111 := eval% (catRows 13872 (row 12 34 34 P) 111 11347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11347n111eq : catRows 13872 (row 12 34 34 P) 111 11347 = block11347n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11458n112 := eval% (catRows 13872 (row 12 34 34 P) 112 11458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11458n112eq : catRows 13872 (row 12 34 34 P) 112 11458 = block11458n112 := by decide +kernel
def block11347n223 := block11347n111 + (block11458n112 <<< 1539792)
theorem block11347n223eq : catRows 13872 (row 12 34 34 P) 223 11347 = block11347n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 11347 block11347n111 block11458n112 block11347n111eq block11458n112eq
def block11125n445 := block11125n222 + (block11347n223 <<< 3079584)
theorem block11125n445eq : catRows 13872 (row 12 34 34 P) 445 11125 = block11125n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 11125 block11125n222 block11347n223 block11125n222eq block11347n223eq
def block10680n890 := block10680n445 + (block11125n445 <<< 6173040)
theorem block10680n890eq : catRows 13872 (row 12 34 34 P) 890 10680 = block10680n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 10680 block10680n445 block11125n445 block10680n445eq block11125n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11570n111 := eval% (catRows 13872 (row 12 34 34 P) 111 11570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11570n111eq : catRows 13872 (row 12 34 34 P) 111 11570 = block11570n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11681n111 := eval% (catRows 13872 (row 12 34 34 P) 111 11681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11681n111eq : catRows 13872 (row 12 34 34 P) 111 11681 = block11681n111 := by decide +kernel
def block11570n222 := block11570n111 + (block11681n111 <<< 1539792)
theorem block11570n222eq : catRows 13872 (row 12 34 34 P) 222 11570 = block11570n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 11570 block11570n111 block11681n111 block11570n111eq block11681n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11792n111 := eval% (catRows 13872 (row 12 34 34 P) 111 11792)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11792n111eq : catRows 13872 (row 12 34 34 P) 111 11792 = block11792n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11903n112 := eval% (catRows 13872 (row 12 34 34 P) 112 11903)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11903n112eq : catRows 13872 (row 12 34 34 P) 112 11903 = block11903n112 := by decide +kernel
def block11792n223 := block11792n111 + (block11903n112 <<< 1539792)
theorem block11792n223eq : catRows 13872 (row 12 34 34 P) 223 11792 = block11792n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 11792 block11792n111 block11903n112 block11792n111eq block11903n112eq
def block11570n445 := block11570n222 + (block11792n223 <<< 3079584)
theorem block11570n445eq : catRows 13872 (row 12 34 34 P) 445 11570 = block11570n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 11570 block11570n222 block11792n223 block11570n222eq block11792n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12015n111 := eval% (catRows 13872 (row 12 34 34 P) 111 12015)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12015n111eq : catRows 13872 (row 12 34 34 P) 111 12015 = block12015n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12126n111 := eval% (catRows 13872 (row 12 34 34 P) 111 12126)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12126n111eq : catRows 13872 (row 12 34 34 P) 111 12126 = block12126n111 := by decide +kernel
def block12015n222 := block12015n111 + (block12126n111 <<< 1539792)
theorem block12015n222eq : catRows 13872 (row 12 34 34 P) 222 12015 = block12015n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 12015 block12015n111 block12126n111 block12015n111eq block12126n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12237n111 := eval% (catRows 13872 (row 12 34 34 P) 111 12237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12237n111eq : catRows 13872 (row 12 34 34 P) 111 12237 = block12237n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12348n112 := eval% (catRows 13872 (row 12 34 34 P) 112 12348)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12348n112eq : catRows 13872 (row 12 34 34 P) 112 12348 = block12348n112 := by decide +kernel
def block12237n223 := block12237n111 + (block12348n112 <<< 1539792)
theorem block12237n223eq : catRows 13872 (row 12 34 34 P) 223 12237 = block12237n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 12237 block12237n111 block12348n112 block12237n111eq block12348n112eq
def block12015n445 := block12015n222 + (block12237n223 <<< 3079584)
theorem block12015n445eq : catRows 13872 (row 12 34 34 P) 445 12015 = block12015n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 12015 block12015n222 block12237n223 block12015n222eq block12237n223eq
def block11570n890 := block11570n445 + (block12015n445 <<< 6173040)
theorem block11570n890eq : catRows 13872 (row 12 34 34 P) 890 11570 = block11570n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 11570 block11570n445 block12015n445 block11570n445eq block12015n445eq
def block10680n1780 := block10680n890 + (block11570n890 <<< 12346080)
theorem block10680n1780eq : catRows 13872 (row 12 34 34 P) 1780 10680 = block10680n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 10680 block10680n890 block11570n890 block10680n890eq block11570n890eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12460n111 := eval% (catRows 13872 (row 12 34 34 P) 111 12460)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12460n111eq : catRows 13872 (row 12 34 34 P) 111 12460 = block12460n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12571n111 := eval% (catRows 13872 (row 12 34 34 P) 111 12571)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12571n111eq : catRows 13872 (row 12 34 34 P) 111 12571 = block12571n111 := by decide +kernel
def block12460n222 := block12460n111 + (block12571n111 <<< 1539792)
theorem block12460n222eq : catRows 13872 (row 12 34 34 P) 222 12460 = block12460n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 12460 block12460n111 block12571n111 block12460n111eq block12571n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12682n111 := eval% (catRows 13872 (row 12 34 34 P) 111 12682)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12682n111eq : catRows 13872 (row 12 34 34 P) 111 12682 = block12682n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12793n112 := eval% (catRows 13872 (row 12 34 34 P) 112 12793)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12793n112eq : catRows 13872 (row 12 34 34 P) 112 12793 = block12793n112 := by decide +kernel
def block12682n223 := block12682n111 + (block12793n112 <<< 1539792)
theorem block12682n223eq : catRows 13872 (row 12 34 34 P) 223 12682 = block12682n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 12682 block12682n111 block12793n112 block12682n111eq block12793n112eq
def block12460n445 := block12460n222 + (block12682n223 <<< 3079584)
theorem block12460n445eq : catRows 13872 (row 12 34 34 P) 445 12460 = block12460n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 12460 block12460n222 block12682n223 block12460n222eq block12682n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12905n111 := eval% (catRows 13872 (row 12 34 34 P) 111 12905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12905n111eq : catRows 13872 (row 12 34 34 P) 111 12905 = block12905n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13016n111 := eval% (catRows 13872 (row 12 34 34 P) 111 13016)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13016n111eq : catRows 13872 (row 12 34 34 P) 111 13016 = block13016n111 := by decide +kernel
def block12905n222 := block12905n111 + (block13016n111 <<< 1539792)
theorem block12905n222eq : catRows 13872 (row 12 34 34 P) 222 12905 = block12905n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 12905 block12905n111 block13016n111 block12905n111eq block13016n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13127n111 := eval% (catRows 13872 (row 12 34 34 P) 111 13127)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13127n111eq : catRows 13872 (row 12 34 34 P) 111 13127 = block13127n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13238n112 := eval% (catRows 13872 (row 12 34 34 P) 112 13238)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13238n112eq : catRows 13872 (row 12 34 34 P) 112 13238 = block13238n112 := by decide +kernel
def block13127n223 := block13127n111 + (block13238n112 <<< 1539792)
theorem block13127n223eq : catRows 13872 (row 12 34 34 P) 223 13127 = block13127n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 13127 block13127n111 block13238n112 block13127n111eq block13238n112eq
def block12905n445 := block12905n222 + (block13127n223 <<< 3079584)
theorem block12905n445eq : catRows 13872 (row 12 34 34 P) 445 12905 = block12905n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 12905 block12905n222 block13127n223 block12905n222eq block13127n223eq
def block12460n890 := block12460n445 + (block12905n445 <<< 6173040)
theorem block12460n890eq : catRows 13872 (row 12 34 34 P) 890 12460 = block12460n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 12460 block12460n445 block12905n445 block12460n445eq block12905n445eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13350n111 := eval% (catRows 13872 (row 12 34 34 P) 111 13350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13350n111eq : catRows 13872 (row 12 34 34 P) 111 13350 = block13350n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13461n111 := eval% (catRows 13872 (row 12 34 34 P) 111 13461)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13461n111eq : catRows 13872 (row 12 34 34 P) 111 13461 = block13461n111 := by decide +kernel
def block13350n222 := block13350n111 + (block13461n111 <<< 1539792)
theorem block13350n222eq : catRows 13872 (row 12 34 34 P) 222 13350 = block13350n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 13350 block13350n111 block13461n111 block13350n111eq block13461n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13572n111 := eval% (catRows 13872 (row 12 34 34 P) 111 13572)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13572n111eq : catRows 13872 (row 12 34 34 P) 111 13572 = block13572n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13683n112 := eval% (catRows 13872 (row 12 34 34 P) 112 13683)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13683n112eq : catRows 13872 (row 12 34 34 P) 112 13683 = block13683n112 := by decide +kernel
def block13572n223 := block13572n111 + (block13683n112 <<< 1539792)
theorem block13572n223eq : catRows 13872 (row 12 34 34 P) 223 13572 = block13572n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 13572 block13572n111 block13683n112 block13572n111eq block13683n112eq
def block13350n445 := block13350n222 + (block13572n223 <<< 3079584)
theorem block13350n445eq : catRows 13872 (row 12 34 34 P) 445 13350 = block13350n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 13350 block13350n222 block13572n223 block13350n222eq block13572n223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13795n111 := eval% (catRows 13872 (row 12 34 34 P) 111 13795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13795n111eq : catRows 13872 (row 12 34 34 P) 111 13795 = block13795n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13906n111 := eval% (catRows 13872 (row 12 34 34 P) 111 13906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13906n111eq : catRows 13872 (row 12 34 34 P) 111 13906 = block13906n111 := by decide +kernel
def block13795n222 := block13795n111 + (block13906n111 <<< 1539792)
theorem block13795n222eq : catRows 13872 (row 12 34 34 P) 222 13795 = block13795n222 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 111 13795 block13795n111 block13906n111 block13795n111eq block13906n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14017n111 := eval% (catRows 13872 (row 12 34 34 P) 111 14017)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14017n111eq : catRows 13872 (row 12 34 34 P) 111 14017 = block14017n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14128n112 := eval% (catRows 13872 (row 12 34 34 P) 112 14128)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14128n112eq : catRows 13872 (row 12 34 34 P) 112 14128 = block14128n112 := by decide +kernel
def block14017n223 := block14017n111 + (block14128n112 <<< 1539792)
theorem block14017n223eq : catRows 13872 (row 12 34 34 P) 223 14017 = block14017n223 :=
  PivotSteps.join 13872 (row 12 34 34 P) 111 112 14017 block14017n111 block14128n112 block14017n111eq block14128n112eq
def block13795n445 := block13795n222 + (block14017n223 <<< 3079584)
theorem block13795n445eq : catRows 13872 (row 12 34 34 P) 445 13795 = block13795n445 :=
  PivotSteps.join 13872 (row 12 34 34 P) 222 223 13795 block13795n222 block14017n223 block13795n222eq block14017n223eq
def block13350n890 := block13350n445 + (block13795n445 <<< 6173040)
theorem block13350n890eq : catRows 13872 (row 12 34 34 P) 890 13350 = block13350n890 :=
  PivotSteps.join 13872 (row 12 34 34 P) 445 445 13350 block13350n445 block13795n445 block13350n445eq block13795n445eq
def block12460n1780 := block12460n890 + (block13350n890 <<< 12346080)
theorem block12460n1780eq : catRows 13872 (row 12 34 34 P) 1780 12460 = block12460n1780 :=
  PivotSteps.join 13872 (row 12 34 34 P) 890 890 12460 block12460n890 block13350n890 block12460n890eq block13350n890eq
def block10680n3560 := block10680n1780 + (block12460n1780 <<< 24692160)
theorem block10680n3560eq : catRows 13872 (row 12 34 34 P) 3560 10680 = block10680n3560 :=
  PivotSteps.join 13872 (row 12 34 34 P) 1780 1780 10680 block10680n1780 block12460n1780 block10680n1780eq block12460n1780eq
def block7120n7120 := block7120n3560 + (block10680n3560 <<< 49384320)
theorem block7120n7120eq : catRows 13872 (row 12 34 34 P) 7120 7120 = block7120n7120 :=
  PivotSteps.join 13872 (row 12 34 34 P) 3560 3560 7120 block7120n3560 block10680n3560 block7120n3560eq block10680n3560eq
def block0n14240 := block0n7120 + (block7120n7120 <<< 98768640)
theorem block0n14240eq : catRows 13872 (row 12 34 34 P) 14240 0 = block0n14240 :=
  PivotSteps.join 13872 (row 12 34 34 P) 7120 7120 0 block0n7120 block7120n7120 block0n7120eq block7120n7120eq
def initialWord := block0n14240
theorem initialEq : catRows 13872 (row 12 34 34 P) 14240 0 = initialWord := block0n14240eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 13872 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 13872 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 13872 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 13872 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 13872 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 13872 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 13872 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 13872 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 13872 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 13872 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 13872 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 13872 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 13872 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 13872 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 13872 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 13872 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 13872 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 13872 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 13872 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 13872 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 13872 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 13872 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 13872 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 13872 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 13872 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 13872 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 13872 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 13872 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 13872 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 13872 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 13872 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 13872 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 13872 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 13872 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 13872 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 13872 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 13872 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 13872 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 13872 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 13872 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 13872 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 13872 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 13872 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 13872 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 13872 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 13872 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 13872 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 13872 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 13872 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 13872 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 13872 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 13872 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 13872 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 13872 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 13872 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 13872 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 13872 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 13872 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 13872 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 13872 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 13872 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 13872 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 13872 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 13872 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 13872 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 13872 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 13872 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 13872 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 13872 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 13872 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 13872 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 13872 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 13872 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 13872 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 13872 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 13872 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 13872 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 13872 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 13872 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 13872 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 13872 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 13872 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 13872 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 13872 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 13872 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 13872 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 13872 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 13872 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 13872 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 13872 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 13872 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 13872 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 13872 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 13872 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 13872 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 13872 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 13872 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 13872 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 13872 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 13872 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 13872 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 13872 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 13872 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 13872 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 13872 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 13872 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 13872 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 13872 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 13872 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 13872 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 13872 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 13872 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 13872 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 13872 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 13872 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 13872 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 13872 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 13872 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 13872 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 13872 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 13872 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 13872 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 13872 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 13872 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 13872 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 13872 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 13872 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 13872 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 13872 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 13872 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 13872 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 13872 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 13872 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 13872 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 13872 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 13872 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 13872 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 13872 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 13872 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 13872 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 13872 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 13872 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 13872 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 13872 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 13872 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 13872 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 13872 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 13872 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 13872 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 13872 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 13872 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 13872 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 13872 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 13872 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 13872 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 13872 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 13872 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 13872 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 13872 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 13872 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 13872 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 13872 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 13872 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 13872 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 13872 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 13872 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 13872 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 13872 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 13872 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 13872 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 13872 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 13872 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 13872 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 13872 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 13872 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 13872 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 13872 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 13872 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 13872 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 13872 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 13872 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 13872 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 13872 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 13872 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 13872 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 13872 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 13872 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 13872 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 13872 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 13872 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 13872 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 13872 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 13872 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 13872 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 13872 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 13872 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 13872 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 13872 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 13872 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 13872 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 13872 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 13872 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 13872 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 13872 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 13872 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 13872 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 13872 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 13872 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 13872 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 13872 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 13872 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 13872 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 13872 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 13872 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 13872 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 13872 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 13872 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 13872 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 13872 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 13872 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 13872 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 13872 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 13872 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 13872 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 13872 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 13872 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 13872 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 13872 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 13872 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 13872 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 13872 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 13872 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 13872 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 13872 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 13872 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 13872 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 13872 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 13872 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 13872 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 13872 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 13872 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 13872 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 13872 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 13872 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 13872 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 13872 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 13872 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 13872 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 13872 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 13872 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 13872 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 13872 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 13872 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 13872 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 13872 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 13872 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 13872 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 13872 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 13872 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 13872 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 13872 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 13872 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 13872 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 13872 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 13872 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 13872 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 13872 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 13872 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 13872 mask 11 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 13872 mask 11 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 13872 mask 11 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 13872 mask 11 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 13872 mask 11 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 13872 mask 11 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 13872 mask 11 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 13872 mask 11 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 13872 mask 11 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 13872 mask 11 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 13872 mask 11 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 13872 mask 11 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 13872 mask 11 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 13872 mask 11 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 13872 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 13872 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 13872 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 13872 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 13872 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 13872 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 13872 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 13872 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 13872 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 13872 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 13872 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 13872 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 13872 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 13872 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 13872 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 13872 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 13872 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 13872 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 13872 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 13872 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 13872 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 13872 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 13872 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 13872 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 13872 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 13872 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 13872 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 13872 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 13872 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 13872 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 13872 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 13872 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 13872 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 13872 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 13872 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 13872 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 13872 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 13872 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 13872 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 13872 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 13872 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 13872 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 13872 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 13872 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 13872 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 13872 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 13872 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 13872 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 13872 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 13872 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 13872 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 13872 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 13872 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 13872 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 13872 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 13872 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 13872 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 13872 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 13872 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 13872 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 13872 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 13872 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 13872 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 13872 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 13872 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 13872 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 13872 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 13872 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 13872 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 13872 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 13872 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 13872 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 13872 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 13872 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 13872 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 13872 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 13872 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 13872 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 13872 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 13872 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 13872 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 13872 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 13872 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 13872 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 13872 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 13872 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 13872 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 13872 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 13872 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 13872 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 13872 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 13872 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 13872 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 13872 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 13872 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 13872 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 13872 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 13872 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 13872 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 13872 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 13872 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 13872 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 13872 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 13872 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 13872 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 13872 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 13872 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 13872 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 13872 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 13872 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 13872 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 13872 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 13872 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 13872 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 13872 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 13872 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 13872 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 13872 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 13872 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 13872 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 13872 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 13872 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 13872 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 13872 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 13872 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 13872 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 13872 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 13872 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 13872 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 13872 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 13872 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 13872 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 13872 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 13872 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 13872 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 13872 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 13872 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 13872 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 13872 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 13872 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 13872 mask 12 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 13872 mask 12 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 13872 mask 12 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 13872 mask 12 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 13872 mask 12 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 13872 mask 12 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 13872 mask 12 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 13872 mask 12 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 13872 mask 12 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 13872 mask 12 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 13872 mask 12 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 13872 mask 12 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 13872 mask 12 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 13872 mask 12 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 13872 mask 12 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 13872 mask 12 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 13872 mask 12 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 13872 mask 12 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 13872 mask 12 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 13872 mask 12 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 13872 mask 12 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 13872 mask 12 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 13872 mask 12 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 13872 mask 12 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 13872 mask 13 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 13872 mask 13 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 13872 mask 13 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 13872 mask 13 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 13872 mask 13 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 13872 mask 13 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 13872 mask 13 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 13872 mask 13 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 13872 mask 13 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 13872 mask 13 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 13872 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 13872 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 13872 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 13872 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 13872 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 13872 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 13872 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 13872 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 13872 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 13872 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 13872 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 13872 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 13872 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 13872 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 13872 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 13872 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 13872 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 13872 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 13872 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 13872 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 13872 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 13872 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 13872 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 13872 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 13872 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 13872 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 13872 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 13872 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 13872 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 13872 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 13872 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 13872 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 13872 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 13872 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 13872 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 13872 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 13872 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 13872 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 13872 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 13872 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 13872 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 13872 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 13872 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 13872 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 13872 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 13872 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 13872 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 13872 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 13872 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 13872 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 13872 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 13872 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 13872 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 13872 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 13872 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 13872 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 13872 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 13872 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 13872 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 13872 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 13872 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 13872 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 13872 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 13872 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 13872 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 13872 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 13872 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 13872 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 13872 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 13872 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 13872 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 13872 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 13872 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 13872 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 13872 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 13872 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 13872 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 13872 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 13872 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 13872 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 13872 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 13872 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 13872 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 13872 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 13872 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 13872 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 13872 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 13872 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 13872 mask 13 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 13872 mask 13 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 13872 mask 13 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 13872 mask 13 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 13872 mask 13 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 13872 mask 13 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 13872 mask 13 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 13872 mask 13 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 13872 mask 13 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 13872 mask 13 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 13872 mask 13 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 13872 mask 13 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 13872 mask 13 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 13872 mask 13 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 13872 mask 13 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 13872 mask 13 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 13872 mask 13 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 13872 mask 13 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 13872 mask 13 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 13872 mask 13 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 13872 mask 13 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 13872 mask 13 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 13872 mask 13 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 13872 mask 13 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 13872 mask 13 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 13872 mask 13 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 13872 mask 13 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 13872 mask 13 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 13872 mask 13 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 13872 mask 13 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 13872 mask 14 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 13872 mask 14 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 13872 mask 14 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 13872 mask 14 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 13872 mask 14 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 13872 mask 14 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 13872 mask 14 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 13872 mask 14 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 13872 mask 14 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 13872 mask 14 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 13872 mask 14 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 13872 mask 14 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 13872 mask 14 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 13872 mask 14 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 13872 mask 14 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 13872 mask 14 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 13872 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 13872 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 13872 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 13872 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 13872 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 13872 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 13872 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 13872 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 13872 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 13872 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 13872 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 13872 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 13872 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 13872 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 13872 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 13872 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 13872 mask 14 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 13872 mask 14 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 13872 mask 14 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 13872 mask 14 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 13872 mask 14 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 13872 mask 14 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 13872 mask 14 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 13872 mask 14 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 13872 mask 14 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 13872 mask 14 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 13872 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 13872 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 13872 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 13872 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 13872 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 13872 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 13872 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 13872 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 13872 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 13872 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 13872 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 13872 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 13872 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 13872 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 13872 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 13872 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 13872 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 13872 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 13872 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 13872 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 13872 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 13872 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 13872 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 13872 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 13872 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 13872 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 13872 mask 14 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 13872 mask 14 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 13872 mask 14 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 13872 mask 14 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 13872 mask 14 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 13872 mask 14 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 13872 mask 14 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 13872 mask 14 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 13872 mask 14 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 13872 mask 14 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 13872 mask 14 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 13872 mask 14 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 13872 mask 14 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 13872 mask 14 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 13872 mask 14 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 13872 mask 14 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 13872 mask 14 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 13872 mask 14 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 13872 mask 14 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 13872 mask 14 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 13872 mask 14 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 13872 mask 14 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 13872 mask 14 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 13872 mask 14 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 13872 mask 14 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 13872 mask 14 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 13872 mask 14 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 13872 mask 14 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 13872 mask 14 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 13872 mask 14 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 13872 mask 14 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 13872 mask 14 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 13872 mask 14 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 13872 mask 14 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 13872 mask 14 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 13872 mask 14 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 13872 mask 15 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 13872 mask 15 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 13872 mask 15 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 13872 mask 15 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 13872 mask 15 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 13872 mask 15 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 13872 mask 15 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 13872 mask 15 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 13872 mask 15 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 13872 mask 15 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 13872 mask 15 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 13872 mask 15 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 13872 mask 15 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 13872 mask 15 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 13872 mask 15 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 13872 mask 15 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 13872 mask 15 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 13872 mask 15 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 13872 mask 15 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 13872 mask 15 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 13872 mask 15 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 13872 mask 15 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 13872 mask 15 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 13872 mask 15 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 13872 mask 15 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 13872 mask 15 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 13872 mask 15 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 13872 mask 15 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 13872 mask 15 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 13872 mask 15 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 13872 mask 15 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 13872 mask 15 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 13872 mask 15 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 13872 mask 15 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 13872 mask 15 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 13872 mask 15 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 13872 mask 15 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 13872 mask 15 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 13872 mask 15 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 13872 mask 15 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 13872 mask 15 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 13872 mask 15 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 13872 mask 15 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 13872 mask 15 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 13872 mask 15 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 13872 mask 15 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 13872 mask 15 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 13872 mask 15 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 13872 mask 15 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 13872 mask 15 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 13872 mask 15 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 13872 mask 15 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 13872 mask 15 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 13872 mask 15 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 13872 mask 15 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 13872 mask 15 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 13872 mask 15 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 13872 mask 15 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 13872 mask 15 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 13872 mask 15 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 13872 mask 15 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 13872 mask 15 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 13872 mask 15 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 13872 mask 15 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 13872 mask 15 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 13872 mask 15 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 13872 mask 15 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 13872 mask 15 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 13872 mask 15 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 13872 mask 15 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 13872 mask 15 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 13872 mask 15 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 13872 mask 15 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 13872 mask 15 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 13872 mask 15 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 13872 mask 15 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 13872 mask 15 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 13872 mask 15 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 13872 mask 15 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 13872 mask 15 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 13872 mask 15 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 13872 mask 15 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 13872 mask 15 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 13872 mask 15 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 13872 mask 15 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 13872 mask 15 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 13872 mask 16 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 13872 mask 16 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 13872 mask 16 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 13872 mask 16 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 13872 mask 16 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 13872 mask 16 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 13872 mask 16 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 13872 mask 16 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 13872 mask 16 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 13872 mask 16 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 13872 mask 16 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 13872 mask 16 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 13872 mask 16 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 13872 mask 16 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 13872 mask 16 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 13872 mask 16 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 13872 mask 16 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 13872 mask 16 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 13872 mask 16 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 13872 mask 16 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 13872 mask 16 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 13872 mask 16 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 13872 mask 16 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 13872 mask 16 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 13872 mask 16 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 13872 mask 16 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 13872 mask 16 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 13872 mask 16 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 13872 mask 16 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 13872 mask 16 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 13872 mask 16 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 13872 mask 16 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 13872 mask 16 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 13872 mask 16 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 13872 mask 16 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 13872 mask 16 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 13872 mask 16 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 13872 mask 16 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 13872 mask 16 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 13872 mask 16 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 13872 mask 16 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 13872 mask 16 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 13872 mask 16 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 13872 mask 16 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 13872 mask 16 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 13872 mask 16 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 13872 mask 16 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 13872 mask 16 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 13872 mask 16 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 13872 mask 16 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 13872 mask 16 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 13872 mask 16 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 13872 mask 16 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 13872 mask 16 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 13872 mask 16 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 13872 mask 16 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 13872 mask 16 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 13872 mask 16 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 13872 mask 16 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 13872 mask 16 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 13872 mask 16 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 13872 mask 16 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 13872 mask 16 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 13872 mask 16 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 13872 mask 16 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 13872 mask 16 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 13872 mask 16 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 13872 mask 16 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 13872 mask 16 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 13872 mask 16 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 13872 mask 17 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 13872 mask 17 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 13872 mask 17 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 13872 mask 17 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 13872 mask 17 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 13872 mask 17 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 13872 mask 17 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 13872 mask 17 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 13872 mask 17 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 13872 mask 17 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 13872 mask 17 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 13872 mask 17 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 13872 mask 17 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 13872 mask 17 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 13872 mask 17 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 13872 mask 17 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 13872 mask 17 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 13872 mask 17 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 13872 mask 17 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 13872 mask 17 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 13872 mask 17 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 13872 mask 17 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 13872 mask 17 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 13872 mask 17 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 13872 mask 17 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 13872 mask 17 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 13872 mask 17 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 13872 mask 17 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 13872 mask 17 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 13872 mask 17 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 13872 mask 17 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 13872 mask 17 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 13872 mask 17 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 13872 mask 17 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 13872 mask 17 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 13872 mask 17 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 13872 mask 17 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 13872 mask 17 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 13872 mask 17 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 13872 mask 17 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 13872 mask 17 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 13872 mask 17 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 13872 mask 17 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 13872 mask 17 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 13872 mask 17 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 13872 mask 17 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 13872 mask 17 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 13872 mask 17 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 13872 mask 17 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 13872 mask 17 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 13872 mask 17 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 13872 mask 17 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 13872 mask 17 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 13872 mask 17 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 13872 mask 17 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 13872 mask 17 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 13872 mask 17 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 13872 mask 17 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 13872 mask 18 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 13872 mask 18 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 13872 mask 18 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 13872 mask 18 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 13872 mask 18 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 13872 mask 18 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 13872 mask 18 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 13872 mask 18 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 13872 mask 18 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 13872 mask 18 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 13872 mask 18 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 13872 mask 18 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 13872 mask 18 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 13872 mask 18 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 13872 mask 18 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 13872 mask 18 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 13872 mask 18 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 13872 mask 18 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 13872 mask 18 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 13872 mask 18 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 13872 mask 18 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 13872 mask 18 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 13872 mask 18 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 13872 mask 18 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 13872 mask 18 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 13872 mask 18 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 13872 mask 18 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 13872 mask 18 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 13872 mask 18 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 13872 mask 18 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 13872 mask 18 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 13872 mask 18 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 13872 mask 18 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 13872 mask 18 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 13872 mask 18 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 13872 mask 18 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 13872 mask 18 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 13872 mask 18 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 13872 mask 18 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 13872 mask 18 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 13872 mask 18 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 13872 mask 18 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 13872 mask 18 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 13872 mask 18 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 13872 mask 18 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 13872 mask 18 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 13872 mask 18 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 13872 mask 18 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 13872 mask 18 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 13872 mask 18 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 13872 mask 19 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 13872 mask 19 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 13872 mask 19 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 13872 mask 19 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 13872 mask 19 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 13872 mask 19 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 13872 mask 19 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 13872 mask 19 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 13872 mask 19 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 13872 mask 19 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 13872 mask 19 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 13872 mask 19 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 13872 mask 19 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 13872 mask 19 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 13872 mask 19 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 13872 mask 19 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 13872 mask 19 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 13872 mask 19 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 13872 mask 19 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 13872 mask 19 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 13872 mask 19 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 13872 mask 19 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 13872 mask 19 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 13872 mask 19 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 13872 mask 19 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 13872 mask 19 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 13872 mask 19 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 13872 mask 19 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 13872 mask 19 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 13872 mask 19 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 13872 mask 19 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 13872 mask 19 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 13872 mask 19 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 13872 mask 19 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 13872 mask 19 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 13872 mask 19 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 13872 mask 19 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 13872 mask 19 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 13872 mask 19 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 13872 mask 19 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 13872 mask 19 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 13872 mask 19 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 13872 mask 20 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 13872 mask 20 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 13872 mask 20 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 13872 mask 20 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 13872 mask 20 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 13872 mask 20 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 13872 mask 20 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 13872 mask 20 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 13872 mask 20 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 13872 mask 20 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 13872 mask 20 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 13872 mask 20 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 13872 mask 20 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 13872 mask 20 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 13872 mask 20 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 13872 mask 20 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 13872 mask 20 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 13872 mask 20 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 13872 mask 20 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 13872 mask 20 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 13872 mask 20 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 13872 mask 20 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 13872 mask 20 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 13872 mask 20 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 13872 mask 20 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 13872 mask 20 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 13872 mask 20 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 13872 mask 20 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 13872 mask 20 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 13872 mask 20 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 13872 mask 20 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 13872 mask 20 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 13872 mask 20 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 13872 mask 20 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 13872 mask 20 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 13872 mask 20 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 13872 mask 21 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 13872 mask 21 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 13872 mask 21 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 13872 mask 21 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 13872 mask 21 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 13872 mask 21 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 13872 mask 21 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 13872 mask 21 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 13872 mask 21 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 13872 mask 21 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 13872 mask 21 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 13872 mask 21 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 13872 mask 21 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 13872 mask 21 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 13872 mask 21 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 13872 mask 21 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 13872 mask 21 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 13872 mask 21 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 13872 mask 21 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 13872 mask 21 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 13872 mask 21 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 13872 mask 21 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 13872 mask 21 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 13872 mask 21 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 13872 mask 21 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 13872 mask 21 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 13872 mask 21 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 13872 mask 21 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 13872 mask 21 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 13872 mask 21 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 13872 mask 21 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 13872 mask 21 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 13872 mask 22 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 13872 mask 22 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 13872 mask 22 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 13872 mask 22 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 13872 mask 22 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 13872 mask 22 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 13872 mask 22 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 13872 mask 22 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 13872 mask 22 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 13872 mask 22 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 13872 mask 22 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 13872 mask 22 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 13872 mask 22 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 13872 mask 22 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 13872 mask 22 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 13872 mask 22 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 13872 mask 22 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 13872 mask 22 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 13872 mask 22 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 13872 mask 22 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 13872 mask 22 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 13872 mask 22 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 13872 mask 22 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 13872 mask 22 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 13872 mask 22 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 13872 mask 22 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 13872 mask 22 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 13872 mask 22 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 13872 mask 23 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 13872 mask 23 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 13872 mask 23 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 13872 mask 23 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 13872 mask 23 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 13872 mask 23 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 13872 mask 23 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 13872 mask 23 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 13872 mask 23 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 13872 mask 23 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 13872 mask 23 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 13872 mask 23 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 13872 mask 23 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 13872 mask 23 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 13872 mask 23 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 13872 mask 23 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 13872 mask 23 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 13872 mask 23 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 13872 mask 23 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 13872 mask 23 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 13872 mask 23 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 13872 mask 23 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 13872 mask 23 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 13872 mask 23 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 13872 mask 24 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 13872 mask 24 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 13872 mask 24 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 13872 mask 24 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 13872 mask 24 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 13872 mask 24 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 13872 mask 24 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 13872 mask 24 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 13872 mask 24 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 13872 mask 24 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 13872 mask 24 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 13872 mask 24 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 13872 mask 24 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 13872 mask 24 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 13872 mask 24 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 13872 mask 24 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 13872 mask 24 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 13872 mask 24 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 13872 mask 24 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 13872 mask 24 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 13872 mask 25 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 13872 mask 25 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 13872 mask 25 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 13872 mask 25 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 13872 mask 25 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 13872 mask 25 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 13872 mask 25 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 13872 mask 25 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 13872 mask 25 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 13872 mask 25 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 13872 mask 25 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 13872 mask 25 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 13872 mask 25 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 13872 mask 25 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 13872 mask 25 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 13872 mask 25 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 13872 mask 25 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 13872 mask 25 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 13872 mask 25 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 13872 mask 25 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 13872 mask 26 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 13872 mask 26 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 13872 mask 26 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 13872 mask 26 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 13872 mask 26 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 13872 mask 26 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 13872 mask 26 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 13872 mask 26 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 13872 mask 26 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 13872 mask 26 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 13872 mask 26 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 13872 mask 26 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 13872 mask 26 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 13872 mask 26 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 13872 mask 26 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 13872 mask 26 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 13872 mask 27 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 13872 mask 27 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 13872 mask 27 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 13872 mask 27 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 13872 mask 27 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 13872 mask 27 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 13872 mask 27 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 13872 mask 27 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 13872 mask 27 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 13872 mask 27 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 13872 mask 27 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 13872 mask 27 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 13872 mask 27 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 13872 mask 27 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 13872 mask 27 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 13872 mask 27 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 13872 mask 28 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 13872 mask 28 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 13872 mask 28 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 13872 mask 28 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 13872 mask 28 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 13872 mask 28 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 13872 mask 28 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 13872 mask 28 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 13872 mask 28 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 13872 mask 28 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 13872 mask 28 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 13872 mask 28 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 13872 mask 29 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 13872 mask 29 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 13872 mask 29 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 13872 mask 29 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 13872 mask 29 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 13872 mask 29 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 13872 mask 29 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 13872 mask 29 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 13872 mask 29 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 13872 mask 29 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 13872 mask 29 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 13872 mask 29 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 13872 mask 30 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 13872 mask 30 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 13872 mask 30 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 13872 mask 30 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 13872 mask 30 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 13872 mask 30 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 13872 mask 30 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 13872 mask 30 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 13872 mask 30 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 13872 mask 30 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 13872 mask 30 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 13872 mask 30 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 13872 mask 31 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 13872 mask 31 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 13872 mask 31 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 13872 mask 31 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 13872 mask 31 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 13872 mask 31 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 13872 mask 31 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 13872 mask 31 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 13872 mask 31 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 13872 mask 31 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 13872 mask 32 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 13872 mask 32 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 13872 mask 32 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 13872 mask 32 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 13872 mask 32 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 13872 mask 32 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 13872 mask 32 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 13872 mask 32 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 13872 mask 33 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 13872 mask 33 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 13872 mask 33 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 13872 mask 33 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 13872 mask 33 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 13872 mask 33 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 13872 mask 33 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 13872 mask 33 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 13872 mask 33 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 13872 mask 33 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 13872 mask 34 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 13872 mask 34 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 13872 mask 34 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 13872 mask 34 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 13872 mask 34 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 13872 mask 34 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 13872 mask 35 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 13872 mask 35 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 13872 mask 35 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 13872 mask 35 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 13872 mask 35 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 13872 mask 35 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 13872 mask 35 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 13872 mask 35 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 13872 mask 36 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 13872 mask 36 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 13872 mask 36 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 13872 mask 36 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 13872 mask 36 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 13872 mask 36 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 13872 mask 37 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 13872 mask 37 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 13872 mask 37 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 13872 mask 37 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 13872 mask 37 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 13872 mask 37 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 13872 mask 38 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 13872 mask 38 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 13872 mask 38 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 13872 mask 38 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 13872 mask 38 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 13872 mask 38 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 13872 mask 39 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 13872 mask 39 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 13872 mask 39 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 13872 mask 39 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 13872 mask 40 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 13872 mask 40 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 13872 mask 40 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 13872 mask 40 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 13872 mask 40 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 13872 mask 40 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 13872 mask 41 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 13872 mask 41 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 13872 mask 41 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 13872 mask 41 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 13872 mask 42 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 13872 mask 42 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 13872 mask 42 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 13872 mask 42 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 13872 mask 43 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 13872 mask 43 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 13872 mask 43 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 13872 mask 43 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 13872 mask 44 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 13872 mask 44 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 13872 mask 45 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 13872 mask 45 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z650 : State := eval% ((advance 13872 mask 45 z649).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step649 : advance 13872 mask 45 z649 = some z650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z651 : State := eval% ((advance 13872 mask 46 z650).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step650 : advance 13872 mask 46 z650 = some z651 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z652 : State := eval% ((advance 13872 mask 46 z651).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step651 : advance 13872 mask 46 z651 = some z652 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z653 : State := eval% ((advance 13872 mask 47 z652).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step652 : advance 13872 mask 47 z652 = some z653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z654 : State := eval% ((advance 13872 mask 48 z653).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step653 : advance 13872 mask 48 z653 = some z654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z655 : State := eval% ((advance 13872 mask 49 z654).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step654 : advance 13872 mask 49 z654 = some z655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z656 : State := eval% ((advance 13872 mask 49 z655).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step655 : advance 13872 mask 49 z655 = some z656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 : State := eval% ((advance 13872 mask 50 z656).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step656 : advance 13872 mask 50 z656 = some z657 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z658 : State := eval% ((advance 13872 mask 51 z657).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step657 : advance 13872 mask 51 z657 = some z658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z659 : State := eval% ((advance 13872 mask 52 z658).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step658 : advance 13872 mask 52 z658 = some z659 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z660 : State := eval% ((advance 13872 mask 53 z659).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step659 : advance 13872 mask 53 z659 = some z660 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z661 : State := eval% ((advance 13872 mask 54 z660).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step660 : advance 13872 mask 54 z660 = some z661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z662 : State := eval% ((advance 13872 mask 55 z661).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step661 : advance 13872 mask 55 z661 = some z662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 : State := eval% ((advance 13872 mask 56 z662).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step662 : advance 13872 mask 56 z662 = some z663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z664 : State := eval% ((advance 13872 mask 57 z663).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step663 : advance 13872 mask 57 z663 = some z664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z665 : State := eval% ((advance 13872 mask 59 z664).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step664 : advance 13872 mask 59 z664 = some z665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z666 : State := eval% ((advance 13872 mask 60 z665).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step665 : advance 13872 mask 60 z665 = some z666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z667 : State := eval% ((advance 13872 mask 61 z666).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step666 : advance 13872 mask 61 z666 = some z667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z668 : State := eval% ((advance 13872 mask 63 z667).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step667 : advance 13872 mask 63 z667 = some z668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z669 : State := eval% ((advance 13872 mask 65 z668).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step668 : advance 13872 mask 65 z668 = some z669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 : State := eval% ((advance 13872 mask 66 z669).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step669 : advance 13872 mask 66 z669 = some z670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z671 : State := eval% ((advance 13872 mask 68 z670).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step670 : advance 13872 mask 68 z670 = some z671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z672 : State := eval% ((advance 13872 mask 71 z671).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step671 : advance 13872 mask 71 z671 = some z672 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z673 : State := eval% ((advance 13872 mask 73 z672).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step672 : advance 13872 mask 73 z672 = some z673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z674 : State := eval% ((advance 13872 mask 76 z673).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step673 : advance 13872 mask 76 z673 = some z674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z675 : State := eval% ((advance 13872 mask 79 z674).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step674 : advance 13872 mask 79 z674 = some z675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z676 : State := eval% ((advance 13872 mask 82 z675).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step675 : advance 13872 mask 82 z675 = some z676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z677 : State := eval% ((advance 13872 mask 86 z676).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step676 : advance 13872 mask 86 z676 = some z677 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z678 : State := eval% ((advance 13872 mask 90 z677).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step677 : advance 13872 mask 90 z677 = some z678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z679 : State := eval% ((advance 13872 mask 96 z678).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step678 : advance 13872 mask 96 z678 = some z679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z680 : State := eval% ((advance 13872 mask 102 z679).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step679 : advance 13872 mask 102 z679 = some z680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z681 : State := eval% ((advance 13872 mask 109 z680).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step680 : advance 13872 mask 109 z680 = some z681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 : State := eval% ((advance 13872 mask 119 z681).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step681 : advance 13872 mask 119 z681 = some z682 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z683 : State := eval% ((advance 13872 mask 131 z682).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step682 : advance 13872 mask 131 z682 = some z683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z684 : State := eval% ((advance 13872 mask 148 z683).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step683 : advance 13872 mask 148 z683 = some z684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z685 : State := eval% ((advance 13872 mask 173 z684).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step684 : advance 13872 mask 173 z684 = some z685 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z686 : State := eval% ((advance 13872 mask 215 z685).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step685 : advance 13872 mask 215 z685 = some z686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z687 : State := eval% ((advance 13872 mask 308 z686).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step686 : advance 13872 mask 308 z686 = some z687 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z688 : State := eval% ((advance 13872 mask 185 z687).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step687 : advance 13872 mask 185 z687 = some z688 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 13872 mask 1 z688 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 34 34 178 P 14228 ops=true :=
  PivotSteps.verify_of_pass 12 34 34 178 P 14228 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 13872 mask 10 14218 z0 z1 step0 (PivotSteps.append 13872 mask 10 14208 z1 z2 step1 (PivotSteps.append 13872 mask 10 14198 z2 z3 step2 (PivotSteps.append 13872 mask 10 14188 z3 z4 step3 (PivotSteps.append 13872 mask 10 14178 z4 z5 step4 (PivotSteps.append 13872 mask 10 14168 z5 z6 step5 (PivotSteps.append 13872 mask 10 14158 z6 z7 step6 (PivotSteps.append 13872 mask 10 14148 z7 z8 step7 (PivotSteps.append 13872 mask 10 14138 z8 z9 step8 (PivotSteps.append 13872 mask 10 14128 z9 z10 step9 (PivotSteps.append 13872 mask 10 14118 z10 z11 step10 (PivotSteps.append 13872 mask 10 14108 z11 z12 step11 (PivotSteps.append 13872 mask 10 14098 z12 z13 step12 (PivotSteps.append 13872 mask 10 14088 z13 z14 step13 (PivotSteps.append 13872 mask 10 14078 z14 z15 step14 (PivotSteps.append 13872 mask 10 14068 z15 z16 step15 (PivotSteps.append 13872 mask 10 14058 z16 z17 step16 (PivotSteps.append 13872 mask 10 14048 z17 z18 step17 (PivotSteps.append 13872 mask 10 14038 z18 z19 step18 (PivotSteps.append 13872 mask 10 14028 z19 z20 step19 (PivotSteps.append 13872 mask 10 14018 z20 z21 step20 (PivotSteps.append 13872 mask 10 14008 z21 z22 step21 (PivotSteps.append 13872 mask 10 13998 z22 z23 step22 (PivotSteps.append 13872 mask 10 13988 z23 z24 step23 (PivotSteps.append 13872 mask 10 13978 z24 z25 step24 (PivotSteps.append 13872 mask 10 13968 z25 z26 step25 (PivotSteps.append 13872 mask 10 13958 z26 z27 step26 (PivotSteps.append 13872 mask 10 13948 z27 z28 step27 (PivotSteps.append 13872 mask 10 13938 z28 z29 step28 (PivotSteps.append 13872 mask 10 13928 z29 z30 step29 (PivotSteps.append 13872 mask 10 13918 z30 z31 step30 (PivotSteps.append 13872 mask 10 13908 z31 z32 step31 (PivotSteps.append 13872 mask 10 13898 z32 z33 step32 (PivotSteps.append 13872 mask 10 13888 z33 z34 step33 (PivotSteps.append 13872 mask 10 13878 z34 z35 step34 (PivotSteps.append 13872 mask 10 13868 z35 z36 step35 (PivotSteps.append 13872 mask 11 13857 z36 z37 step36 (PivotSteps.append 13872 mask 11 13846 z37 z38 step37 (PivotSteps.append 13872 mask 11 13835 z38 z39 step38 (PivotSteps.append 13872 mask 11 13824 z39 z40 step39 (PivotSteps.append 13872 mask 11 13813 z40 z41 step40 (PivotSteps.append 13872 mask 11 13802 z41 z42 step41 (PivotSteps.append 13872 mask 11 13791 z42 z43 step42 (PivotSteps.append 13872 mask 11 13780 z43 z44 step43 (PivotSteps.append 13872 mask 11 13769 z44 z45 step44 (PivotSteps.append 13872 mask 11 13758 z45 z46 step45 (PivotSteps.append 13872 mask 11 13747 z46 z47 step46 (PivotSteps.append 13872 mask 11 13736 z47 z48 step47 (PivotSteps.append 13872 mask 11 13725 z48 z49 step48 (PivotSteps.append 13872 mask 11 13714 z49 z50 step49 (PivotSteps.append 13872 mask 11 13703 z50 z51 step50 (PivotSteps.append 13872 mask 11 13692 z51 z52 step51 (PivotSteps.append 13872 mask 11 13681 z52 z53 step52 (PivotSteps.append 13872 mask 11 13670 z53 z54 step53 (PivotSteps.append 13872 mask 11 13659 z54 z55 step54 (PivotSteps.append 13872 mask 11 13648 z55 z56 step55 (PivotSteps.append 13872 mask 11 13637 z56 z57 step56 (PivotSteps.append 13872 mask 11 13626 z57 z58 step57 (PivotSteps.append 13872 mask 11 13615 z58 z59 step58 (PivotSteps.append 13872 mask 11 13604 z59 z60 step59 (PivotSteps.append 13872 mask 11 13593 z60 z61 step60 (PivotSteps.append 13872 mask 11 13582 z61 z62 step61 (PivotSteps.append 13872 mask 11 13571 z62 z63 step62 (PivotSteps.append 13872 mask 11 13560 z63 z64 step63 (PivotSteps.append 13872 mask 11 13549 z64 z65 step64 (PivotSteps.append 13872 mask 11 13538 z65 z66 step65 (PivotSteps.append 13872 mask 11 13527 z66 z67 step66 (PivotSteps.append 13872 mask 11 13516 z67 z68 step67 (PivotSteps.append 13872 mask 11 13505 z68 z69 step68 (PivotSteps.append 13872 mask 11 13494 z69 z70 step69 (PivotSteps.append 13872 mask 11 13483 z70 z71 step70 (PivotSteps.append 13872 mask 11 13472 z71 z72 step71 (PivotSteps.append 13872 mask 11 13461 z72 z73 step72 (PivotSteps.append 13872 mask 11 13450 z73 z74 step73 (PivotSteps.append 13872 mask 11 13439 z74 z75 step74 (PivotSteps.append 13872 mask 11 13428 z75 z76 step75 (PivotSteps.append 13872 mask 11 13417 z76 z77 step76 (PivotSteps.append 13872 mask 11 13406 z77 z78 step77 (PivotSteps.append 13872 mask 11 13395 z78 z79 step78 (PivotSteps.append 13872 mask 11 13384 z79 z80 step79 (PivotSteps.append 13872 mask 11 13373 z80 z81 step80 (PivotSteps.append 13872 mask 11 13362 z81 z82 step81 (PivotSteps.append 13872 mask 11 13351 z82 z83 step82 (PivotSteps.append 13872 mask 11 13340 z83 z84 step83 (PivotSteps.append 13872 mask 11 13329 z84 z85 step84 (PivotSteps.append 13872 mask 11 13318 z85 z86 step85 (PivotSteps.append 13872 mask 11 13307 z86 z87 step86 (PivotSteps.append 13872 mask 11 13296 z87 z88 step87 (PivotSteps.append 13872 mask 11 13285 z88 z89 step88 (PivotSteps.append 13872 mask 11 13274 z89 z90 step89 (PivotSteps.append 13872 mask 11 13263 z90 z91 step90 (PivotSteps.append 13872 mask 11 13252 z91 z92 step91 (PivotSteps.append 13872 mask 11 13241 z92 z93 step92 (PivotSteps.append 13872 mask 11 13230 z93 z94 step93 (PivotSteps.append 13872 mask 11 13219 z94 z95 step94 (PivotSteps.append 13872 mask 11 13208 z95 z96 step95 (PivotSteps.append 13872 mask 11 13197 z96 z97 step96 (PivotSteps.append 13872 mask 11 13186 z97 z98 step97 (PivotSteps.append 13872 mask 11 13175 z98 z99 step98 (PivotSteps.append 13872 mask 11 13164 z99 z100 step99 (PivotSteps.append 13872 mask 11 13153 z100 z101 step100 (PivotSteps.append 13872 mask 11 13142 z101 z102 step101 (PivotSteps.append 13872 mask 11 13131 z102 z103 step102 (PivotSteps.append 13872 mask 11 13120 z103 z104 step103 (PivotSteps.append 13872 mask 11 13109 z104 z105 step104 (PivotSteps.append 13872 mask 11 13098 z105 z106 step105 (PivotSteps.append 13872 mask 11 13087 z106 z107 step106 (PivotSteps.append 13872 mask 11 13076 z107 z108 step107 (PivotSteps.append 13872 mask 11 13065 z108 z109 step108 (PivotSteps.append 13872 mask 11 13054 z109 z110 step109 (PivotSteps.append 13872 mask 11 13043 z110 z111 step110 (PivotSteps.append 13872 mask 11 13032 z111 z112 step111 (PivotSteps.append 13872 mask 11 13021 z112 z113 step112 (PivotSteps.append 13872 mask 11 13010 z113 z114 step113 (PivotSteps.append 13872 mask 11 12999 z114 z115 step114 (PivotSteps.append 13872 mask 11 12988 z115 z116 step115 (PivotSteps.append 13872 mask 11 12977 z116 z117 step116 (PivotSteps.append 13872 mask 11 12966 z117 z118 step117 (PivotSteps.append 13872 mask 11 12955 z118 z119 step118 (PivotSteps.append 13872 mask 11 12944 z119 z120 step119 (PivotSteps.append 13872 mask 11 12933 z120 z121 step120 (PivotSteps.append 13872 mask 11 12922 z121 z122 step121 (PivotSteps.append 13872 mask 11 12911 z122 z123 step122 (PivotSteps.append 13872 mask 11 12900 z123 z124 step123 (PivotSteps.append 13872 mask 11 12889 z124 z125 step124 (PivotSteps.append 13872 mask 11 12878 z125 z126 step125 (PivotSteps.append 13872 mask 11 12867 z126 z127 step126 (PivotSteps.append 13872 mask 11 12856 z127 z128 step127 (PivotSteps.append 13872 mask 11 12845 z128 z129 step128 (PivotSteps.append 13872 mask 11 12834 z129 z130 step129 (PivotSteps.append 13872 mask 11 12823 z130 z131 step130 (PivotSteps.append 13872 mask 11 12812 z131 z132 step131 (PivotSteps.append 13872 mask 11 12801 z132 z133 step132 (PivotSteps.append 13872 mask 11 12790 z133 z134 step133 (PivotSteps.append 13872 mask 11 12779 z134 z135 step134 (PivotSteps.append 13872 mask 11 12768 z135 z136 step135 (PivotSteps.append 13872 mask 11 12757 z136 z137 step136 (PivotSteps.append 13872 mask 11 12746 z137 z138 step137 (PivotSteps.append 13872 mask 11 12735 z138 z139 step138 (PivotSteps.append 13872 mask 11 12724 z139 z140 step139 (PivotSteps.append 13872 mask 11 12713 z140 z141 step140 (PivotSteps.append 13872 mask 12 12701 z141 z142 step141 (PivotSteps.append 13872 mask 12 12689 z142 z143 step142 (PivotSteps.append 13872 mask 12 12677 z143 z144 step143 (PivotSteps.append 13872 mask 12 12665 z144 z145 step144 (PivotSteps.append 13872 mask 12 12653 z145 z146 step145 (PivotSteps.append 13872 mask 12 12641 z146 z147 step146 (PivotSteps.append 13872 mask 12 12629 z147 z148 step147 (PivotSteps.append 13872 mask 12 12617 z148 z149 step148 (PivotSteps.append 13872 mask 12 12605 z149 z150 step149 (PivotSteps.append 13872 mask 12 12593 z150 z151 step150 (PivotSteps.append 13872 mask 12 12581 z151 z152 step151 (PivotSteps.append 13872 mask 12 12569 z152 z153 step152 (PivotSteps.append 13872 mask 12 12557 z153 z154 step153 (PivotSteps.append 13872 mask 12 12545 z154 z155 step154 (PivotSteps.append 13872 mask 12 12533 z155 z156 step155 (PivotSteps.append 13872 mask 12 12521 z156 z157 step156 (PivotSteps.append 13872 mask 12 12509 z157 z158 step157 (PivotSteps.append 13872 mask 12 12497 z158 z159 step158 (PivotSteps.append 13872 mask 12 12485 z159 z160 step159 (PivotSteps.append 13872 mask 12 12473 z160 z161 step160 (PivotSteps.append 13872 mask 12 12461 z161 z162 step161 (PivotSteps.append 13872 mask 12 12449 z162 z163 step162 (PivotSteps.append 13872 mask 12 12437 z163 z164 step163 (PivotSteps.append 13872 mask 12 12425 z164 z165 step164 (PivotSteps.append 13872 mask 12 12413 z165 z166 step165 (PivotSteps.append 13872 mask 12 12401 z166 z167 step166 (PivotSteps.append 13872 mask 12 12389 z167 z168 step167 (PivotSteps.append 13872 mask 12 12377 z168 z169 step168 (PivotSteps.append 13872 mask 12 12365 z169 z170 step169 (PivotSteps.append 13872 mask 12 12353 z170 z171 step170 (PivotSteps.append 13872 mask 12 12341 z171 z172 step171 (PivotSteps.append 13872 mask 12 12329 z172 z173 step172 (PivotSteps.append 13872 mask 12 12317 z173 z174 step173 (PivotSteps.append 13872 mask 12 12305 z174 z175 step174 (PivotSteps.append 13872 mask 12 12293 z175 z176 step175 (PivotSteps.append 13872 mask 12 12281 z176 z177 step176 (PivotSteps.append 13872 mask 12 12269 z177 z178 step177 (PivotSteps.append 13872 mask 12 12257 z178 z179 step178 (PivotSteps.append 13872 mask 12 12245 z179 z180 step179 (PivotSteps.append 13872 mask 12 12233 z180 z181 step180 (PivotSteps.append 13872 mask 12 12221 z181 z182 step181 (PivotSteps.append 13872 mask 12 12209 z182 z183 step182 (PivotSteps.append 13872 mask 12 12197 z183 z184 step183 (PivotSteps.append 13872 mask 12 12185 z184 z185 step184 (PivotSteps.append 13872 mask 12 12173 z185 z186 step185 (PivotSteps.append 13872 mask 12 12161 z186 z187 step186 (PivotSteps.append 13872 mask 12 12149 z187 z188 step187 (PivotSteps.append 13872 mask 12 12137 z188 z189 step188 (PivotSteps.append 13872 mask 12 12125 z189 z190 step189 (PivotSteps.append 13872 mask 12 12113 z190 z191 step190 (PivotSteps.append 13872 mask 12 12101 z191 z192 step191 (PivotSteps.append 13872 mask 12 12089 z192 z193 step192 (PivotSteps.append 13872 mask 12 12077 z193 z194 step193 (PivotSteps.append 13872 mask 12 12065 z194 z195 step194 (PivotSteps.append 13872 mask 12 12053 z195 z196 step195 (PivotSteps.append 13872 mask 12 12041 z196 z197 step196 (PivotSteps.append 13872 mask 12 12029 z197 z198 step197 (PivotSteps.append 13872 mask 12 12017 z198 z199 step198 (PivotSteps.append 13872 mask 12 12005 z199 z200 step199 (PivotSteps.append 13872 mask 12 11993 z200 z201 step200 (PivotSteps.append 13872 mask 12 11981 z201 z202 step201 (PivotSteps.append 13872 mask 12 11969 z202 z203 step202 (PivotSteps.append 13872 mask 12 11957 z203 z204 step203 (PivotSteps.append 13872 mask 12 11945 z204 z205 step204 (PivotSteps.append 13872 mask 12 11933 z205 z206 step205 (PivotSteps.append 13872 mask 12 11921 z206 z207 step206 (PivotSteps.append 13872 mask 12 11909 z207 z208 step207 (PivotSteps.append 13872 mask 12 11897 z208 z209 step208 (PivotSteps.append 13872 mask 12 11885 z209 z210 step209 (PivotSteps.append 13872 mask 12 11873 z210 z211 step210 (PivotSteps.append 13872 mask 12 11861 z211 z212 step211 (PivotSteps.append 13872 mask 12 11849 z212 z213 step212 (PivotSteps.append 13872 mask 12 11837 z213 z214 step213 (PivotSteps.append 13872 mask 12 11825 z214 z215 step214 (PivotSteps.append 13872 mask 12 11813 z215 z216 step215 (PivotSteps.append 13872 mask 12 11801 z216 z217 step216 (PivotSteps.append 13872 mask 12 11789 z217 z218 step217 (PivotSteps.append 13872 mask 12 11777 z218 z219 step218 (PivotSteps.append 13872 mask 12 11765 z219 z220 step219 (PivotSteps.append 13872 mask 12 11753 z220 z221 step220 (PivotSteps.append 13872 mask 12 11741 z221 z222 step221 (PivotSteps.append 13872 mask 12 11729 z222 z223 step222 (PivotSteps.append 13872 mask 13 11716 z223 z224 step223 (PivotSteps.append 13872 mask 13 11703 z224 z225 step224 (PivotSteps.append 13872 mask 13 11690 z225 z226 step225 (PivotSteps.append 13872 mask 13 11677 z226 z227 step226 (PivotSteps.append 13872 mask 13 11664 z227 z228 step227 (PivotSteps.append 13872 mask 13 11651 z228 z229 step228 (PivotSteps.append 13872 mask 13 11638 z229 z230 step229 (PivotSteps.append 13872 mask 13 11625 z230 z231 step230 (PivotSteps.append 13872 mask 13 11612 z231 z232 step231 (PivotSteps.append 13872 mask 13 11599 z232 z233 step232 (PivotSteps.append 13872 mask 13 11586 z233 z234 step233 (PivotSteps.append 13872 mask 13 11573 z234 z235 step234 (PivotSteps.append 13872 mask 13 11560 z235 z236 step235 (PivotSteps.append 13872 mask 13 11547 z236 z237 step236 (PivotSteps.append 13872 mask 13 11534 z237 z238 step237 (PivotSteps.append 13872 mask 13 11521 z238 z239 step238 (PivotSteps.append 13872 mask 13 11508 z239 z240 step239 (PivotSteps.append 13872 mask 13 11495 z240 z241 step240 (PivotSteps.append 13872 mask 13 11482 z241 z242 step241 (PivotSteps.append 13872 mask 13 11469 z242 z243 step242 (PivotSteps.append 13872 mask 13 11456 z243 z244 step243 (PivotSteps.append 13872 mask 13 11443 z244 z245 step244 (PivotSteps.append 13872 mask 13 11430 z245 z246 step245 (PivotSteps.append 13872 mask 13 11417 z246 z247 step246 (PivotSteps.append 13872 mask 13 11404 z247 z248 step247 (PivotSteps.append 13872 mask 13 11391 z248 z249 step248 (PivotSteps.append 13872 mask 13 11378 z249 z250 step249 (PivotSteps.append 13872 mask 13 11365 z250 z251 step250 (PivotSteps.append 13872 mask 13 11352 z251 z252 step251 (PivotSteps.append 13872 mask 13 11339 z252 z253 step252 (PivotSteps.append 13872 mask 13 11326 z253 z254 step253 (PivotSteps.append 13872 mask 13 11313 z254 z255 step254 (PivotSteps.append 13872 mask 13 11300 z255 z256 step255 (PivotSteps.append 13872 mask 13 11287 z256 z257 step256 (PivotSteps.append 13872 mask 13 11274 z257 z258 step257 (PivotSteps.append 13872 mask 13 11261 z258 z259 step258 (PivotSteps.append 13872 mask 13 11248 z259 z260 step259 (PivotSteps.append 13872 mask 13 11235 z260 z261 step260 (PivotSteps.append 13872 mask 13 11222 z261 z262 step261 (PivotSteps.append 13872 mask 13 11209 z262 z263 step262 (PivotSteps.append 13872 mask 13 11196 z263 z264 step263 (PivotSteps.append 13872 mask 13 11183 z264 z265 step264 (PivotSteps.append 13872 mask 13 11170 z265 z266 step265 (PivotSteps.append 13872 mask 13 11157 z266 z267 step266 (PivotSteps.append 13872 mask 13 11144 z267 z268 step267 (PivotSteps.append 13872 mask 13 11131 z268 z269 step268 (PivotSteps.append 13872 mask 13 11118 z269 z270 step269 (PivotSteps.append 13872 mask 13 11105 z270 z271 step270 (PivotSteps.append 13872 mask 13 11092 z271 z272 step271 (PivotSteps.append 13872 mask 13 11079 z272 z273 step272 (PivotSteps.append 13872 mask 13 11066 z273 z274 step273 (PivotSteps.append 13872 mask 13 11053 z274 z275 step274 (PivotSteps.append 13872 mask 13 11040 z275 z276 step275 (PivotSteps.append 13872 mask 13 11027 z276 z277 step276 (PivotSteps.append 13872 mask 13 11014 z277 z278 step277 (PivotSteps.append 13872 mask 13 11001 z278 z279 step278 (PivotSteps.append 13872 mask 13 10988 z279 z280 step279 (PivotSteps.append 13872 mask 13 10975 z280 z281 step280 (PivotSteps.append 13872 mask 13 10962 z281 z282 step281 (PivotSteps.append 13872 mask 13 10949 z282 z283 step282 (PivotSteps.append 13872 mask 13 10936 z283 z284 step283 (PivotSteps.append 13872 mask 13 10923 z284 z285 step284 (PivotSteps.append 13872 mask 13 10910 z285 z286 step285 (PivotSteps.append 13872 mask 13 10897 z286 z287 step286 (PivotSteps.append 13872 mask 14 10883 z287 z288 step287 (PivotSteps.append 13872 mask 14 10869 z288 z289 step288 (PivotSteps.append 13872 mask 14 10855 z289 z290 step289 (PivotSteps.append 13872 mask 14 10841 z290 z291 step290 (PivotSteps.append 13872 mask 14 10827 z291 z292 step291 (PivotSteps.append 13872 mask 14 10813 z292 z293 step292 (PivotSteps.append 13872 mask 14 10799 z293 z294 step293 (PivotSteps.append 13872 mask 14 10785 z294 z295 step294 (PivotSteps.append 13872 mask 14 10771 z295 z296 step295 (PivotSteps.append 13872 mask 14 10757 z296 z297 step296 (PivotSteps.append 13872 mask 14 10743 z297 z298 step297 (PivotSteps.append 13872 mask 14 10729 z298 z299 step298 (PivotSteps.append 13872 mask 14 10715 z299 z300 step299 (PivotSteps.append 13872 mask 14 10701 z300 z301 step300 (PivotSteps.append 13872 mask 14 10687 z301 z302 step301 (PivotSteps.append 13872 mask 14 10673 z302 z303 step302 (PivotSteps.append 13872 mask 14 10659 z303 z304 step303 (PivotSteps.append 13872 mask 14 10645 z304 z305 step304 (PivotSteps.append 13872 mask 14 10631 z305 z306 step305 (PivotSteps.append 13872 mask 14 10617 z306 z307 step306 (PivotSteps.append 13872 mask 14 10603 z307 z308 step307 (PivotSteps.append 13872 mask 14 10589 z308 z309 step308 (PivotSteps.append 13872 mask 14 10575 z309 z310 step309 (PivotSteps.append 13872 mask 14 10561 z310 z311 step310 (PivotSteps.append 13872 mask 14 10547 z311 z312 step311 (PivotSteps.append 13872 mask 14 10533 z312 z313 step312 (PivotSteps.append 13872 mask 14 10519 z313 z314 step313 (PivotSteps.append 13872 mask 14 10505 z314 z315 step314 (PivotSteps.append 13872 mask 14 10491 z315 z316 step315 (PivotSteps.append 13872 mask 14 10477 z316 z317 step316 (PivotSteps.append 13872 mask 14 10463 z317 z318 step317 (PivotSteps.append 13872 mask 14 10449 z318 z319 step318 (PivotSteps.append 13872 mask 14 10435 z319 z320 step319 (PivotSteps.append 13872 mask 14 10421 z320 z321 step320 (PivotSteps.append 13872 mask 14 10407 z321 z322 step321 (PivotSteps.append 13872 mask 14 10393 z322 z323 step322 (PivotSteps.append 13872 mask 14 10379 z323 z324 step323 (PivotSteps.append 13872 mask 14 10365 z324 z325 step324 (PivotSteps.append 13872 mask 14 10351 z325 z326 step325 (PivotSteps.append 13872 mask 14 10337 z326 z327 step326 (PivotSteps.append 13872 mask 14 10323 z327 z328 step327 (PivotSteps.append 13872 mask 14 10309 z328 z329 step328 (PivotSteps.append 13872 mask 14 10295 z329 z330 step329 (PivotSteps.append 13872 mask 14 10281 z330 z331 step330 (PivotSteps.append 13872 mask 14 10267 z331 z332 step331 (PivotSteps.append 13872 mask 14 10253 z332 z333 step332 (PivotSteps.append 13872 mask 14 10239 z333 z334 step333 (PivotSteps.append 13872 mask 14 10225 z334 z335 step334 (PivotSteps.append 13872 mask 14 10211 z335 z336 step335 (PivotSteps.append 13872 mask 14 10197 z336 z337 step336 (PivotSteps.append 13872 mask 14 10183 z337 z338 step337 (PivotSteps.append 13872 mask 14 10169 z338 z339 step338 (PivotSteps.append 13872 mask 15 10154 z339 z340 step339 (PivotSteps.append 13872 mask 15 10139 z340 z341 step340 (PivotSteps.append 13872 mask 15 10124 z341 z342 step341 (PivotSteps.append 13872 mask 15 10109 z342 z343 step342 (PivotSteps.append 13872 mask 15 10094 z343 z344 step343 (PivotSteps.append 13872 mask 15 10079 z344 z345 step344 (PivotSteps.append 13872 mask 15 10064 z345 z346 step345 (PivotSteps.append 13872 mask 15 10049 z346 z347 step346 (PivotSteps.append 13872 mask 15 10034 z347 z348 step347 (PivotSteps.append 13872 mask 15 10019 z348 z349 step348 (PivotSteps.append 13872 mask 15 10004 z349 z350 step349 (PivotSteps.append 13872 mask 15 9989 z350 z351 step350 (PivotSteps.append 13872 mask 15 9974 z351 z352 step351 (PivotSteps.append 13872 mask 15 9959 z352 z353 step352 (PivotSteps.append 13872 mask 15 9944 z353 z354 step353 (PivotSteps.append 13872 mask 15 9929 z354 z355 step354 (PivotSteps.append 13872 mask 15 9914 z355 z356 step355 (PivotSteps.append 13872 mask 15 9899 z356 z357 step356 (PivotSteps.append 13872 mask 15 9884 z357 z358 step357 (PivotSteps.append 13872 mask 15 9869 z358 z359 step358 (PivotSteps.append 13872 mask 15 9854 z359 z360 step359 (PivotSteps.append 13872 mask 15 9839 z360 z361 step360 (PivotSteps.append 13872 mask 15 9824 z361 z362 step361 (PivotSteps.append 13872 mask 15 9809 z362 z363 step362 (PivotSteps.append 13872 mask 15 9794 z363 z364 step363 (PivotSteps.append 13872 mask 15 9779 z364 z365 step364 (PivotSteps.append 13872 mask 15 9764 z365 z366 step365 (PivotSteps.append 13872 mask 15 9749 z366 z367 step366 (PivotSteps.append 13872 mask 15 9734 z367 z368 step367 (PivotSteps.append 13872 mask 15 9719 z368 z369 step368 (PivotSteps.append 13872 mask 15 9704 z369 z370 step369 (PivotSteps.append 13872 mask 15 9689 z370 z371 step370 (PivotSteps.append 13872 mask 15 9674 z371 z372 step371 (PivotSteps.append 13872 mask 15 9659 z372 z373 step372 (PivotSteps.append 13872 mask 15 9644 z373 z374 step373 (PivotSteps.append 13872 mask 15 9629 z374 z375 step374 (PivotSteps.append 13872 mask 15 9614 z375 z376 step375 (PivotSteps.append 13872 mask 15 9599 z376 z377 step376 (PivotSteps.append 13872 mask 15 9584 z377 z378 step377 (PivotSteps.append 13872 mask 15 9569 z378 z379 step378 (PivotSteps.append 13872 mask 15 9554 z379 z380 step379 (PivotSteps.append 13872 mask 15 9539 z380 z381 step380 (PivotSteps.append 13872 mask 15 9524 z381 z382 step381 (PivotSteps.append 13872 mask 16 9508 z382 z383 step382 (PivotSteps.append 13872 mask 16 9492 z383 z384 step383 (PivotSteps.append 13872 mask 16 9476 z384 z385 step384 (PivotSteps.append 13872 mask 16 9460 z385 z386 step385 (PivotSteps.append 13872 mask 16 9444 z386 z387 step386 (PivotSteps.append 13872 mask 16 9428 z387 z388 step387 (PivotSteps.append 13872 mask 16 9412 z388 z389 step388 (PivotSteps.append 13872 mask 16 9396 z389 z390 step389 (PivotSteps.append 13872 mask 16 9380 z390 z391 step390 (PivotSteps.append 13872 mask 16 9364 z391 z392 step391 (PivotSteps.append 13872 mask 16 9348 z392 z393 step392 (PivotSteps.append 13872 mask 16 9332 z393 z394 step393 (PivotSteps.append 13872 mask 16 9316 z394 z395 step394 (PivotSteps.append 13872 mask 16 9300 z395 z396 step395 (PivotSteps.append 13872 mask 16 9284 z396 z397 step396 (PivotSteps.append 13872 mask 16 9268 z397 z398 step397 (PivotSteps.append 13872 mask 16 9252 z398 z399 step398 (PivotSteps.append 13872 mask 16 9236 z399 z400 step399 (PivotSteps.append 13872 mask 16 9220 z400 z401 step400 (PivotSteps.append 13872 mask 16 9204 z401 z402 step401 (PivotSteps.append 13872 mask 16 9188 z402 z403 step402 (PivotSteps.append 13872 mask 16 9172 z403 z404 step403 (PivotSteps.append 13872 mask 16 9156 z404 z405 step404 (PivotSteps.append 13872 mask 16 9140 z405 z406 step405 (PivotSteps.append 13872 mask 16 9124 z406 z407 step406 (PivotSteps.append 13872 mask 16 9108 z407 z408 step407 (PivotSteps.append 13872 mask 16 9092 z408 z409 step408 (PivotSteps.append 13872 mask 16 9076 z409 z410 step409 (PivotSteps.append 13872 mask 16 9060 z410 z411 step410 (PivotSteps.append 13872 mask 16 9044 z411 z412 step411 (PivotSteps.append 13872 mask 16 9028 z412 z413 step412 (PivotSteps.append 13872 mask 16 9012 z413 z414 step413 (PivotSteps.append 13872 mask 16 8996 z414 z415 step414 (PivotSteps.append 13872 mask 16 8980 z415 z416 step415 (PivotSteps.append 13872 mask 16 8964 z416 z417 step416 (PivotSteps.append 13872 mask 17 8947 z417 z418 step417 (PivotSteps.append 13872 mask 17 8930 z418 z419 step418 (PivotSteps.append 13872 mask 17 8913 z419 z420 step419 (PivotSteps.append 13872 mask 17 8896 z420 z421 step420 (PivotSteps.append 13872 mask 17 8879 z421 z422 step421 (PivotSteps.append 13872 mask 17 8862 z422 z423 step422 (PivotSteps.append 13872 mask 17 8845 z423 z424 step423 (PivotSteps.append 13872 mask 17 8828 z424 z425 step424 (PivotSteps.append 13872 mask 17 8811 z425 z426 step425 (PivotSteps.append 13872 mask 17 8794 z426 z427 step426 (PivotSteps.append 13872 mask 17 8777 z427 z428 step427 (PivotSteps.append 13872 mask 17 8760 z428 z429 step428 (PivotSteps.append 13872 mask 17 8743 z429 z430 step429 (PivotSteps.append 13872 mask 17 8726 z430 z431 step430 (PivotSteps.append 13872 mask 17 8709 z431 z432 step431 (PivotSteps.append 13872 mask 17 8692 z432 z433 step432 (PivotSteps.append 13872 mask 17 8675 z433 z434 step433 (PivotSteps.append 13872 mask 17 8658 z434 z435 step434 (PivotSteps.append 13872 mask 17 8641 z435 z436 step435 (PivotSteps.append 13872 mask 17 8624 z436 z437 step436 (PivotSteps.append 13872 mask 17 8607 z437 z438 step437 (PivotSteps.append 13872 mask 17 8590 z438 z439 step438 (PivotSteps.append 13872 mask 17 8573 z439 z440 step439 (PivotSteps.append 13872 mask 17 8556 z440 z441 step440 (PivotSteps.append 13872 mask 17 8539 z441 z442 step441 (PivotSteps.append 13872 mask 17 8522 z442 z443 step442 (PivotSteps.append 13872 mask 17 8505 z443 z444 step443 (PivotSteps.append 13872 mask 17 8488 z444 z445 step444 (PivotSteps.append 13872 mask 17 8471 z445 z446 step445 (PivotSteps.append 13872 mask 18 8453 z446 z447 step446 (PivotSteps.append 13872 mask 18 8435 z447 z448 step447 (PivotSteps.append 13872 mask 18 8417 z448 z449 step448 (PivotSteps.append 13872 mask 18 8399 z449 z450 step449 (PivotSteps.append 13872 mask 18 8381 z450 z451 step450 (PivotSteps.append 13872 mask 18 8363 z451 z452 step451 (PivotSteps.append 13872 mask 18 8345 z452 z453 step452 (PivotSteps.append 13872 mask 18 8327 z453 z454 step453 (PivotSteps.append 13872 mask 18 8309 z454 z455 step454 (PivotSteps.append 13872 mask 18 8291 z455 z456 step455 (PivotSteps.append 13872 mask 18 8273 z456 z457 step456 (PivotSteps.append 13872 mask 18 8255 z457 z458 step457 (PivotSteps.append 13872 mask 18 8237 z458 z459 step458 (PivotSteps.append 13872 mask 18 8219 z459 z460 step459 (PivotSteps.append 13872 mask 18 8201 z460 z461 step460 (PivotSteps.append 13872 mask 18 8183 z461 z462 step461 (PivotSteps.append 13872 mask 18 8165 z462 z463 step462 (PivotSteps.append 13872 mask 18 8147 z463 z464 step463 (PivotSteps.append 13872 mask 18 8129 z464 z465 step464 (PivotSteps.append 13872 mask 18 8111 z465 z466 step465 (PivotSteps.append 13872 mask 18 8093 z466 z467 step466 (PivotSteps.append 13872 mask 18 8075 z467 z468 step467 (PivotSteps.append 13872 mask 18 8057 z468 z469 step468 (PivotSteps.append 13872 mask 18 8039 z469 z470 step469 (PivotSteps.append 13872 mask 18 8021 z470 z471 step470 (PivotSteps.append 13872 mask 19 8002 z471 z472 step471 (PivotSteps.append 13872 mask 19 7983 z472 z473 step472 (PivotSteps.append 13872 mask 19 7964 z473 z474 step473 (PivotSteps.append 13872 mask 19 7945 z474 z475 step474 (PivotSteps.append 13872 mask 19 7926 z475 z476 step475 (PivotSteps.append 13872 mask 19 7907 z476 z477 step476 (PivotSteps.append 13872 mask 19 7888 z477 z478 step477 (PivotSteps.append 13872 mask 19 7869 z478 z479 step478 (PivotSteps.append 13872 mask 19 7850 z479 z480 step479 (PivotSteps.append 13872 mask 19 7831 z480 z481 step480 (PivotSteps.append 13872 mask 19 7812 z481 z482 step481 (PivotSteps.append 13872 mask 19 7793 z482 z483 step482 (PivotSteps.append 13872 mask 19 7774 z483 z484 step483 (PivotSteps.append 13872 mask 19 7755 z484 z485 step484 (PivotSteps.append 13872 mask 19 7736 z485 z486 step485 (PivotSteps.append 13872 mask 19 7717 z486 z487 step486 (PivotSteps.append 13872 mask 19 7698 z487 z488 step487 (PivotSteps.append 13872 mask 19 7679 z488 z489 step488 (PivotSteps.append 13872 mask 19 7660 z489 z490 step489 (PivotSteps.append 13872 mask 19 7641 z490 z491 step490 (PivotSteps.append 13872 mask 19 7622 z491 z492 step491 (PivotSteps.append 13872 mask 20 7602 z492 z493 step492 (PivotSteps.append 13872 mask 20 7582 z493 z494 step493 (PivotSteps.append 13872 mask 20 7562 z494 z495 step494 (PivotSteps.append 13872 mask 20 7542 z495 z496 step495 (PivotSteps.append 13872 mask 20 7522 z496 z497 step496 (PivotSteps.append 13872 mask 20 7502 z497 z498 step497 (PivotSteps.append 13872 mask 20 7482 z498 z499 step498 (PivotSteps.append 13872 mask 20 7462 z499 z500 step499 (PivotSteps.append 13872 mask 20 7442 z500 z501 step500 (PivotSteps.append 13872 mask 20 7422 z501 z502 step501 (PivotSteps.append 13872 mask 20 7402 z502 z503 step502 (PivotSteps.append 13872 mask 20 7382 z503 z504 step503 (PivotSteps.append 13872 mask 20 7362 z504 z505 step504 (PivotSteps.append 13872 mask 20 7342 z505 z506 step505 (PivotSteps.append 13872 mask 20 7322 z506 z507 step506 (PivotSteps.append 13872 mask 20 7302 z507 z508 step507 (PivotSteps.append 13872 mask 20 7282 z508 z509 step508 (PivotSteps.append 13872 mask 20 7262 z509 z510 step509 (PivotSteps.append 13872 mask 21 7241 z510 z511 step510 (PivotSteps.append 13872 mask 21 7220 z511 z512 step511 (PivotSteps.append 13872 mask 21 7199 z512 z513 step512 (PivotSteps.append 13872 mask 21 7178 z513 z514 step513 (PivotSteps.append 13872 mask 21 7157 z514 z515 step514 (PivotSteps.append 13872 mask 21 7136 z515 z516 step515 (PivotSteps.append 13872 mask 21 7115 z516 z517 step516 (PivotSteps.append 13872 mask 21 7094 z517 z518 step517 (PivotSteps.append 13872 mask 21 7073 z518 z519 step518 (PivotSteps.append 13872 mask 21 7052 z519 z520 step519 (PivotSteps.append 13872 mask 21 7031 z520 z521 step520 (PivotSteps.append 13872 mask 21 7010 z521 z522 step521 (PivotSteps.append 13872 mask 21 6989 z522 z523 step522 (PivotSteps.append 13872 mask 21 6968 z523 z524 step523 (PivotSteps.append 13872 mask 21 6947 z524 z525 step524 (PivotSteps.append 13872 mask 21 6926 z525 z526 step525 (PivotSteps.append 13872 mask 22 6904 z526 z527 step526 (PivotSteps.append 13872 mask 22 6882 z527 z528 step527 (PivotSteps.append 13872 mask 22 6860 z528 z529 step528 (PivotSteps.append 13872 mask 22 6838 z529 z530 step529 (PivotSteps.append 13872 mask 22 6816 z530 z531 step530 (PivotSteps.append 13872 mask 22 6794 z531 z532 step531 (PivotSteps.append 13872 mask 22 6772 z532 z533 step532 (PivotSteps.append 13872 mask 22 6750 z533 z534 step533 (PivotSteps.append 13872 mask 22 6728 z534 z535 step534 (PivotSteps.append 13872 mask 22 6706 z535 z536 step535 (PivotSteps.append 13872 mask 22 6684 z536 z537 step536 (PivotSteps.append 13872 mask 22 6662 z537 z538 step537 (PivotSteps.append 13872 mask 22 6640 z538 z539 step538 (PivotSteps.append 13872 mask 22 6618 z539 z540 step539 (PivotSteps.append 13872 mask 23 6595 z540 z541 step540 (PivotSteps.append 13872 mask 23 6572 z541 z542 step541 (PivotSteps.append 13872 mask 23 6549 z542 z543 step542 (PivotSteps.append 13872 mask 23 6526 z543 z544 step543 (PivotSteps.append 13872 mask 23 6503 z544 z545 step544 (PivotSteps.append 13872 mask 23 6480 z545 z546 step545 (PivotSteps.append 13872 mask 23 6457 z546 z547 step546 (PivotSteps.append 13872 mask 23 6434 z547 z548 step547 (PivotSteps.append 13872 mask 23 6411 z548 z549 step548 (PivotSteps.append 13872 mask 23 6388 z549 z550 step549 (PivotSteps.append 13872 mask 23 6365 z550 z551 step550 (PivotSteps.append 13872 mask 23 6342 z551 z552 step551 (PivotSteps.append 13872 mask 24 6318 z552 z553 step552 (PivotSteps.append 13872 mask 24 6294 z553 z554 step553 (PivotSteps.append 13872 mask 24 6270 z554 z555 step554 (PivotSteps.append 13872 mask 24 6246 z555 z556 step555 (PivotSteps.append 13872 mask 24 6222 z556 z557 step556 (PivotSteps.append 13872 mask 24 6198 z557 z558 step557 (PivotSteps.append 13872 mask 24 6174 z558 z559 step558 (PivotSteps.append 13872 mask 24 6150 z559 z560 step559 (PivotSteps.append 13872 mask 24 6126 z560 z561 step560 (PivotSteps.append 13872 mask 24 6102 z561 z562 step561 (PivotSteps.append 13872 mask 25 6077 z562 z563 step562 (PivotSteps.append 13872 mask 25 6052 z563 z564 step563 (PivotSteps.append 13872 mask 25 6027 z564 z565 step564 (PivotSteps.append 13872 mask 25 6002 z565 z566 step565 (PivotSteps.append 13872 mask 25 5977 z566 z567 step566 (PivotSteps.append 13872 mask 25 5952 z567 z568 step567 (PivotSteps.append 13872 mask 25 5927 z568 z569 step568 (PivotSteps.append 13872 mask 25 5902 z569 z570 step569 (PivotSteps.append 13872 mask 25 5877 z570 z571 step570 (PivotSteps.append 13872 mask 25 5852 z571 z572 step571 (PivotSteps.append 13872 mask 26 5826 z572 z573 step572 (PivotSteps.append 13872 mask 26 5800 z573 z574 step573 (PivotSteps.append 13872 mask 26 5774 z574 z575 step574 (PivotSteps.append 13872 mask 26 5748 z575 z576 step575 (PivotSteps.append 13872 mask 26 5722 z576 z577 step576 (PivotSteps.append 13872 mask 26 5696 z577 z578 step577 (PivotSteps.append 13872 mask 26 5670 z578 z579 step578 (PivotSteps.append 13872 mask 26 5644 z579 z580 step579 (PivotSteps.append 13872 mask 27 5617 z580 z581 step580 (PivotSteps.append 13872 mask 27 5590 z581 z582 step581 (PivotSteps.append 13872 mask 27 5563 z582 z583 step582 (PivotSteps.append 13872 mask 27 5536 z583 z584 step583 (PivotSteps.append 13872 mask 27 5509 z584 z585 step584 (PivotSteps.append 13872 mask 27 5482 z585 z586 step585 (PivotSteps.append 13872 mask 27 5455 z586 z587 step586 (PivotSteps.append 13872 mask 27 5428 z587 z588 step587 (PivotSteps.append 13872 mask 28 5400 z588 z589 step588 (PivotSteps.append 13872 mask 28 5372 z589 z590 step589 (PivotSteps.append 13872 mask 28 5344 z590 z591 step590 (PivotSteps.append 13872 mask 28 5316 z591 z592 step591 (PivotSteps.append 13872 mask 28 5288 z592 z593 step592 (PivotSteps.append 13872 mask 28 5260 z593 z594 step593 (PivotSteps.append 13872 mask 29 5231 z594 z595 step594 (PivotSteps.append 13872 mask 29 5202 z595 z596 step595 (PivotSteps.append 13872 mask 29 5173 z596 z597 step596 (PivotSteps.append 13872 mask 29 5144 z597 z598 step597 (PivotSteps.append 13872 mask 29 5115 z598 z599 step598 (PivotSteps.append 13872 mask 29 5086 z599 z600 step599 (PivotSteps.append 13872 mask 30 5056 z600 z601 step600 (PivotSteps.append 13872 mask 30 5026 z601 z602 step601 (PivotSteps.append 13872 mask 30 4996 z602 z603 step602 (PivotSteps.append 13872 mask 30 4966 z603 z604 step603 (PivotSteps.append 13872 mask 30 4936 z604 z605 step604 (PivotSteps.append 13872 mask 30 4906 z605 z606 step605 (PivotSteps.append 13872 mask 31 4875 z606 z607 step606 (PivotSteps.append 13872 mask 31 4844 z607 z608 step607 (PivotSteps.append 13872 mask 31 4813 z608 z609 step608 (PivotSteps.append 13872 mask 31 4782 z609 z610 step609 (PivotSteps.append 13872 mask 31 4751 z610 z611 step610 (PivotSteps.append 13872 mask 32 4719 z611 z612 step611 (PivotSteps.append 13872 mask 32 4687 z612 z613 step612 (PivotSteps.append 13872 mask 32 4655 z613 z614 step613 (PivotSteps.append 13872 mask 32 4623 z614 z615 step614 (PivotSteps.append 13872 mask 33 4590 z615 z616 step615 (PivotSteps.append 13872 mask 33 4557 z616 z617 step616 (PivotSteps.append 13872 mask 33 4524 z617 z618 step617 (PivotSteps.append 13872 mask 33 4491 z618 z619 step618 (PivotSteps.append 13872 mask 33 4458 z619 z620 step619 (PivotSteps.append 13872 mask 34 4424 z620 z621 step620 (PivotSteps.append 13872 mask 34 4390 z621 z622 step621 (PivotSteps.append 13872 mask 34 4356 z622 z623 step622 (PivotSteps.append 13872 mask 35 4321 z623 z624 step623 (PivotSteps.append 13872 mask 35 4286 z624 z625 step624 (PivotSteps.append 13872 mask 35 4251 z625 z626 step625 (PivotSteps.append 13872 mask 35 4216 z626 z627 step626 (PivotSteps.append 13872 mask 36 4180 z627 z628 step627 (PivotSteps.append 13872 mask 36 4144 z628 z629 step628 (PivotSteps.append 13872 mask 36 4108 z629 z630 step629 (PivotSteps.append 13872 mask 37 4071 z630 z631 step630 (PivotSteps.append 13872 mask 37 4034 z631 z632 step631 (PivotSteps.append 13872 mask 37 3997 z632 z633 step632 (PivotSteps.append 13872 mask 38 3959 z633 z634 step633 (PivotSteps.append 13872 mask 38 3921 z634 z635 step634 (PivotSteps.append 13872 mask 38 3883 z635 z636 step635 (PivotSteps.append 13872 mask 39 3844 z636 z637 step636 (PivotSteps.append 13872 mask 39 3805 z637 z638 step637 (PivotSteps.append 13872 mask 40 3765 z638 z639 step638 (PivotSteps.append 13872 mask 40 3725 z639 z640 step639 (PivotSteps.append 13872 mask 40 3685 z640 z641 step640 (PivotSteps.append 13872 mask 41 3644 z641 z642 step641 (PivotSteps.append 13872 mask 41 3603 z642 z643 step642 (PivotSteps.append 13872 mask 42 3561 z643 z644 step643 (PivotSteps.append 13872 mask 42 3519 z644 z645 step644 (PivotSteps.append 13872 mask 43 3476 z645 z646 step645 (PivotSteps.append 13872 mask 43 3433 z646 z647 step646 (PivotSteps.append 13872 mask 44 3389 z647 z648 step647 (PivotSteps.append 13872 mask 45 3344 z648 z649 step648 (PivotSteps.append 13872 mask 45 3299 z649 z650 step649 (PivotSteps.append 13872 mask 46 3253 z650 z651 step650 (PivotSteps.append 13872 mask 46 3207 z651 z652 step651 (PivotSteps.append 13872 mask 47 3160 z652 z653 step652 (PivotSteps.append 13872 mask 48 3112 z653 z654 step653 (PivotSteps.append 13872 mask 49 3063 z654 z655 step654 (PivotSteps.append 13872 mask 49 3014 z655 z656 step655 (PivotSteps.append 13872 mask 50 2964 z656 z657 step656 (PivotSteps.append 13872 mask 51 2913 z657 z658 step657 (PivotSteps.append 13872 mask 52 2861 z658 z659 step658 (PivotSteps.append 13872 mask 53 2808 z659 z660 step659 (PivotSteps.append 13872 mask 54 2754 z660 z661 step660 (PivotSteps.append 13872 mask 55 2699 z661 z662 step661 (PivotSteps.append 13872 mask 56 2643 z662 z663 step662 (PivotSteps.append 13872 mask 57 2586 z663 z664 step663 (PivotSteps.append 13872 mask 59 2527 z664 z665 step664 (PivotSteps.append 13872 mask 60 2467 z665 z666 step665 (PivotSteps.append 13872 mask 61 2406 z666 z667 step666 (PivotSteps.append 13872 mask 63 2343 z667 z668 step667 (PivotSteps.append 13872 mask 65 2278 z668 z669 step668 (PivotSteps.append 13872 mask 66 2212 z669 z670 step669 (PivotSteps.append 13872 mask 68 2144 z670 z671 step670 (PivotSteps.append 13872 mask 71 2073 z671 z672 step671 (PivotSteps.append 13872 mask 73 2000 z672 z673 step672 (PivotSteps.append 13872 mask 76 1924 z673 z674 step673 (PivotSteps.append 13872 mask 79 1845 z674 z675 step674 (PivotSteps.append 13872 mask 82 1763 z675 z676 step675 (PivotSteps.append 13872 mask 86 1677 z676 z677 step676 (PivotSteps.append 13872 mask 90 1587 z677 z678 step677 (PivotSteps.append 13872 mask 96 1491 z678 z679 step678 (PivotSteps.append 13872 mask 102 1389 z679 z680 step679 (PivotSteps.append 13872 mask 109 1280 z680 z681 step680 (PivotSteps.append 13872 mask 119 1161 z681 z682 step681 (PivotSteps.append 13872 mask 131 1030 z682 z683 step682 (PivotSteps.append 13872 mask 148 882 z683 z684 step683 (PivotSteps.append 13872 mask 173 709 z684 z685 step684 (PivotSteps.append 13872 mask 215 494 z685 z686 step685 (PivotSteps.append 13872 mask 308 186 z686 z687 step686 (PivotSteps.append 13872 mask 185 1 z687 z688 step687 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex13872

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness13872 : BoundedSquare 12 34 :=
  LiftTwo.bounded 12 34 Ex13872.P 14228 Ex13872.ops (by decide) (by decide) Ex13872.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness13872
