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
namespace Friedland.Binary.Ex14157
def P : Array Point := #[(6918,6410906054,1550082103),(3156,7048886683,8543991448),(6210,7302413006,556803597),(7293,8514602510,493476349),(3446,1534881947,3137566956),(332,5687931894,4010443246),(2122,495423392,1322333524),(7910,6816433933,7975911387),(4189,5734943031,3129574110),(3981,817670927,1299960584),(3318,4364584543,3588701760),(7523,1164099200,1285163746),(6421,3029382665,466654281),(6799,5892953657,6703713734),(2485,732213633,2066619267),(7929,6125186585,5742717194),(3905,267114566,7721811581),(2934,3363468388,3488925036),(4780,7968549984,533970968),(7305,939625288,4793218131),(7440,7804472261,2137753492),(1790,7018863102,162454481),(4135,8317288863,5734133150),(1141,6881269849,7246084363),(2309,317814272,4963539492),(1145,4829449011,5010320632),(6192,5104657190,2424454875),(777,7860160096,7757219848),(5066,514088151,8553426299),(6549,393126322,373326186),(2053,7876301846,3469356772),(8088,498414389,5145543827),(7453,2600620613,949439990),(4363,5130729061,1652754538),(8051,4169090046,421235424),(5777,3084273276,6685007544),(6638,2058292874,1244770884),(4931,7418075218,3952025687),(7391,4557324903,7680641786),(1204,2917774005,7363319287),(2541,2337473310,933096866),(810,2665456603,359330905),(5979,3590174571,5240452196),(605,300666186,4291130326),(7364,4604083344,6808502354),(6968,1293049472,715460431),(5604,1872900586,824397567),(2705,4557142592,493974502),(3868,2006313351,7825347479),(4586,2561883247,7957967464),(825,7298537217,4413589778),(2899,1680518473,2258361299),(3557,1117263814,7526665616),(2591,8179329848,866243011),(5005,6314530307,2134974446),(5247,8170334441,1101571810),(7480,2447137264,2753062336),(1676,7291553406,8577223586),(7919,5168626707,3424949593),(4527,3295736040,2677547401),(3908,7682185907,449381103),(3627,4974468190,1968847554),(7089,695587450,5848208258),(4271,2274074476,3551880369),(2134,4798392629,4744849139),(511,3957461865,6855800631),(6595,2858755244,2095520585),(7525,56709709,2421949756),(4495,2926078219,7036717826),(7504,8160858991,6112764439),(116,8052224844,2238659990),(765,3940680287,7212617460),(5896,2787148100,3812994163),(6883,5964173021,3579999111),(3268,2824440077,4287163523),(5819,4953870115,7022549820),(6758,2967061163,3756803620),(6432,6261865626,6626314500),(5474,339619333,3999960624),(5123,3174050075,41681216),(10,2337834443,7325469306),(5013,579123109,7503474876),(4044,7568448152,5661881169),(6784,2069431580,1382227386),(7108,2620512691,2255319043),(2730,2892245837,3755876994),(1999,6830190638,6883057531),(5983,8125835645,4964575715),(2665,7961900341,5922781837),(5765,4863381653,5559329847),(7131,1332717958,7328817101),(516,3214722374,2020487408),(1566,7855077596,3435741176),(7513,346703133,6513437310),(4650,2553688458,3932103863),(1817,3000389808,284991215),(1955,687537413,560468098),(6582,5253165127,1290415601),(7927,1924726586,7554412503),(1168,7345897208,1926675489),(6580,7188809732,3701846868),(4449,3756110600,3438746028),(3670,135486809,8025986112),(748,8038839576,6273809441),(660,2437275142,5889782561),(8137,7611479682,5936643642),(2622,3045157749,6570473872),(7169,711568584,4439355553),(4162,274389612,4684292717),(8176,3012989016,7705794775),(7642,6212089143,6519753285),(4009,3800812032,6872558770),(894,8194968788,4622922849),(2470,6889030417,6126198233),(4516,4295264333,3241060793),(2385,167117968,5539065307),(5789,1399918424,8165328611),(1023,3598052344,6089579219),(4485,4509101453,4177064050),(2726,7828522464,7926327693),(6673,8479025136,4175712391),(7556,1783001627,6903858907),(4427,6651023416,5298147508),(1665,8431183014,8009155107),(7896,4202933669,4382935875),(4942,7891780766,3802141494),(4483,4855553923,3181477283),(4814,63261810,5593945987),(2357,8373242893,2449276553),(3646,1793084755,1428874699),(751,14572022,6414576702),(4885,4356348026,5420281059),(6537,3241642982,3543435376),(3154,8505085980,3317776995),(2598,7197342540,5944920756),(4716,2628786114,1647890593),(1984,818019179,4998463294),(2379,6907852046,4018046445),(1507,5147588636,1026289731),(1552,1298867024,7427934022),(6730,7252224075,1434624958),(1530,782633882,4045266936),(271,6337677256,2067298396),(5020,3963265813,605181854),(8039,2695689418,8117322761),(5380,93825719,6880394608),(2131,3925089473,4645520973),(3904,7730187602,3000878210),(566,4792236003,7775129885),(736,1101610897,1515143494),(5561,7102016130,4446063343),(6207,7805129041,2002652868),(1067,2769999092,1970884635),(7183,4789358145,435855471),(1226,663315338,3342121734),(7565,3656046887,86878932),(317,181666838,6864647330),(6902,5178595582,4864917847),(658,5410238798,1391188678),(7358,5646650333,7301786687),(5729,5870764139,2787400538),(7562,6732222895,837405313),(6795,3648307527,7659717559),(4429,7930055473,3339169530),(5600,8423302351,4771695455),(3206,6904574370,4553356078),(6864,6418767092,3009987924),(5778,7061542346,6933498175),(4298,6264915734,4011136628),(2258,1870203226,2793756760),(4275,8037647891,8458875466),(6649,765742498,7359928499),(1930,5908066479,5567937150),(6959,1249987924,3646992262),(1763,594668077,8411560611),(7333,1165540020,5959892858),(5567,5744566296,5556843846),(4832,5872085614,7498085611),(6761,402470711,8407599776),(7781,7642537468,8518629857),(3436,153182032,4817030890),(4749,1158018295,7990495374),(2255,4936704287,4277105100),(3692,2505903736,4458968088)]
def ops : ℕ := 0x3fffffff0004000fffc00400140090008007002000a00300060034016003800f004800b00400130044014fffc015005c019006c01800700250074020007801a008c01f0088024008402700a002600a402a00ac02d00b002f00c403200c002e00cc03400d403800dc03600e803b00f003e00f403900fc0400108046fffc041010c044011c0450124048012c04a013c04d0130050014404e0154052014c054015c056016405a016c058018405d018805c018005efffc0630190065019805f01a806b019c06801a406c01bc06d01b807501e407201c007101d807301e007701d007a01ec07c01f408101f807f020c080020808502180880224084021c08e022808d024008bfffc08c023c0910254092025c09402600930268096026409c027409b028009e028c09f02840a402a00a502880a602a40ab02bc0a702b00aa02b80ad02c7fff02cc0b502d80b002e00b202d00ba02ec0b702e40bc03000bf02f80c1030c0bd03080c703100c503240ce03180ca03200cc032c0d203340d003540d403440cf03580d903600d3035c0da036ffff03740df03800e103700e203780e7038c0e403a00e503980e903a80eb03b40ec03b80f003cc0ef03d80f103e00f403c80fb03d40f703e40fc03f40fe03fc100040bfff03e8101040c10404141070418108042810d042410b0430110043c1120438111044c1140454118045c119045811e046811d046c11c0490120048411f0488125048c12604ac12afffc12904a012d049c12f04c012c04c412e04d013204cc13504d813804e413a04dc13b04f013d04f814104fc140050c1460508145051c1480527fff052814d052c14c0510150053c151055014e0548156054c1590554157056015b0570162056815d058015e059416305a015f0584164059816705a417205a816b05b016d05c017405cc17105bc16e05d7fff05d817905dc17b05e817c05f8181061017805f417f0600182061418306181870628189062018b063018d064018f064418e064819306501950664196066c198fffc19c0668197067419f068019e06881a1068c1a406a81a6069c1a806941a906ac1ae06b01af06c81b006cc1b106d01b606dc1ad06d41b806e41ba06ec1bc06f41bf07081c107001befffc1c307181c4071c1c9072c1c507281c807381cd073c1cc07401d107641d207681d307581d507701d407601db075c1de07881dd077c1e0078ffff07841e407981e5079c1e907a01ec07b41eb07a81ee07bc1f307c01f807c41f207d81f907d41f707d01fa07ec1fc07f41ff080420008081fe080c2050810208081c206082c209083020a0834210083bfff0844212085c20f084c21908502160854218087821a087021d087c221086c220088822308a4226089c225089022a08a022c08b422b08b822ffffc23108c023208cc23608d423408e023a08dc23e08e423c08ec24008f424208fc24309042440918245092024a091c249093024b094024e0934252093c2530950251095c2560960259095425b097025dfffc25a09782630980261098826609a4264097c265099c26809ac26a09b026e09bc26d09c427209c027509d827309e827709d027909ec27e09fc27809f3fff0a002810a1027d0a1c2830a082850a2428a0a1828c0a3428f0a2028b0a5028e0a402920a542960a4c2970a442980a6829e0a6c2990a7029d0a7c2a00a882a10a902aa0a8c2a50aa02a70a9bfff0aa42ac0ac02ad0aac2ae0ac42b20acc2b40abc2b50ad82b80adc2ba0af42b90af02bb0af82c00b042bf0b102c30b082c60b202c90b1c2c50b3c2ca0b2ffff0b382cd0b302d10b482d00b502d70b542d30b582d80b702d90b682dd0b8c2db0b842df0b782e40b802e20b982eb0ba02e90b9c2ea0bb02e50bb42ee0bbc2f00bc82f30bc42f40bd42f60bdffff0be02f90be82ff0bec2fc0bf43000bf83010c103020c183070c0c3090c1430a0c2030b0c3430c0c383100c483110c543130c683140c5830f0c63fff0c7431c0c6431e0c843220c6c31f0c803230ca03240c9c3250ca83290c9832e0cc432c0ccc32b0cc032f0cc832d0cd03360cd43370ce03390ce833c0cec33f0cf43410cf83420d003430d1ffff0d103450d2034b0d1834a0d3434c0d2434e0d3c3500d483530d443540d543560d7435c0d783570d6c3610d6835f0d803620d943640d98369fffc3630da836f0d9c3680db436b0db836c0dc03710dc83730dd43740ddc3760de037e0de437c0dfc37d0e0037b0e043820e0c3840e143860e1c3890e2038d0e2c38a0e3038e0e4838f0e404410e4c391fffc3940e583951114443110844411184471128449112c44e11304481144450113444f11504561148453115c455116c459116045e116845f1170461118845dfffc4631198464118046511a8468119c46b11a446c11b847011b447411bc47111cc47211d847511dc47911e047a11f047b11f847d11fc4801204486120c48412084851224487122048a0e73fff122c48c124048e124448d123c49312604941264492125449a125849e125c49b127c49c128049d12844a312904a512884a6129c4a912a04acfffc4ad12a84ab12b84af12c44b012c84b312d44b412d84b712ec4b812f04ba12f44b912fc4be13004c113104c2130c4c513184c8131c4cb13244cc13344d013284ce13444cf13484d4134c4d6135c39e1367fff13604da13544dc137c4db13744e113784e013884e4138c4e6139c4e913a04e513a84eb13b44ec13bc4ee13c44f013c84f413d84f713d44fa13e3fff13cc4f913ec4fc13f84fd13fc5011408504140c5001414508141c50a141850d1424511142c50e143050f145051014545121458518145c522144c519146851b1478521147051d14985200e74523fffc51f1490527149452814ac52c14a453014cc52a14b852d14bc53214c453414e053514dc53914ec53e14e853d150053614fc53c151c541fffc54315105481514549152c542151854d1528551153054f15385501560553155455215685541558557156455b157055d158455e157c560158c5621594564159c56615ac56815a456a15bc56c15b43a0fffc56e15c057415cc57215c457715d857b15e057515e457a15f057d15f857f160458016145821620587160c584162c58a1624586163058d163bfff164058f164859316445941654596165c59b1668598168059c167c599168459d16a05a4168859e16945a3169c5a916a85ab16985b016b85ac16b45af16c45b416d45b216cc5b816d85be16f45b70e7c5bafffc5b916f05bb16fc5c017085c5170c5c117105c717205c617285cb17305c917385cd17485cf174c5d117405d617545d4175c5d817645dafffc5db17745dc17885df17785e017905e1178c5e6179c5e817945e917a85eb17b45ec17c05f217b85ef17d05f317d45f617e05f117e85f717ec5f917f05fe1800602180c5ff17f46041814608182c3a3fffc6091828601181c606183060e185860d184060f1848611185c6131850619185461a187061b186061d187c61e188062118886261890623189ffff18a462b189462a18b462818bc62c18d063318b863018e063118d863a18c863518e463b18dc63d18f063f18f8640191064119086431914647191864c192464a192064b193864d194864f19406540e9bfff194c6551944656196065a195c659197865b1984660197065d198c662197c665199066719ac66619a066919a866c19c466d19b866f19c0673fffc67519c867419d867919e067b19f067719f467e19e86831a0068119fc6851a106821a2c6871a206861a3068a1a3468e1a246901a3c6911a486941a546931a5c69a1a6469c1a786961a7469b1a603a51a83fff1a7c6a21a946a11a906a31aa06a61a9c6a91ab06aa1aac6b11ab46ae1ac06b31ac86b51ad86af1ad06b71ae06bd1ae86b91af06bf1afbfff1aec6c11b006c21b146c31b186cb1b1c6cd1b106c81b306d11b286c91b386d01b546cf1b506d21b4c6d61b646e01b5c6da1b606db1b706dd1b7c6e31b846e21b786e51b906e61ba86e71bac6e80e87fff1ba46ec1bc46ee1bb46ef1bc86f41bcc6f01bd86f51be86f81bec6f91bdc6fc1bf87011bfc6fd1c007041c087061c147031c1c7081c2470c1c2bfff1c2c70d1c3870f1c407111c587131c487141c5c7181c5471b1c6471a1c7071d1c7871f1c847201c887231c907251c9c7261ca072b1cb472c1ca87291cb87311cc07321cbc7371ccc7351cd03a71ce07361ce7fff1cec73c1ce873d1cf873f1d147401d087411d1c7431d107481d287461d347491d3074f1d5074b1d447501d387521d547571d6bfff1d6c7561d707591d747641d787601d7c7621d847631d9c7681da47661d9476a1db076d1db876b1dc47721dd07701dbc7761dd47731de07771de87791dfc77c1dec77e1df47811e0c7821e107800e88789fffc7851e187871e307881e2c78a1e447961e4078d1e387941e4c7951e4878f1e5c7981e7879c1e6c79f1e8479d1e8c7a21e907a51e807a6fffc7a71ea07ac1ea47ab1eb47ae1ea87af1ed47b11ed07b71ec87b31ed87b81ec07b91ee87bc1ef47bf1ef87c11f087c31f007c41f287c91f147c61f1c7c81f307d11f2c7cd1f407cf1f387d21f4c3a4fffc7d41f547d71f587d91f807dd1f787df1f887e11f8c7e61f907e5220c882221488822188842224887222888c223888d222c892223c890224ffff22508912254896225c898226489b227089d22788a0227c8a2228489a228c8a622908a722948a922b08ad22a08aa22ac8b022b88b122d48b222bc8b422d88b322dc8b822e48ba22f08be22f47e70ea48bb2303fff23048c222fc8c323108c5231c8cb23248c623208ca23308ce23348cf23448d223408d5234c8d723688d423588d823748db23648defffc8e023848dc237c8e223988e323948e723908e923a08ea23b08ed23ac8ef23c08f223c48f323b88f423d48f723d88f823ec8fe23e88f923f48ff23f09002404902240c904241c90524249061fa43a8fffc908243490a243090e242c90f244091324449122450915246c9162460919245c91d248491a247c91c248091e24949222498928248c9272493fff24a892c24a492e24c092b24b492f24cc93624c493524c893824d093724e493a24ec93c24f493f250094124f8942251094325189452520949251c94c252894d253894f2540952252c95125547ea0eaffff254c954255c959255895a256095e256c95d25709612580966257c964258c968259c96525ac96225b496925a897025bc96c25c497625c896e25e897525cc97425e7fff25dc97825f497b25fc98025f097e26049832614982261c9842618988262498a263898b263098f26349902644992264c99426589972654998266499b266899e267099f1f6839926749a126809a426a49a3fffc9a8269c9a526a89af26889a626c89b126b89ab26b09b026d49ad26d09b326dc9b626e89b926ec9b826f09bd27109bffffc9be27049c027249c327089c527189cb27209cc271c9ca27389d127349d2273c9d027609de274c9d427589d5275c9d9276c9dd27689dc277c9e027849e227909e327989e527ac9e727a07e80ea89ecfffc9ea27b49ee27a49ef27c09f127d89f227d09f327d49f727e49f827e89fb27f09fe28009ff27f4a012810a02280ca052818a072820a0a282ca092837fff2830a0f2838a10285ca11284ca142848a162854a1a2864a18286ca1e2880a1c2884a1d2898a1f2890a252888a27288ca2b28a0a2928a8a2c28b4a2e28bca3028c4a3228cca361fac3ac28d4a3428dca3bfffca3828e4a3d28f0a3a28fca3e2900a422904a44290ca48292ca462914a472924a4a2938a4d293ca522950a4c2940a51294ffff2958a552964a572960a5c2968a5b2978a602974a612988a63297ca652990a682998a6729bca6929a8a6b29b4a6c29c8a6e29c0a7329d0a7729d4a7129d8a7829eca7929e8a7e29f0a7f29f47ec0ed0a802a07fff2a14a832a10a822a18a882a1ca8a2a24a8b2a34a8c2a38a8f2a44a922a40a952a4ca942a58a972a60a9b2a64a9a2a70a9d2a80aa22a7bfff2a7caa52a90aa12a8caa72a98aa82aa4aaa2aacaac2abcaae2ab4ab12ad0ab02ac8ab32ad8ab52adcaba2ae4abc2ae0abd2afcabe2aecac02b0cac12b08ac52b10aca2b18ac72b2cac81fd43ad2b24accfffcacd2b3cad12b48ace2b40ad32b54ad42b58ad72b6cad82b68ad92b70add2b78ae02b7cae12b88ae32b98aeb2b9cae82b94aea2bb3fff2ba4ae42bb4aef2bc0af22bccaee2bc4af42bd8af52be0afb2bdcafc2bf8af92bf4afa2c00aff2c10b022c04b052c1cb062c0cb092c20b0a2c2cb0c2c34b0e2c44b0f2c40b142c58b122c4c7ee0ebbfff2c5cb152c60b192c6cb202c68b1f2c78b1d2c70b212c88b232c94b272c90b282c98b2c2ca8b2d2cacb342cb8b292cbcb302cc8b312cdcb38fffcb352cccb362d00b392cecb3c2cf4b3e2ce8b3f2d10b422d0cb412d14b472d24b462d20b4c2d28b4e2d3cb4d2d54b4b2d5cb502d44b522d4cb542d58b582d68b592d6cb5c2d74b5e2d7cb601fb43b72d88b61fffcb632d90b672da0b652d98b6a2da4b6b2db4b6c2dc4b702dc8b6e2dccb6f2dd4b782dd0b7a2dd8b772de4b7b2e18b7c2df4b7e2dfcb802e17fff2e20b812e10b872e30b822e0cb892e34b8b2e28b8e2e3cb902e4cb922e44b952e58b972e50b982e6cb9d2e68b9c2e80b9f2e78ba32e84ba52e88ba42e9cba62eacba92ea0bad2eb07ef0ebffff2eb8baf2ea8bb32ec8bb02ed4bb12ee0bb42edcbb62ee4bba2eecbbc2efcbbd2ef8bc02f08bc12f0cbc52f18bc42f1cbcb2f24bca2f20bccfffcbce2f3cbd12f40bcd2f54bd82f48bd42f4cbd72f58bdd2f78be02f70be32f7cbe12f98be72f88be52f90be92fa8be82facbec2fccbed2fc0bf12fc8bee2fd0bf52fe4bef2fd8bf72fe8bfd1fc03b00ef7fff2ff8bff2fe0c00300cc013008c043020c05301cc093018c0b3028c0e3034c0c303cc113040c133048c143054c16305cc1e3068c1b3087fff3080c1f3090c220e60bfb30a0c233094c293098c2730a8c2c3310cc33318cc53320cc73324cca3338ccc3334ccb333ccd03344cd2334ccd43354cd73358cd8336ccd93368cdc337cce130b47f10efffff3374ce03378ce230b8ce43394ce6339cce933a0cea33accec33b4cf033d0cee33c8cef33d4cf333c4cf733e0cf933d8cfa33eccfc33fcd0030c3fff3414cfd3404d0333f8d073408d0b3418d0a3424d0c3440d0d3420d143438d113448d0f3454d13345cd183458d1c3464d1a346cd1e3474d21348cd203488d1f3498d2434a0d29349cc2b20043c0fffcd2b34a8d2c34bcd2e34c0d2d34c8d3334d4d3134dcd3834d0d3634ecd3934f4d3e34fcd4134e8d403508d44350cd483524d3c351cd4a352cd453534d4c3538d4f3543fff3554d533548d573568d513558d583574d54356cd593578d5c357cd613580d643588d633594d6635a0d6935b4d6b35b0d6a35b8d7335bcd7c35c4d7435c0d722ff07bb0debfff35d4d7735e0d7a35e4d7b35f4d8035d8d8635f8d7f360cd813614d8a3608d89361cd8d362cd8c3610d8e3648d94364cd8f3644d963668d95365ffff3640d983664d9b3674d9c3680d9f3678da13688da5368cda83698da436b0da736a8dab36b4dae36bcdb136d4db336c8db636c0db736ecdba36e4db436f0dbd36f8db83700dbf3708c2f1ff83c1370cdc43707fff3714dc63724dc8371cdcb373cdcc3748dcd3738dd03754dd43744dda375cdd33758dd8376cddf3780dd93770ddd3778de2378cde8fffcde43794de637a8de1379cde937b4dee37bcdec37c0df237ccdf137d0df537e4df737e0dfc37e8df637ecdfd37f8dff3800e023810e053804e06380ce073820e093828e0b3838e1030d47f40ecce12383ffff3850e113834e13385ce153858e183864e1a386ce1c3874e1e387ce20388ce213890e223894e26389ce2838a8e2b38a4e3138b0e2efffce2f38c0e3238d4e3338e4e3438d8e3c38dce3a38ece3838fce3d38f8e403904e433910e473914e423918e483928e4b3924e4c393ce513940e523950e4d394ce563980e553960e5a395cc311ffc3be3967fff396ce5f3978e5c3984e5d398ce62399ce663990e6939a8e6539a0e6d39ace7039b0e6e39d0e7139c8e7539d8e7a39dce7939e0e7339ece7d39f0e83fffce803a04e7e39fce863a10e883a28e853a24e8b3a08e8d3a1ce8e3a30e933a48e913a3ce953a50e963a64e9a3a5ce9b3a60e9c3a78e9d3a7cea13a80ea23a90ea73a8ceaa30c88000f08ea53a9bfff3aacea83aa4eb23abceac3ad0eb73ab4eb33ab8eba3ad4eb63ac0eb83aecebc3af4ebe3afcec13ae4ec03b0cec23b10ec53b24ecafffcec73b20ec63b2ced33b30ecd3b38ecf3b40ed13b50ed73b60ed53b70ed63b78edd3b7ceda3b64ee03b6cee13b88ee43b8cee53b9cee63ba0ee93bb4eea3baceec3bc0eee3bc8ef13bbcc4320103c3fffcef63bdcefb3bd4ef43be8efc3bf8ef83bfcf003be4f033c20f013bf4f023c10f053c30f063c24f0d3c1cf0a3c2cf0f3c40f123c44f0e3c54f133c5bfff3c5cf193c68f183c6cf1c3c74f1f3c78f243c88f213c80f253c98f273ca0f2c3c8cf2b3ca4f2f3ca8f303cb8f2d3cc4f343cccf363cc8f373ce0f393cecf3c3cf4f3a3cf8f3f30d88030f10f423d00f41fffcf453d0cf443d18f493d1cf4b3d20f4a3d34f4e3d30f513d3cf503d50f523d54f573d60f5a3d64f5c3d74f5b3d78f603d7cf61fffcf663d88f633d90f653dacf673da8f683da4f6d3db0f6e3dc0f6f3dc8f713dd0f753dccf763de4f783df0f7b3de8f7d3dfcf7e3e00f813e08f833e18f843e14f873e28f893e20f8b3e40c391fe03c73e4ffff3e38f8c3e34f8f3e48f913e50f9c3e54f963e5cf993e88f9d3e68f9e3e84fa03e7cf9b3e90fa33ea0fa63e9cfa53ea8fab3ea4fac3eb7fff3eb8fb03ec8faf3ed0fb33ec4fb83ed4fb63edcfbd3eecfc03ef0fba3ef8fbf3f04fc23f0cfc43f18fc53f1cfc93f20fcb3f48fcc3f34fca3f3cfd13f38fd33f54fd43f58fdc3f40fdb31008060f17fff3f5cfe03f60fdd3f7cfe43f78fe13f88fe53f8cfe63fa0fea3f9cfec3fa4feb3fc8fef3fb4fee3fc0ff13fd0ff33fd8ff53fdcff83fe4ffa3ff0ffd3ffbfff4000fff400500340090044015008401d0064031009402900d403900b404100f4045012404d0144055016405d018407501f406501e408502040890234091026409d02540a8c3f20143c840ad02cfffd02840b902940b502f40c103140c903440d503340d903840dd03940e903b410503c411d03f441510844111074419109442910c443910ffffd10b444110d4445112444d11544511174465118445911b447111e446911d447d12144811224491123449d125449912844a912c44a512d44b912f44ad13044cd13144dd13544d103e31088020f2ffff44c913644e913b44e113944f113d4501141450914444f913f450d1464515147452514c452114a452d14e4535150453d15345491514555154fffd15a4575156455d15945791584571163459915b457d1604591167458516545a116245ad17045a516d45b116e45a916f45cd17145d117545c917745e517645e117a45ed17c460d17e410cc4520283c93107fff460117f460517d460918946151864611187462918d462d1884649190463d18e46311914655194464d1984669196465d199467119b467bfff4674c44467d1a346811a146891a446951a646a51a746a11ab46a91ae46b51ac46c11af46c51b246cd1b546dd1b446e11bb46d91ba46e51bc46f51bf46f91c147011c2470d1c6471104031188070f191c5fffd1c747211ca47391c947351cb47311cf47511d147411d2474d1d547591d847691d9476d1dc47751de475d1e047851e2477d1e347911e747a3fff47a51e647951ea47b51eb47b11f147bd1f347b91f447c11f247d51fb47d91fc47dd1f847e51fa47fd1fd48011fe480d20148092044815208481d209481920a483520b48312134110c49202c3cafffd20e484120f484521248552164851218485d21b487121d486521f4879220488522248692244899227488d22548a122948ad22a48b122e48b7fff48bd23148c123248cd23548d123a48d923848dd23948f123b48f523e490523f4901242491d24349112464915249492124c492924b493924d493d250494925349552544961256494504231288090f3bfff497125749752591d4d25a496d25e497d262498126349852654991268499926949a926c499d26e49b526b49c126f49c527649cd27549d1272202127749e527849e927b49f527e49f3fff49fd2814a012834a092844a152864a212874a2528a4a3128b4a3928d4a452904a3d2934a552944a492964a5d29c4a6129d4a692994a7929b3f64b991d603174a7d2a0fffd2a34a952a14a912a74aa52a24aa12a64ab52af4aad2ac4aa92b14ac92b44ac12b54ad92ae4acd2b74ae12bb4ae52bf4af12ba4b052bd4b03fff4b092c34b152be4b112c84b252c74b312c64b292cb4b392cd4b452cf4b492d44b412d34b5d2da4b592d54b712de4b652d84b6d2dd4b7d2e04b852e54b912e24ba12e74b8d045313080e0f352edfffd2e64ba52ea4bb92ec4bad2ef4bc12f34bc52f24bd92f44bd52fa4be12f74bed2f94bf92fc4bfd2fd4c053004c093044c0d3084c2d305fffd3074c253064c3130e4c2930f4c353114c593174c513154c493104c613134c6931c4c6d3194c753214c7931f4c8d3224c813244c953294c9d32c4c993284ca932b4cbd32e4cb53304118c4720343ccfffd3324cc53334cd53384cdd3344ce933c4cd933b4cfd3404cf933d4d093414ce53434d113454d193474d213494d3134a4d3934f4d2d34d4d4d3504d453554d493564d5d358fffd3544d753594d6d35a4d7135f4d793604d893634d853644d953684da93664d9d3694dbd36c4dad36e4db53704dd13764ddd3724dc53784de93794dcd01a2f6c79a0d65049fffcc484dd537b4dfd3824df137e4e0d3814df53804e113864e2d3874e253884e2938d4e1538e4e313914e3d3904e493954e4d3944e59397fffd04c4e60c504e6539c4e7539b4e6939e4e7d3a14e813a24e913a64e8d3a54e9d3a84ead3b14ea53aa4eb53ac4ec13ae4ed13af4ec93b54ecd3b74eed3b64ee13b94ef53ba4ef13be4120c4b203c3d04f0bfff4efd3c04f0504d4f0d3c74f113c84f2d3c54f193c94f293cd4f393d14f313cf4f493d34f413d44f553d74f613db4f713d64f7d3d94f77fff4f6904f4f793e04f853e24f913e74f993e34f953ea4fb53e94fa13eb4fb13ee4fc53f04fcd3ef4fd93f24fe13f44fe93f54fed3f94fdd3fc4ff93fd4ffd40250014035005405501104b31348110f47fff5019407502140a502d409503140e50354105055411503d412506141350514195071416506d41a5075417508941f508142150794235095424509bfff50a142e50ad42750a542c50bd42d50c542a50c143350c943450d543650dd43950e143a50f143d50ed43f510143e51054425115443511944451314475125448512944b51354504128c4e20303cffffd44e513d04e5145459514945351514575155456516145a517d45b517945d518146151894635195464519946751a146951b546c51a946e51affff51c105051bd47751c547351c947451d547a51e147c51d947b51e547d51fd481520147e5209484520d48752154895229486522148c523d48d522d490524549452394955249493525905331488100f4bfff525d49852694a0526549d528549c52954a2528d4a652914a8529d4aa52b54a952ad4ac52b94af52c554752d1545552554c551954a5535548fffd54b5539559554554f55415555549556555155755695585579553557d55b558155c557556355955645589561559d56655a156a55ad56955b156d55c956f55b957055cd57155d14b74144c4f204c3d3fffd57755d557655e157c55e557a560157b55f558255f9581560d57f561558456195875621589562d58c563d59056395935629591563559256555945663fff565d599565959b566959c567d59d56815a356795a256955a156915a756a15a656b95a956b55aa56bd5ab56c15ac56c55b256cd5b856d15b656d55ba56ed5b756e55bd52c905431508120f515bcfffd5bf57095be570d5c057155c157195c4571d5cd572d5c857255cc57295d1573d5ce57495d057515d657555d3575d5da576d5d957615dcfffd5e357755e057855de57915e557895df579d5e657a15e957a95eb57b95f057b55f157bd5ec57d15f257d55f657e55f857e95f757ed5fc57f55fe580160158095ff57cd60358114c24148c5520583d5fffd05558296095819607581560b583160e583d60858496105835611584d6155851616585d618586d61a5871619587561e588161f5885626588ffff41596225891625589d62958ad62d58a162a58bd62c58c163158b963458cd63858e963258d563b58f963658dd63958f563c590563f5901642590d644591d6455921646592564c5311060314c8140f5d058fffd64a592d64e5935650594564f5949654594d6575955658595965b5971659596965e597d65d59856605995662598d66459a16695999667fffd06559ad66a59b166f59b566e59c567359c167259d567959d967759d167a59e167d59ed67c59f967f5a096835a056845a156865a016875a256885a3968a5a2d6905a3568f5a494c14184c5720543dffffd68c5a456945a4d6965a556995a5d69a5a6d6985a7169f5a796a15a756a35a896a95a816a45a9d6a65a956a85aad6aa5abd6ad5ab16b65ab96b1fffd6b05acd6b45ac96b55add6b85ae56bb5af96bd5afd6c45af16ba5b016c15b0d6c55b096c65b296c95b2d6c75b316d05b216ce5b3d6d15b516d25b4d6d75b356d95b556d65321062315881f0f7bfff53150665b616da5b6d6dc5b756de5b816e15b7d6e35b896e85b956e45b9d6ec5bb56e95bad6ee5b996ea5bbd6f15bc96f35bd56f45bdd6f0530d064fffd6f85be56f65bf56fa5bed6fc5bf96ff5c017015c097055c1d7035c2d7045c197095c2170d5c3970a5c417115c317135c497195c3d7145c557185c5d7165c6d71c5c694c7417cc6520603e3fffd7205c757235c7d71e5c857245c897295c9d7285c957265ca97315cb172b5cb972d5ccd72f5cc17325cdd7385cd17355ce573f5ced73c5ce97365cf973d5d01741fffd7435d117485d097455d1974a5d1d7495d2d74d5d317575d397525d3d7505d457545d557535d617595d5975a5d6d75c5d7975d5d7d7625d817635d85764527905730707db0e69765fffd0695d9d76a5db17665da17695db976d5dad7725dbd7755dc17735dd17765dc57785de57775df17855de977d5df977f5ded7835e01781fffd0635e117825e1d78a5e317885e1978e5e3d7915e257905e2d7935e357975e497945e557965e657a15e6179c5e8179a5e7979b5e7579f5e917a55e8d7a25e997a75ea57aa5ead4c6419cc5120843e0fffd7ac53297a85eb57b05eb97af5ec97b15ed17b35ed57b85ef57b65edd7ba5f057bb5ee57bc5efd7be5f0d7c05f117c25f157c65f1d7cb5f23fff5f257cf532d7ce5f297cc5f357d05f497d15f517d35f597d55f617db5f5d7da5f717dd5f657e05f857e25f7d7de5fa17e45f997e55f8d7e75fa97eb5fb57ee5fa57ef5fc97f5532506b31648200f87fff5fb17f45fdd7f05fc57f65fcd7f85fe97f95ff97fb60057fd60157fc5ffd8026019800600d804601d808602580c602d80f603980d604180afffd81260558116061814604d81a60598176071819607981d6091825606d81f6099823609d820608582860a582260a982b60b582e60b182f60c983060c583660d183360e183a60dd4cc41a8c6120883e2fffd83960f583560ed83c60f983f6105840610984361118496115846611d84c612184a612d84e614184f614584d614d852615185561598576185859fffd85a616d858618985d617985f6171864618d8666181867619586a61a586861b186b61bd86d61d587061c586e61c987661cd87461e187761e987961ed87c61f587e620187f533506831808240f97fff62098816215886620d88462298876221889622d88e623188d624189362498916251898623d89762558a06259899626989b627d8a262918a9fffd8a1628d8a5629d8a662a98ab62a18ac62bd8ad62c58ae62c18b262cd8b462d98b562e18ba62dd8b962f18bd62ed8c163018c263158c363198c4631d8ca63218ce63258cb634d4d241b0c6220943e4fffd8cc63358d063498d463458cf63558d6635d8d863658de63698db63898e1639d8e4638d8e563a58e663a18ea63ad8ee63bd8ec63b58f363c18f1fffd90463f18f86619988640d987662998b662598c663598e664198f6645993665999266519956665998666d99c665d99e666999d668199f66859a366919a666899a9669d906534508031988260f9bfff52e19aa66a19ac66ad9ad66c59b066bd9ae66c99b366d19b566d99b766e19b966e99bb66f19bf67019c166f99bd67119c2670d9c767219ca534d9c567259cefffd9cb67419cd67319d4673d9d767459d2674d9d567599d867659da67819db67719dd67859de677d9e367899e467959e667ad9e867a59ea67d19ec67bd9f063d14b041b8c331fc83b1fffd9f167b59ee67d99f367dd9f867d59fb67c99fc67e99fd67e59fe6801a01680d9ff6809a096829a046815a0b6819a0c6835a076839a116849a0f6855a13fffda166841a14685da196871a1a6861a1b6875a1f6879a206889a21688da246895a2868a9a2d689da2e68b1a2b68c1a2f6899a3268cda3168d9a3468e1a3b68e5902533908131608170f5bfff68e9a356421a3c68dda4068f5a3e6905a3f6919a44690da426921a45691da49692da4e6931a4f6935a506949a566945a546969a55694da5b6417fff695da586971a5d697da5e6965a656981a616989a636999a6469a1a6769a5a6d69b1a6e69a9a6f69c1a7169cda7469d5a7669eda7769e9a7269e5a7d69e1a7c69fda7e64314d04208c6720a03e7fffda826a01a856a05a836a25a846a39a886a2da8a6a35a8f6a1da936a19a916a55a906a5da926a61a946a75a966a65a9c6a7da9b6a79aa06a6bfff6a85aa56a89aa46a8daa66a9daa86aa9aab6aa5aac6ab9ab06abdab16ac9ab46ad5ab36ad9ab86addabb6ae5ac06af9aba6afdabd6b11ac16af1ac26b0dac56b1dac66b21909533d088318c8230fa3fff6b25acc6b2daca6b41acf6b45acd6b4dad26b51ad76b65ad56b59ade6b61adb6b69ae36b71adf6b75ae06b89ae16b9dae66b95ae96b91ae86baffff6bb1aed6bb9aea6bc5af06bd1af26bcdaf66bd5af76bf1af96be1afe6be9b006c09afd6bedb076c05b046bfdb036c19b056c21b096c31b0e6c29b0d6c2db0f6c49b1464294d441b4c6420a43eafffd4d56c59b116c55b186c4db1f6c5db1c6c6db196c75b1e6c69b216c81b236c95b246ca1b276c89b2b6ca5b2c6c99b2a6cb9b2f6cb5b356cdbfff5359b306cc9b386cd1b336cddb396cedb3d6ce9b3e6cfdb416cf1b426d0db476d11b406d19b456d21b496d29b4b6d35b4c6d3db516d39b536d51b506d55b586d59b576d6990d535d08331a882a0fa7fff6d65b5b6d75b5f6d79b5c6d89b606d85b636d9db646db9b666d95b696da1b6a6db1b6b6db5b706dc5b726dbdb766dd1b7b6dddb756de1b7c6df5b7a6df9b796dfffff6e01b816e0db826e15b866e21b846e41b876e25b8e6e29b8b6e55b8c6e35b8f6e4db966e45b996e49b976e6db9c6e61b9f6e79ba06e75ba26e8db9a637149b4164c181f603976e93fff6e95ba76e85ba66ea1ba96ea9bad6eb1bb26ebdbb06eadbae6ed1bb76ed9bb16ee9bb86ecdbb96eedbbd6ef1bbf6f05bc36ef9bc06f09bc4fffdbc56f25bc66f21bc76f2dbca6f35bcc6f45bd26f41bd96f4dbcf6f51bd76f55be06f61bda6f75bce6f6dbe46f7dbdc6f89be16f79be56f8dbe66f9dbe86fa9be96fad90e538908431a082b0fadbedfffc8276fb190b6fb9bef6fc1bf16fcdbf66fd5bf26fd1bf96ff1bf86fe9bfb6ff9c006ff5bff7011c017009c037019c05701dc087025c0afffc82c702dc0e63d5c0c7045c0d703dc107049c137051c177065c157059c1c7081c1a706dc1e7075c1f7089c217091c2770a9c237095c287099c3570a5c2b70b9c2c70b5c34643d4d84214c6c20c03ef6445c2ffffdc3a70c9c3170d9c3070e1c3370ddc3c70f5c3b70f9c447101c4970fdc427105c437115c46711dc4a7131c487135c4b713dc4e7143fff6451c527151c557159c51716dc577165c537161c607171c617179c5d718dc627195c647199c5f71a5c6771adc6871a9c6c71b5c7171bdc6e71d1c7671c9c7071cdc7771e1915536508731b482d0fb3fff42194da71d54e371e5c7a71f5c7c71fdc867201c8171f9c84720dc827215c877221c8c7225c8b7229c8d7241c8f7245c947249c937259c8e42294e6fffd4e47265c9a7255c97726dc9d727dc9e7281ca27261ca4728dca5729dca97285caa7299ca872b1cab72bdcad72b9cb072c5cb472c9cb372d5cb772d9cbb72e1cbf64414e5422cc6920bc3ee72e5cbcfffdcc0641dcba72f9cc1730dcc27331cc47315cca731dcc87319ccb7335cce733dcc97345cd47349cd0735dcd6734dcd57361cd9737ffff7385ce073898f27391ce37395ce87399ceb739dce973a9cee73b1ced73bdcf073d5cf173c9dc8771ddca73cddcd7725dcb7739dcf7731dd17749dd47741dd5774ddd773d191953a108c31b88310fc1cf97761dd6fffddda776dddc7765ddf7779de07789de1778dddd7791de577a1de77799dea77a5deb77bdded77c1df277b9dec77c5df377d5df773d9df477dbfff77e5df877f9dfc77e9dfd77eddff7801e017809e047819e03781de087815e0a7825e0b7839e0d7831e12784de0f7845e147855e107859e177869e1b7875cf864494dd4224c5b20683d97881e187871e1efffde217865e1f7891e257889e2378b9e2778ade287899e2c78c5e2978a9e2d78c1e3578d1e3278bde3378dde3978e9e3878d9e3bfffde3e78f1e4078f5e447909e3f7919e477905e437915e487929e49792de4e7935e4c7941e4f794de527951e567945e557961e597971e577969e5b7979e5f7985e5d740591353a508d31c48350fd1e60fffde62798de667991e68799de6c79a5e6579a9e6e79b5e6b79bde7079c9e7179cde7479d5e7779e1e7b79d9e7979e9e7c79f5e7e7a01e827a07fff7a0de7f7a19e857a11e887a35e897a1de8a7a45e8b7a31e907a39e927a4de8f7a61e967a51e957a69e997a5de9b7a71ea17a75e9f7a79ea47a89ea07a95ea77a8dd0264594ea41c4c6b20b83edfffd07663d98f97aadd047415eaa7aa1d037a99ea97ab1eaf7ab9eb07ab5eb27ac5eb97acdeb57ad1eb67addebd7aedeb87ae9ebc7afdec07af90a1741d91873dffff7421ec16271ec37b09ec47b15ec67b21ec97b1deca7b31ed17b2ded07b3ded87b39ecd7b49ed47b4ded57b59ed77b6ded97b75eda7b71ee17b7dee074198f752cd07230d07f30ec9ee2fffdee57b91ede7b9dee67ba1ee37ba9eec7badee97bb5eee7bc1eef7bc9ef37bc5ef47bf1ef57bd9ef77be9ef97bf5ef87bf9efb7c05efffffdf037c01f027c15f067c1df047c21f0a7c25f0d7c2df0c7c39f0f7c51f127c45f107c4df177c55f187c65f167c71f1b7c79f1f7c69f227c81f217c8df247c99f1d7c9dd0c645d4ed428cc6f20dc3f67c95d0afffdf287ca5f2a7cadf2e7cb5f2c7cbdf307cc5f327ccdf347cddf367ce5f387ce9f357cf9f3f7cedf3c7d05f3d7d01f447d09f437d15f4bfffdf467d1dd0b7d25f487d35f4e7d31f4f7d29f507d61f517d4df577d51f5b7d49f557d65f5c7d59f607d69f5d7d79f627d7df637d95f647d99f617d9df687da5f6a742592553b909431cc8320fc7fff539dd0d7db1f6f7db9f6b7dd9f6d7dc5f707dc9f737dd5f777dd1f787de5f7b7de9f7c7df9f807dfdf877df5f817e09f837e21f847e19f857e294ecfffdd0f7e25f8b7e31f8d7e39f917e55f987e3df927e41f937e59f947e69f997e5df9b7e71f9f7e79fa07e89fa37e85fa77e91f9d7e99fa97e95faa7ea1fac7eadd0e646d4eb4294c7020d03f3fffd4f27eb98be7eb5fb17ec1fb27ebdfb57ecdfb67ed1fbb7eddfba7ee1fb97ef1fc37efdfbd7f01fbe7f11fc57f1dfc67f21fc97f29fc27f33fff53c1fcb7f05fce7f3d8bf7f35fd17f4dfd27f41fd47f55fdc7f59fd77f65fd87f69fdb7f7dfdd7f9dfde7f81fe27f85fe57f99fe37fa5fec7fa9feb7f91fe87fb5ff0744191a53bd0a931c88330fcbfff7fb9ff173f5ff57fbdff27fcdff67fd1ff97ffdffa7fe1ff77ff5ffb7ff20008005ffe80120068016002801e003802a008802600e803200bfffe00d8049d12803e011804e01080560168052019805e018806a01c807601b807e01e80820238086024808a02680aa025809e02880a602c80b602b80ba03280c603080d1cfa64714f34288c7421003fffffdd1580be03331d603580de03880e603c80da03a80fa03b80fe03d81060478102042810e044811604d8132048811a049812a04b814204f8147fff31d9d11814a053813a055815205681720578166058816a05d818605b817e05e81820628196064819a06a818e06d819e06c81a606f81ae07181ba07081a207281d2073745991e53c50a732088411003fff81d607681de07981ea07881f207b81f6080820607e81fe083820a085821a0848222089823a087822a08b823208d824608f8252090824e092fffe096826e09a825e095827a099827209882820a782760a1829209f828a0a382a60a682a20a582aa0ab82be0ad82b20b082ba0b282c60b682d20b382d60b982de0b882e9d1364a54f442a8c84210c40282effff82f20bd648e0c082fe0be83060c283160c6831e0c483220c9830e0ca832e0cf83660ce83320d083360d1834a0d4835a0d5835e0d38361924fffe0da836e0dd83720df83860e0838a0e3837a0e483960e6839e0ee83a20e983aa0eb83b60f183b20f483be0f383ca0f583c20f683de0f883e60fb84060fa83f60fc745192853d508e320c8421005d23fffe10583fa100840a10383fe104841a107842610a842210b843a10c843610f845a1108446112844e115845211c845e1198486118846e1228477fff8469d22847a1258492120849a123849e12b84a212a84be12984b212d84ba13284c613084d613384da13c84d213884e613784ee13a84f613e8502145850a14384fdd2664a94f641c0c8121144044291d28fffe1478526144851a14a8532148852e150853a14f855e14d8546153854a155855a15b8572154856616485961678576163856216685a50a685a3fff749216b85b216d882220985ba20c882a20b883620e88462128842214884e218883e215885a21a886e217886621d887221f887a220888e22588b622188ae16a749d92653dd0a831dc8360fd7fff85c1d2a888a15a88a6184889a22a889222e88b223088be23288e623388c623588d223788da23888ea23b88f223d88fa23f89022448906245fffe24b85d1d25890a1618506246891e24a894624c8936243894a24e893e2548942255894e256895e258896625a896e25d897225f898e25e89822668986265898a2648619d2964b550442b8c872118405fffe188536dd2c899e26b89b226d89ba26f89a227089ce27489c627289da27889d627989de27a89fa27c89ee27f89f62818a022828a0e2848a154f8861628cfffdd2b8a1a2878a222898a3a28f8a362938a422928a522958a462968a6e2978a6629a8a762988a722a38a7a29f8a822a78a922a28aaa2a68a862a58aa218974b5921538108f317881d0f73fff417505b3d4d05a41bd07341d107741e9092424109342590954245099425d09a42ad09842b109c42bd0ad42c10b142c90b342d10b642d50c242dffff42e109f41d505c40f501c3fecfda3ee4f983ddcf563cd4f143bcced23ac4e9039bce4e38b4e0c37acdca36a4d88359cd463494d04338e2a98ab62b08aba2b18631d2e64c1506430cc86211c4068ada2af74be2b48aca2b38ad7fff8ade2b88aea2b98af62bb8afe2bc8afa2c08b0a2c18b122c38b222c68b262c78b162ca8b2e2d08b3a2cf8b45d30fffe2d28b522d78b4e2d58b5a2de8b622da8b6e2d98b722e18b7e2e08b762e28b9a2e38b962e78ba62ea8ba22ec8b922f38bbe2eb8bc22f18bd22f28bd62f68bde18774c992e54150b93214844100e2f8fffe30185be2f98bea3008bf22ff8bfa2fd8c0e3058bee3028c263078c1a30a8c2e3048c223118c3230d8c4a3158c523108c4e31c8c5e3168c6631e8636318fffe31a8c6e31d8c7e3208c8a3248c963218c8e3278ca232a8c9a32c8ca63318cba32b8cd232d8cca33a8cda3338cd63378ce633b8ce23408cf233d85c5d3363ed4b641e4c381fdc3b6fffe33e862a18b649e1908d0a3448cfe3438d163468d2a3418d223498d3634b8d1e34e8d3e3528d323578d523588d4e3568d5635b8d6635a8d7bfff64b218e8d7e173863e3608d7635c8d863638d963648d9e3688d8a3698d9a36a8dbe36b8dba36c8dce36d8dc23748dd63768dde37a8de637b8df23818df63828dfa191751192b540d0c532208491022194fffe3858dfe378864a3838e123808e1a3878e2638a8e2238d8e2e38e8e3238f8e463958e523988e6a3968e423978e6639e8e6e39c8e7e3a0864ffff8e861968e763a28e8e3a68e963a78ea23ac8eaa3af8e923ab8ea63b08ec63ad8eba3b58eda3b28ede3b88ee63ba8eee3bc8ef63be8efe3c08f0a3c38f1e3c48655d4564c55084318c8a2128409fffe3c18f159328f1a3ca8f223cc8f2e3cd8f263cf8f4a3ce8f423d18f5a3d38f5e3d88f6a3d98f6e3de8f763e28f823dc8f7e3e38f863e48f97fff64ce3e68fa63f08fb23e88faa3eb8f9e3ee8fb63f78fbe3f18fee3f28fce3f48fe23fa8ffa3f9900e3fc8ffe40290023fd900640690164049022407902a40990361a6750d945541d0ca3224848101e15ffffe40e64d240f904e40c904640b9042414904a415906241a9076419907241b907a41f90824259092421908e42290a2427909a42a90a642c651bfff90c243390ae1a590b642f90ba43290c643990ea43490d643690ee43d90fa44090fe443911a441910a43c911e4449126445912244a914a44b913a44c913644f86a1d46651150a4310c9221444107523fff9146450914e4549156457915a45a917a45c916e464917645f918246591ae4629186467918e46691a246a91a646c91b646f91ba47191c3fff91de473751e47491d647291da47891ee47d91fa47c920a47f9202481920e48492164869226487922248d923248a9246490922e492923e493925648e925249692621a7752994a54250c9322c84b1029d4bfffe497927a499927649c928649f92824a4929a4a3928a4a792964ac92a24a992c24ab92b64aa92ba4af92c64b392e64b492ea4b292da4b592dffff753a4b892f64be93024c193124bf930a4c793164c3931a4ca933e4c893264cb93324cd933a4d0934a4d693464d393524d5935e4de936a4d8937e4e2936e4e086a5d49652150b431cc8d213040bfffe1ab938e4e193924e593b24ea939a4eb939e4f293a64e893b64ee93be4f093c64f393da4f593d24fb93e24f993de4fc94024ff940a4fa9406504fffe503941e172941a505942650a944250e943650b992e64a992664d9942657993e64c9946653993a652995a6549956659996265a997265d996e65e998a65f943e1ad753194954310cb323884d1031d00fffdcfe745dcfc73edd1b7469d187465d31753dd4d7545d507551d347549d55754dd56755dd6475a1d6575b5d6675b1d69759dd6b75c1d6afffdd6e75bdd5974d5d1c73fdcdb72f5c9c71edc5a70e5c186fddbd66ed5b946dcdb526cc5b106bbdace6ab5a8c69ada4a68a5a08679d9c666966649982661998e50886c9d71651d50e4398ca52190423fffd94b6539d589431d7375d2511944a513999e66a99b266b99ba66f99c266d99ce67199ca67499da67599e267b99f267799e667a99fa6819a03fff75d992f7576515747a514627a684946667d93666829a166889a0e68c99fe68f9a3668e9a4268b9a4a6919a4e6979a526959a726999a6a69d9a5a6989a6e6a1946e1aa761594c54510e332888611083fff64e9d5c945e197948a69e9a826a59a7e6a69a8a6a3945a6ae9ab26b49a926a99abe6ad9ada6b09ace6b59aca6b79ae26bc9ae66b19aea6bd86b3fff64d5d5a946a52094726bb9afe6be9b0a6c19b026c39b126c69b3a6ca9b1e6c59b366d29b566cf9b426d19b4e6d49b5a6da9b5e6d89b666db9b726dd9b7a52386bdd86654150d4320c8f213840d9463fff2f65cdc9499cda737652194966e09b866e39b7e6e59b8a6e49b9a6e79bae6e89bba6f09bca6f49bbe6f19bda6f39bd66f89be66f79bf1d887624c7894a25247482527fffe6fa94aa6fd9bee7009c067079bfe6fe9c167069c0a7089c327039c1270f9c267149c427139c467129c5a7159c5e7199c6271c94b211f737989d517101b2f687990d6271b94affff6535d87857a71a9c7652f9c7a71f9c8e7219c8a7249c827259c9a7279ca27299cb672a9cc27319cca7349cce7369cd67399cde73894a7fff64da53174da1789cf273b9cf673f9cea7429d0273e9d067439d1a7449d1e7459d2274a9d2674b9d3a7519d4a7549d4e7569d567599d627579d6a75c9d7a53086c1d8a653d50f4334c90213c40efffe1b194ba52d94d253594ca53394da53794e653b950653894f253a951253d950a546950e5459522549952a547952e54c953654e954254f95461b8fffe552954e5569556554956254094764fe93764bc926e47a9166438905e3f68f563b48e4e3728d463308c3e2ee8b362ac8a2e26a89262289d6e7609d76761956a1ae762d95354490cc3230853104bfff76315249566762955e76395727679d7e7689d9a7649d967699db276a9dae7729dce7749dd67769dde7799de277a9df277e9dfe76f9e02a8afffdd8e956e55e52ee5639df677b9e067829e0e7869e1278c9e167879e367889e2678a9e4278b9e6a7959e527939e5a797aa2e7989e6679b9e7679c9e827a29e7a56286cdd8d65455164344c96215441486d7fff86d256595aa5619e927a19ea67a59e7e7a89e9a7ad9e8e7ac9eaa7a79eae7b19ed27ae9ee27b69ed67b79eee7b99ef67ba9efe7c09f061b9fffe567866e5649ef25689f127be9f1e7c59f0a7c69f0e7c99f227ca9f2e7cc9f367ce9f3e7d59f5e7d89f667d69f6a7d29f767dc9f6e7e19f827de9f7e7e295a61c6763d952545d0cf3250854104ffff959a19986627e39fa27e49f967e69fa67e79fb27ea9fae7ed9fce7ef9fc27f69fee7ee9fde7fa9fe67fea0067fda012803aa32a8faaaeaad86da7fc86ebfff9ffe56d9fe2800a00a805a01a807a02e80ca02a808a02680da03a80fa046810a052817a06281aa06ea8daab2a8eaabaaafaa4281da066aeea08256b8669d5e64754dc426cc5a20643d895b281cfffe56e95ca81f95ce81ea086824a08a826a08e825a09e828a0b282da0aa829a0ae832a0c282fa0ba831a0d6839a0ee838a0ea83ca0f7fff95be55f95c683e95d683fa10a843a102841a122845a136844a11a84aa11e84ba14284ca12684ea13e851a15a853a166852a16a85ba17285ea176860aac685f95c21b7765195754610d032548571058c98a1861caa18ffffa189d90a192866a19e868a1aa865a1a6871a1ae870a1b286ea1b6873a1ca877a1f286fa1ea874a1f687ba1fe87ea202882fffe88375ca19ea204c19a212889a216886a232887a22288ea24688fa22a88ba242893a25688da25289ca27689ea2868a3a26e8a0a27e8a2a2928a6a2a2acea2a657c872dd926599525434cca3218842175d7fff86f257695d28a7a2968b6a2aa8aba2b28ada2ba8b0a2ce8afa2ca8b1a2d28bca2f68c0a2e68b5a2fa8bfaa468c2aa4ea94aa4aa95aa5a1c7fffdd7895e2579a3068c4a30ea97aa668c5aa62a9aaa6ea9caa76a9faa82aa1aa8aa9eaa8eaa4aa9eab0aaceab2aad2abaaadeab5aaeeaccaaf2ab6ab3e8c695ea1d0764595854410ce325c85610550d5fffd4fa9612577a31e8caa3228c9a3368cbaae28cea33eab9aaf6abeaafead0ab0aac4ab02ac1ab0eac8ab16acdab56ad1ab4aad3ab66ad7fffd0d753e68d195f68d0a332583a35a8d3a352ad4a36aad6a386ad8ab6aadbab76adeab86adcab7eae9ab82ae2ab92ae3abbeae5ab9aaf5abb6af0abc6af8a37a5868721da8659d5264390ca4218c422fffe8dda38aaf2a37dd37abd2af3abdeaf6abeaafdabe6afcabfab00abeeaffac0eb02ac12b06ac16b01ac2ab07ac3ab0fac42b12ac56b11ac53fffa382b13a395d38ac5ab17ac62b19a38eb1cac6ab1bac76b1fac82b1eac86b22ac92b27ac8eb26ac96b28acc2b2facaeb2cac2eaeaab26aa8acc6b32acce8e4961e1e8765995554a10e732988651092588fffd9596376589747e58a96168e7a34a8e6acde8e8acdab34ace2b39aceab3facf2b35aceeb3dacfab40ad06b47ad0eb42ad12b46ad16b496597fff75e658f94f98df962e8e9a3aa58ca3b6b4ca3bab4dad22b50ad46b54ad4eb52ad66b5aad5ab55ad5eb5bad62b5fad76b5ead8ab61ad82b65bb32b5ca3ae58d8725d9365695114360c9b2168419a3c68effffe593ad8eb64ad9ab6aad9eb68adbab77ada6b6dadcab74adceb75ade2b71addab7aadeeb80ade6b7cadf6b7eadfeb82bd46b85bb2ffffa3b2594ae0eb84a3dab86ae06b8bae1eb88ae26b8eae2ab8fae4ab93ae56b94ae5eb98ae66b96ae6ab9cae6eb9dae7aba0bb46eedbbb2eceae8ef10ae7e8f496421e77699968549d0e532a4868109dda98737fffa3c2592a3fa8f5a3deba1ae8aba7ae9aba8aeaeba4ae96ba9aec2bafaeb2baaaecebb4aedaed3aed6eeeaee2ef2cc3eecdbc3af0dfffe1cc965690074e6901a3fe902aee6bbaaedebbdaeeebbcaefabc1af0ebbfaf02bc5af1abc4af26bc2af1ebcbbcbebcabcc6f2ebc4eeefbb52bc8bbd6bcca3ca5a487a9da765b152b43accaa21a4428a41258e9717fff873abcda416906a40e908af56bd0af52bd7af62bd6af7ebd1af72bdaaf66bdbaf76f0fbc56be0bcc2be1af7af34bcdafb3bd4bfff874a5a5969a907a42a90fa432be2af9e90baf92be3afa2be5afa6be6afaebeaafb6beeafb2bf1afd6bf6afdef55bd42f56bcd6f14bbceed2afcafb5afe290e969e1eb76ad96a54a50e8329c8661097fff85d65ab96a6910a446bf9afeabfbaff6909affabfcb00abffb032c01b016c00b012c03b01ac0ebc5aef4bd3ef37b02ac07bd62f71bdc2f5796a25c6fffe90d85de913a452c0db026c08b02ec12b05ac0fb04ec17b062c19b06ac21b07ec1bb076c1cb07afb2bddaf73bd6ef3abc66ef8bb5ec20bdcac23a4565c986f9d7a64e14fb42e8c7920e03f7a45ffff64de9189732c24a44a922a47ec22b09ac29b096c27b0aec2ab0a2c2db0b2c37bddec2eb0bef79bde2f7cbe46c33b0c2f94be4af99be625cf657bfffa482921a472c3aa48ec3bb0d2925b0e6c38b0f2c3db0fac3fb10ec40b106c44b10ac46be5ec45be4efa4be0ef62bd06f20bbfeedecd3af9db122924972a1c075ed93953f50bc31ec83a0fe7fff64ee898971d52ca45a926a49e892a4a68f3a4aa928a4ae92da4b292ea4be936a4c2934a4ce931a4ca937a4e6940a50a943a506944a51a945fffd51d64f294996b2948a52e952a51e94aa4f2919a3ea8d9a2e2897a1da855a0d28139fca7d19ec278f9dba74d9cb270b9baa6c99aa2687999b30cbed2c47a5365cb87a5dac65a552a43a4ca8219c426fffe5cd87665d1a54694ca53ac4ab12ec4db126c50b132fb8b13ec4eb152c51b16ac55bee6fbab162f9abeeefbebfeac59bf17330bfd6ffbcd461ecfffe57b972294fa542954b17ac5db17ec5bb182c5cb186c62b192c63b19ec65b19af11b1a2ff6bfd2ef0bedaf95bdd2f53bccb30eccbaecfb1ab016b1f6955974a1cf765d95654550d4324c8521047fffa5621bda54dd7ca59ac69b1aec6cb1c6c70b1b6c6ebf9ac6fb1dac7bb1e6c7ab1cafdfbb5ac7cbf72fdbbf6afd9b202fd7bf5afd5bf52fd3a58e961fffe19da589d1db1fec7eb206c83b20ac85b212c75b232c88b226c86b22f015b21ec8dc05eff7b22afbdbe72f7bbd6af39bc62ef7bb62c8fbf7acbda5925e68715d84650d5024304c8020fc3fea5965cea5a2967fffec90b23a969a5aec92b246c9ab24effdb27ac9fb276c9bb272ef9bfe3018b28301cc0fb03dc0f2ca1c0eb039c0e3037c0dbfff975296fa5aa970a5baca4b28aca8b28e96cb296ca7b29aca9b2aecaeb2aacc0c1e2cb1b58301abfe6fd8bedef96bdd6f54bccef12bbc6ed0cc3703bb2ee972979e1ed76a996b54b50ea32ac86a10a696da5d2caffffecb4b2facacb2b6cb0b306cb3b2f2cbfbffecc2b376cdcbff3019b313021c083041c10b07fc077079c1eb07ccdbf32dce470dbb30e983fffecc5b31e982b31acc8b326ccbb342cceb336cdfbbdaed5bd66efbbce307bbc5f03fc07affebf76fbcbe6ef7acd3f350cd5332fcc4b396c1faccaa61a5ea86edd7764f94fe42f4c7c20ec3fa97b697164fffffa612973a61ecb2b37ace1b382ce5a616ce2b392ce7b38ece9b3f6cfeb402ce6b3ff315b406edfcccef3dbc6b372ccdb371ce4996da623fff965e957b346c97a62698ab34ad02a46ed22b3aacebb40eceeb3a2d1eb47ed04bc72d3fb41af21bb6aefdcdc3394cdcf352ccc7310cdd701bb42298b97a21c275f594053fd0be31f483c0feffff74f54ba966a17695fa5aaa35e8d5a63a976b332ccfb34ecd4b356d05b366cecb482d21b48eedccde2cd8bdf7390bdff357ced33b3d0533b1fffe1d39609d5f52d65ebb42698ca63e5ada642d07a64ed0bb432d0fb492d25b44ed40b49af1ebb76f40ce66f82bbfb3b2ce4f376cd57334cc4f436c202d27a69e5e987bddad65bd52e43b0cac21ac42a96bffffa3ee97596ba8f8a5ee978a652991a5de98da6569a4a68e9a5a64a9a6a6aa9a8a6a69aba6b29ada6be9b4a6ba9b0a6c69b2a6d69c4a6ce591974e9b6a71ffffa7169b7a65e97aa566938a4768fca36e8baa266878a15e836a0567f49f4e7b29e467709d3e72e9c366ec9b2e6aa9a26668cee30deb4aa9c696c217974fd8fe52f507c30ec7fa0ee7fff97becefb42ad41b4a6d63b512d12c01ed42c103049c15ed43c16705ac00305bc17705ec183058ceeb05fcf673b7c1733d6cf573d4cf4f3d2b4affff97b2d2cb4ced61b4c2d45b5aed2db51aed9bc6eefabd76f3cc1f6f7ebf87081c00b044c08f3b5cf62fc0be7f3b6ce57374cd4f332cc473d7c18ad48a7225f08745d99656d51a4370c9f217841d658a93ea4f695dfffe93aa56a97ca5fa97fa4d6996a72e9b8a6ee9c9a6ea9bda7329cda73a9caa7429cfa79e9d3a7a69d1a79a9d4a7aa9e8a79596efffea07a7b29f2a7569b9a66297da55a93ba46a8f9a3628b7a25a875a152833a04a7f19f427af9e3a76d9d3272b9c2a6e99b226a79a1a665d057061b58aa0698221d5766d95c54650da3264858105e1db9659d98fffed28b596d6497d2a27b52ed67b5a2f42c07ef1fbcfed66bd7b082bcef063c1970c4c2130c2c3070c0c20f0bec2f70bcc2ef0ba9663fffa825d5b85ea5b1b436d2eb5aacf1b4c6edbbc76efcb5bef5cc376f3ebe0308ec1b704cc0af00abfa6fc8be9ef86bd96f44bc8ef02bb87417c2fed47a8a66098751d9a657d51b4364c9c216c41afffe1ddb2e2c96875e9ebb3dacf3b2decf4b3cad54b3c2d52b4d6cedb53ed49b536d4cb5b2d4ab5b6d69b5bad72b5c2d86b606d83b616da2b61e1eefffed828672a33b636dc3b71ada3b612d71b53ad2fb43acf5b35ecb6b256c74b14ec32b046bf0af3ebaeae36b6cad2eb2aac26ae8ab1eaa6d0df0e2b89ea2b983a1d67655954544d0d23244850103ffff76ba5b397da1e097ba95ca57a95fa56ecf9b442d11b3e2d16b456f22b45ef5fbd82fc2be06f61cff2fbfce5f3f9cfe33f7cfdb3f5cfd33f3fffe1da96c9d6297ca9edb62299aa7be51fa82ed89b69ae6cb546dc4b71f086c2670cdc38f11dc3173dbd05b0fccf733bbce6b379cd63337cc5b3fdc57ee26a82a5f587cddaf65c553043bccae21b442c87c7fffa8a2a2c97c6a2ac30eda4c1ab0c6c5830dfc3730e0bd93161c39f164c58b165c5a3169d07b419c59f435d06b438d0e743cd16343ad15bfffa9225f8a83e17db7169d2bd8ef9ec006fe0c08b043c193085c31f0e5c4830ffc59b13ec58f09cd0f741ccfef3dacee7398cddf356ccd7314d167180b7a2a2d981e1f076c997254c50f032bc86e10b69999667fff9741d808706d34b452d50b556d73b5de99cb722dccbe8edc9b73afa0be96fa1be8b43ed07745bcfeb43bd06f418d16b45cd26749896ea1dcfffe60a74f2d32b54ea49a832d74b62eda8c27ade4b72edd0b797122c22f183c407141d17743fd07f3fecf773bcce6f37acd67338cc5f49ac616de6a8ba5f386fdd7e64f54fc42ecc7a20e43f8fffee05b7a7028b7aae06c3fae09c3430fdc3870e6c403104bb83103c417106c40b107c423440d15f49bd17b4e1d2774dfd37b4ddd3734dbd36add4fffee68b63ae28b7bafc4bf8f025c11b004c3a316ac277088c323121c50b067c68749cc613460d107420cfff3decef739ccdef35acce7318d39310cb81ea32982e1e4767d96454790d63284860107e1d89766610a67ffffa66e99da6829a1b4ded36b4eed3ab46ed38bf1af00bc06f84c00f462d187481d20347fd1fb47dd1f347bd1eb479d1e3477975ffffa6f2a0d85ee9dbb79e55da8be9f1b62ada5be9adcdb8a6e08bf06f85d39f005d27ef43d18f442d087400cf7f3bece7737ccd6f33acc67483c3a6e0ba92a60d877dd9c657551c436cc9a216441897ee5faffff09aa8c2a34c26f09fc2870a2c2bf0a0c28f0acc29b0a4c2a70a5c29f4a3d2934c4d28b49ed2834c0d2ff4bed2f74bcd2ef4bad2e7fff984a57fa7669f3c01afe5c123027c1a70abc3af16bc333143c43b124c61f4e3c22b4a1d22345fd11b425d0133e3cf0b3a1ce0335fccfb31dd30b1a5b8aaa4c97de1f476d197354c90ed32c086f10ba5b4a93d0ddfffe5b976769d7b572a4bb562d57bf1ed56b566d5bd306fe4bf8afe7d2974c5d20b4c3d31b4e2d383501d4034ffd3fb4fdd3f34fb43c7fff75fe5d596729f6b7caa0eb69ea37b632d19c502decc32ae0ac47f182d3974c7d29b484d193443d08b401cf833bfce7b37dcd7333bcc6b502c5b6e2ba93a60c878dd9e6585520437cc9e217441cfffe5b596da9eea7ded8fa7d2d91a7d6d90b64b009b657008b64f4cac11f045d2174e8d40f527d49b505d493523d48b521d48351fd47b51dd4725db984e9bea823fffa75adeba8dada9b832d94b72b145b9ab1a3c5c7127d4134ead3274a8d21f466d117424d00f3e2cf073a0cdff35eccf731cd49718ab8b29f096f217c74e98fa52e507830dc7f60ed6611fffddb39856dcfb746dd2b74e979b75b0f1c0ab029c3bb0edbf0f10fc09310ac42718cc44b1a8c39316cc7ab186c7a31e7c79b1e5c6071e3fffea50b5765d674ee5b7b7b6daab8bae0dc68b189c5c313fc47b10dc3b30cbc2ab089c1a304ac09b00cbfaefcabea6f88bd9ef46bc96f04bb8f508c792e6da60261487c9db165c152f43b8cad21b042ba7ee5b8a7625bdfffe17eb65ad97b66ad98b666fe8c0b704bb67b467d42f087d2a74ebd39b506d427507d4a750cd4a3563d58b561d58355fd57a5fc8786a4d985bfffb5d6dabb756a11b7bee69b83b146c4971a6c7af52ad42b4e9d3234a7d21b465d113423d00b3e1cf0339fcdfb35dccf331bd593188b8b69f996fe17f74f98fd52f107b30e87f90ee3fffa7e312ec48e5c0a7eb12bc49b128c4a7133c4ab12dc4c312fd53b54dd4af54bd52b549d523547d51b545d513543d50b541d50353fd4fb53d983ea52c19aa10ffff1a7c2a308cc32710bc3ab18bc5bb144d59b1e9d4b350dd3b34cbd2ab489d1a3447d09b405cf933c3ce8b381cd8333fcc7b54cc4b2e2fa7f25bb8609d4164014bf41f8c3d1ff03bbfffe9c2a7069c0a6fe9dea7729daa7f6a12a77e9fea7fea31a8d6a38a8f2a17a946a3aa9d6a3da952a53a9c6a70a9bea6ea9b6a6ca9aea6aa9a7fffa95aa39a852a01a7769c3a67a981a58293fa47a8fda3728bba26a879a162837a05a7f59f527b39e4a7719d4272f9c3a6ed9b326ab9a2a669d5971a4b9aea7298621f676d597454cd0f232c487010bea13fffea1576825dab75edf3b762df1b7c2df5c2370aec2b7567d5af56ed5a758dd633568d62b589d623587d61b585d613583d60b581d60357ffffdda2a8ee61aa862d76b6b2dd9b7d2e71c5bee0fc51f1aad5ab54fd4b750fd3bb4cdd2b348bd1ab449d0a3407cf9b3c5ce93383cd8b341cc8358bc7b2e30a9ce5fd87d5db065d553443cccb221c4430fffd0e0b3ead1ab4f2a57b5e6d9bb6badadb6e2dafb6c2d9db6cee33b7dadb1b7dee6eb9d2e73b9cae92ba46e6fba3ee8eba36e8cba2ee8aba27fff438ae70a956e31b842df9b76adb2b682d7ab57ad3db472cfbb36acb9b262c77b15ac35b052bf3af4abb1ae42b6fad3ab2dac32aebab2aaa9d63f1a9ba52a7a97fa1f876dd97654d50f432cc87210c7fffa782180966ed9fb6d2dbab6df04eb6db148c1b306bc547150c53f14ec53714cc52f14ac5271abc72f1cac7271c8c71f1c6c7171c4c70f1c2b6e6a58b9de19ffffe59db7eee93c7bae11c6b318ec5cf152c4c7110c3bf0cec2c308fc1bb04dc0b300bbfaafc9bea2f87bd9af45bc92f03bb8b590c732e32a80a5c4860dd4264054c041fcc3e1ff43bcfffed7fb5fad7db5f2a1ab6d6dbbb5e2dbcb7e2dc1b772e18b85ee16b856e14b84ee12b94ee52b946e50b93ee4eb936e4cb92ee4ab926e48b91ffffba56e75a866e34b866dfeb76edc2b686d80b57ed3eb476cfcb36ecbab266c78b15ec36b056bf4af4ebb2ae46b70ad3eb2eac36aecab2eaaad5b31edb956a76986e1f976e197754d90f532d087310cbfff768f18dc5d6a16c73f1cdc6431d0c73b1d1c75352ec74f572d5bf5d1d7435cfd73b5cdd6475cbd72b5c9d7235c7d71b5c5d7135c3d70b5c1fffdda5c33ea1dc3c31adc447153c5cb0b1c4cb18fc75f58ed5c3551d4c3510d3bf4ced2b748cd1af44ad0a7408cf9f3c6ce97384cd8f342cc875ccc7bee76a9d261787dddb665e153743d8cb521d0433b776dfcb7f6dbfb6fbfffb802e03b876e1ab7eae1bb872e01b9e2e35b9e6e90ba5eeb7badaeb5bad2eb3bacaeb1bac2eafbabaeadbab2eabbaabfffba66e7bb95ee36b87edffb77adbdb672d7bb56ad39b462cf7b35acb5b252c73b14ac31b042befaf3abadae32b6bad2ab29ac22ae7ab1aaa5d5b71d6bae6a78987a1fb76e997954e10f732d887510d2619a68bfff76e65e0b702a00b782ddfc242de3d5cf5d2c3cb593d75b634d8cf632d8c7630d8bf62ed8b762cd8af62ad8a7628d89f626d897624fffea5c76065d896fae38b9f2a3eba5ae54c6bb5d3c7c3595d5d3552d4c7511d3c34cfd2bb48dd1b344bd0ab409cfa33c7ce9b385cd93343cc8b636c756ebba9e662287f1dbb65e953943e0cb721d8435fffea059776e378682de1a872e1eb8e70f3d4cb5d7d85f176d857614d84f612d847610d83f60ed83760cd82f60ad827608d81f606d817604d80e1faa966601fffea77b8eae7dba6b635bae3191d7531b2d64b571d54352fd43b4edd3334abd22b469d123427d01b3e5cf133a3ce0b361cd0331fd85b1f4b962a1b977e1a3758d92253850a0317c81e0f771d2a96b1f5c763fffc7cb1f1c5d31f6c7df5b6d6d75b4d6cf5b2d6c75b0d6bf5aed6b75acd6af5aad6a75a8d69f5a6d6975a4d68f5a2d6875a0fffea5bc347113c553177c64b1d9d8df619c4d35d9c6c7594d5db553d4d3513d3cb4d1d2c348fd1bb44dd0b340bcfab3c9cea3387cd9b345cc935b8c7ceebaa9fa61c87f5dbc65ed53a43e4cb821dc436ba63fffa97ea5dba7ae9bba72e9dc34b155c65b195c653193c65f1b3c8531b0c6bf211c84320fc83b20dc83320bc82b209c823207c81b205c812ebffffee7aa87aa04b892e56b78b1f8c7771b4c66f17ac567138c45f0f6c3570b4c24f072c147030c03efeebf36facbe2ef6abd26f28bc1eee6d8e7213ba7ea5e98761de769196354850e1328085f107bfffa78e160a7869e2c6d6e20b88f135c7eb1b7c8671f9c7fb216c857256c957212c94f252c947250c93f24ec93724cc92f24ac927248c91f246a9f6a61a9021a4b8effffb96b217c7f71dcc6db19ac5e7158c4df116c3d70d4c2cf092c1c7050c0bf00ebfb6fccbeaef8abda6f48bc9ef06bb97638c95ee25a79259f8589d21638149f4178c1d1f7039bfffd522a982ea0a98ae3cb886e3dd7eb198d7e35f7d7575f5d7d35f3d7cb5f1d7c35efd7bb5edd7b35ebd7ab5e9d7a35e7d79b5e5d7935e3d78bfff548ea44a99ee40b966e7ebaa363ad863258d7635b7d65b575d553533d44b4f1d3434afd23b46dd13342bd02b3e9cf233a7ce1b365cd13323d7db218baf2a7b977220076fd97e54f50fc32ec87a10e6e5db99bfff977ae5cc86f1bbb80b06fc8f323bc8eb239c8e3237c8db235c8d3233c8cb231c8c322fc8bb22dc8b322bc8ab229c8a3227c89b225bafaea6b9fffff9707254b90721fc7ff1dec6f319cc5ef15ac4e7118c3df0d6c2d7094c1cf052c0c7010bfbefcebeb6f8cbdaef4abca6f08bb9f5f9c8fee5ea8865e28685d60647d4de4274c5c206c3daffff156967aa1fa88ae04b90ae3ed65f63bd86b67bd9eb679d9e3677d9db675d9d3673d9cb671d9c366fd9bb66dd9b366bd9ab669d9a3667d99bfffa9a2a419796e80b96eea1c96b63dd86f5fbd76b5b9d663577d55b535d4534f3d34b4b1d24346fd13b42dd0333ebcf2b3a9ce23367cd1b325d9f31bdbb02a80968e1fe76f597c54ed0fa32e487810dee88c452a4297e7fffb97ee61d873555d9f763cd9fb6bcdaef6badae76b8dadf6b6dad76b4dacf6b2dac76b0dabf6aedab76acdaaf6aadaa76a897fffffa9f2e62ba0aebdd9ff220d8fb61dd7f35dbd6eb599d5e3557d4db515d3d34d3d2cb491d1c344fd0bb40dcfb33cbceab389cda3347cc9b6bdc966ea3a98e61f8789da1658151f4378c9d217041ba8831fbfffee229802e63d97f65ed97765cd96f65ad967658d95f656d957654d94f652d947650d93f64ed93764cd92f64ad927648d91f646d916620ba8bfffa9ff6bebb0f680c97363fd87b5fdd7735bbd66b579d563537d45b4f5d3534b3d24b471d14342fd03b3edcf333abce2b369cd23327d98321aba06a3f980a1c3760994154010bf31f883d0ff21e6fffe5a1a993262c987260ba931b9c6e32e0c96f2decb772dccb6f2dacb672d8cb5f2d6cb572d4cb4f2d2cb472d0cb3f2cecb372cccb2f2cafffe1e59682a23b90f25dc90b21ec8031dfc6fb19dc5f315bc4eb119c3e30d7c2db095c1d3053c0cb011bfc2fcfbebaf8dbdb2f4bbcaaf09bba36bfcb7eec1aa0660387fddbe65f553c43eccba21e4438a89aa25ffff221c9032a3ca8ae60c87329fca7b29dca7329bca6b299ca63297ca5b295ca53293ca4b291ca4328fca3b28dca3328bca2b289ca22a82cb8ea45fffee3fc97f23ec8771fcc76f1bac667178c55f136c4570f4c34f0b2c247070c13f02ec036fecbf2efaabe26f68bd1ef26bc16ee4db072a1b996a2497861a27585920537d09e317481c0f6f2e1ffff2a4cb9f2e4da076a1da8369fda7b69dda7369bda6b699da63697da5b695da53693da4b691da4368fda3b68dda3368bda2b689da23687ffff23dc76b2a0db0325eda17664d90f622d8075e0d6ff59ed5f755cd4ef51ad3e74d8d2df496d1d7454d0cf412cfc73d0cebf38ecdb734cccaf6a2cb8aec2aa125808809dc1660153f43f8cbd21f043bffff6a6ba0ee64a90f6e4db8f6e2db876e0db7f6dedb776dcdb6f6dadb676d8db5f6d6db576d4db4f6d2db476d0db3f6cedb376ccdb2f6cadb27fffbaa6a47b99f6c2da9f686d997644d88f602d7875c0d67f57ed57753cd46f4fad3674b8d25f476d157434d04f3f2cf473b0ce3f36ecd3732cdba72a5bb12a839886201770197f54f90fd32f087b10eae46b917fffc98f283ca0b281ca0327fc9fb27dc9f327bc9eb279c9e3277c9db275c9d3273c9cb271c9c326fc9bb26dc9b326bc9ab269c9a3267bb172e6ba1b2a6ffff264c90f222c8071e0c6ff19ec5f715cc4ef11ac3e70d8c2df096c1d7054c0cf012bfc6fd0bebef8ebdb6f4cbcaef0abba76c3ca16e44a80e5c28605d4063fd4be41f4c3c1fec3ba989ffff978e624988e625990a641990263f98fa63d98f263b98ea63998e263798da63598d263398ca63198c262f98ba62d98b262b98aa62998a3fff989a60497925c3968a581958253f947a4fd93724bb926a4799162437905a3f58f523b38e4a3718d4232f8c3a2ed8b322ab8a2a2698922227dba32e5bb26a88990e2067715984550d102330488010fe606ffff2c7cb1b241cb132c3cb0b2c1cb032bfcafb2bdcaf32bbcaeb2b9cae32b7cadb2b5cad32b3cacb2b1cac32afcabb2adcab32abcaab2a9991f2e9ffff2a7ca1b265c913223c80b1e1c70319fc5fb15dc4f311bc3eb0d9c2e3097c1db055c0d3013bfcafd1bec2f8fbdbaf4dbcb2f0bbbab6c7cb22e87a91a6058711d8365095014300c7f20f83fddc2b709ba9ee85ffff705dc13703dc0b701dc036ffdbfb6fddbf36fbdbeb6f9dbe36f7dbdb6f5dbd36f3dbcb6f1dbc36efdbbb6eddbb36ebdbabfffba96e84db976c4da8f682d987640d87f5fed7775bcd66f57ad567538d45f4f6d3574b4d24f472d147430d03f3eecf373acce2f36acd27328dc1b2c5bb1aa859912203770998155010ff32f887d10f36c8dcaaa66ffff727dc9b725dc93723dc8b721dc8371fdc7b71ddc7371bdc6b719dc63717dc5b715dc53713dc4b711dc4370fdc3b70ddc3370bfffea65dc1f6e6db176a4da0f662d907620d7ff5ded6f759cd5ef55ad4e7518d3df4d6d2d7494d1cf452d0c7410cfbf3ceceb738ccdaf34acca7728ca12ec7aa1a6458811dc366095414400cbf21f843dffff30acba3308cc1f306cc17304cc0f302cc07300cbff2fecbf72fccbef2facbe72f8cbdf2f6cbd72f4cbcf2f2cbc72f0cbbf2eecbb72eccbaffffcbab2c9caa3287c99b245c893203c78b1c1c68317fc57b13dc4730fbc36b0b9c263077c15b035c052ff3bf4afb1be42f6fbd3af2dbc32eebdcaf30bbb2aa899922207771998555111033308881110374cdd2ffffdd27748dd1f746dd17744dd0f742dd07740dcff73edcf773cdcef73adce7738dcdf736dcd7734dccf732dcc7730dcbf72edcb772cffff729dc236e7db1b6a5da13663d90b621d8035dfd6fb59dd5f355bd4eb519d3e34d7d2db495d1d3453d0cb411cfc33cfcebb38dcdb334bccab74acc26ec8aa1e6468815dc4660d5424404cc021fc43e
open Friedland.Binary.PivotSteps
def mask := geometric 14157 14536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n113 := eval% (catRows 14157 (row 13 33 33 P) 113 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n113eq : catRows 14157 (row 13 33 33 P) 113 0 = block0n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block113n114 := eval% (catRows 14157 (row 13 33 33 P) 114 113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block113n114eq : catRows 14157 (row 13 33 33 P) 114 113 = block113n114 := by decide +kernel
def block0n227 := block0n113 + (block113n114 <<< 1599741)
theorem block0n227eq : catRows 14157 (row 13 33 33 P) 227 0 = block0n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 0 block0n113 block113n114 block0n113eq block113n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block227n113 := eval% (catRows 14157 (row 13 33 33 P) 113 227)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block227n113eq : catRows 14157 (row 13 33 33 P) 113 227 = block227n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block340n114 := eval% (catRows 14157 (row 13 33 33 P) 114 340)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block340n114eq : catRows 14157 (row 13 33 33 P) 114 340 = block340n114 := by decide +kernel
def block227n227 := block227n113 + (block340n114 <<< 1599741)
theorem block227n227eq : catRows 14157 (row 13 33 33 P) 227 227 = block227n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 227 block227n113 block340n114 block227n113eq block340n114eq
def block0n454 := block0n227 + (block227n227 <<< 3213639)
theorem block0n454eq : catRows 14157 (row 13 33 33 P) 454 0 = block0n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 0 block0n227 block227n227 block0n227eq block227n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block454n113 := eval% (catRows 14157 (row 13 33 33 P) 113 454)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block454n113eq : catRows 14157 (row 13 33 33 P) 113 454 = block454n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block567n114 := eval% (catRows 14157 (row 13 33 33 P) 114 567)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block567n114eq : catRows 14157 (row 13 33 33 P) 114 567 = block567n114 := by decide +kernel
def block454n227 := block454n113 + (block567n114 <<< 1599741)
theorem block454n227eq : catRows 14157 (row 13 33 33 P) 227 454 = block454n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 454 block454n113 block567n114 block454n113eq block567n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block681n113 := eval% (catRows 14157 (row 13 33 33 P) 113 681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block681n113eq : catRows 14157 (row 13 33 33 P) 113 681 = block681n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block794n114 := eval% (catRows 14157 (row 13 33 33 P) 114 794)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block794n114eq : catRows 14157 (row 13 33 33 P) 114 794 = block794n114 := by decide +kernel
def block681n227 := block681n113 + (block794n114 <<< 1599741)
theorem block681n227eq : catRows 14157 (row 13 33 33 P) 227 681 = block681n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 681 block681n113 block794n114 block681n113eq block794n114eq
def block454n454 := block454n227 + (block681n227 <<< 3213639)
theorem block454n454eq : catRows 14157 (row 13 33 33 P) 454 454 = block454n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 454 block454n227 block681n227 block454n227eq block681n227eq
def block0n908 := block0n454 + (block454n454 <<< 6427278)
theorem block0n908eq : catRows 14157 (row 13 33 33 P) 908 0 = block0n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 0 block0n454 block454n454 block0n454eq block454n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block908n113 := eval% (catRows 14157 (row 13 33 33 P) 113 908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block908n113eq : catRows 14157 (row 13 33 33 P) 113 908 = block908n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1021n114 := eval% (catRows 14157 (row 13 33 33 P) 114 1021)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1021n114eq : catRows 14157 (row 13 33 33 P) 114 1021 = block1021n114 := by decide +kernel
def block908n227 := block908n113 + (block1021n114 <<< 1599741)
theorem block908n227eq : catRows 14157 (row 13 33 33 P) 227 908 = block908n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 908 block908n113 block1021n114 block908n113eq block1021n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1135n113 := eval% (catRows 14157 (row 13 33 33 P) 113 1135)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1135n113eq : catRows 14157 (row 13 33 33 P) 113 1135 = block1135n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1248n114 := eval% (catRows 14157 (row 13 33 33 P) 114 1248)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1248n114eq : catRows 14157 (row 13 33 33 P) 114 1248 = block1248n114 := by decide +kernel
def block1135n227 := block1135n113 + (block1248n114 <<< 1599741)
theorem block1135n227eq : catRows 14157 (row 13 33 33 P) 227 1135 = block1135n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 1135 block1135n113 block1248n114 block1135n113eq block1248n114eq
def block908n454 := block908n227 + (block1135n227 <<< 3213639)
theorem block908n454eq : catRows 14157 (row 13 33 33 P) 454 908 = block908n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 908 block908n227 block1135n227 block908n227eq block1135n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1362n113 := eval% (catRows 14157 (row 13 33 33 P) 113 1362)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1362n113eq : catRows 14157 (row 13 33 33 P) 113 1362 = block1362n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1475n114 := eval% (catRows 14157 (row 13 33 33 P) 114 1475)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1475n114eq : catRows 14157 (row 13 33 33 P) 114 1475 = block1475n114 := by decide +kernel
def block1362n227 := block1362n113 + (block1475n114 <<< 1599741)
theorem block1362n227eq : catRows 14157 (row 13 33 33 P) 227 1362 = block1362n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 1362 block1362n113 block1475n114 block1362n113eq block1475n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1589n114 := eval% (catRows 14157 (row 13 33 33 P) 114 1589)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1589n114eq : catRows 14157 (row 13 33 33 P) 114 1589 = block1589n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1703n114 := eval% (catRows 14157 (row 13 33 33 P) 114 1703)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1703n114eq : catRows 14157 (row 13 33 33 P) 114 1703 = block1703n114 := by decide +kernel
def block1589n228 := block1589n114 + (block1703n114 <<< 1613898)
theorem block1589n228eq : catRows 14157 (row 13 33 33 P) 228 1589 = block1589n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 1589 block1589n114 block1703n114 block1589n114eq block1703n114eq
def block1362n455 := block1362n227 + (block1589n228 <<< 3213639)
theorem block1362n455eq : catRows 14157 (row 13 33 33 P) 455 1362 = block1362n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 1362 block1362n227 block1589n228 block1362n227eq block1589n228eq
def block908n909 := block908n454 + (block1362n455 <<< 6427278)
theorem block908n909eq : catRows 14157 (row 13 33 33 P) 909 908 = block908n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 908 block908n454 block1362n455 block908n454eq block1362n455eq
def block0n1817 := block0n908 + (block908n909 <<< 12854556)
theorem block0n1817eq : catRows 14157 (row 13 33 33 P) 1817 0 = block0n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 0 block0n908 block908n909 block0n908eq block908n909eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1817n113 := eval% (catRows 14157 (row 13 33 33 P) 113 1817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1817n113eq : catRows 14157 (row 13 33 33 P) 113 1817 = block1817n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1930n114 := eval% (catRows 14157 (row 13 33 33 P) 114 1930)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1930n114eq : catRows 14157 (row 13 33 33 P) 114 1930 = block1930n114 := by decide +kernel
def block1817n227 := block1817n113 + (block1930n114 <<< 1599741)
theorem block1817n227eq : catRows 14157 (row 13 33 33 P) 227 1817 = block1817n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 1817 block1817n113 block1930n114 block1817n113eq block1930n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2044n113 := eval% (catRows 14157 (row 13 33 33 P) 113 2044)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2044n113eq : catRows 14157 (row 13 33 33 P) 113 2044 = block2044n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2157n114 := eval% (catRows 14157 (row 13 33 33 P) 114 2157)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2157n114eq : catRows 14157 (row 13 33 33 P) 114 2157 = block2157n114 := by decide +kernel
def block2044n227 := block2044n113 + (block2157n114 <<< 1599741)
theorem block2044n227eq : catRows 14157 (row 13 33 33 P) 227 2044 = block2044n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 2044 block2044n113 block2157n114 block2044n113eq block2157n114eq
def block1817n454 := block1817n227 + (block2044n227 <<< 3213639)
theorem block1817n454eq : catRows 14157 (row 13 33 33 P) 454 1817 = block1817n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 1817 block1817n227 block2044n227 block1817n227eq block2044n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2271n113 := eval% (catRows 14157 (row 13 33 33 P) 113 2271)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2271n113eq : catRows 14157 (row 13 33 33 P) 113 2271 = block2271n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2384n114 := eval% (catRows 14157 (row 13 33 33 P) 114 2384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2384n114eq : catRows 14157 (row 13 33 33 P) 114 2384 = block2384n114 := by decide +kernel
def block2271n227 := block2271n113 + (block2384n114 <<< 1599741)
theorem block2271n227eq : catRows 14157 (row 13 33 33 P) 227 2271 = block2271n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 2271 block2271n113 block2384n114 block2271n113eq block2384n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2498n113 := eval% (catRows 14157 (row 13 33 33 P) 113 2498)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2498n113eq : catRows 14157 (row 13 33 33 P) 113 2498 = block2498n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2611n114 := eval% (catRows 14157 (row 13 33 33 P) 114 2611)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2611n114eq : catRows 14157 (row 13 33 33 P) 114 2611 = block2611n114 := by decide +kernel
def block2498n227 := block2498n113 + (block2611n114 <<< 1599741)
theorem block2498n227eq : catRows 14157 (row 13 33 33 P) 227 2498 = block2498n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 2498 block2498n113 block2611n114 block2498n113eq block2611n114eq
def block2271n454 := block2271n227 + (block2498n227 <<< 3213639)
theorem block2271n454eq : catRows 14157 (row 13 33 33 P) 454 2271 = block2271n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 2271 block2271n227 block2498n227 block2271n227eq block2498n227eq
def block1817n908 := block1817n454 + (block2271n454 <<< 6427278)
theorem block1817n908eq : catRows 14157 (row 13 33 33 P) 908 1817 = block1817n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 1817 block1817n454 block2271n454 block1817n454eq block2271n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2725n113 := eval% (catRows 14157 (row 13 33 33 P) 113 2725)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2725n113eq : catRows 14157 (row 13 33 33 P) 113 2725 = block2725n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2838n114 := eval% (catRows 14157 (row 13 33 33 P) 114 2838)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2838n114eq : catRows 14157 (row 13 33 33 P) 114 2838 = block2838n114 := by decide +kernel
def block2725n227 := block2725n113 + (block2838n114 <<< 1599741)
theorem block2725n227eq : catRows 14157 (row 13 33 33 P) 227 2725 = block2725n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 2725 block2725n113 block2838n114 block2725n113eq block2838n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2952n113 := eval% (catRows 14157 (row 13 33 33 P) 113 2952)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2952n113eq : catRows 14157 (row 13 33 33 P) 113 2952 = block2952n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3065n114 := eval% (catRows 14157 (row 13 33 33 P) 114 3065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3065n114eq : catRows 14157 (row 13 33 33 P) 114 3065 = block3065n114 := by decide +kernel
def block2952n227 := block2952n113 + (block3065n114 <<< 1599741)
theorem block2952n227eq : catRows 14157 (row 13 33 33 P) 227 2952 = block2952n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 2952 block2952n113 block3065n114 block2952n113eq block3065n114eq
def block2725n454 := block2725n227 + (block2952n227 <<< 3213639)
theorem block2725n454eq : catRows 14157 (row 13 33 33 P) 454 2725 = block2725n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 2725 block2725n227 block2952n227 block2725n227eq block2952n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3179n113 := eval% (catRows 14157 (row 13 33 33 P) 113 3179)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3179n113eq : catRows 14157 (row 13 33 33 P) 113 3179 = block3179n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3292n114 := eval% (catRows 14157 (row 13 33 33 P) 114 3292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3292n114eq : catRows 14157 (row 13 33 33 P) 114 3292 = block3292n114 := by decide +kernel
def block3179n227 := block3179n113 + (block3292n114 <<< 1599741)
theorem block3179n227eq : catRows 14157 (row 13 33 33 P) 227 3179 = block3179n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 3179 block3179n113 block3292n114 block3179n113eq block3292n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3406n114 := eval% (catRows 14157 (row 13 33 33 P) 114 3406)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3406n114eq : catRows 14157 (row 13 33 33 P) 114 3406 = block3406n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3520n114 := eval% (catRows 14157 (row 13 33 33 P) 114 3520)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3520n114eq : catRows 14157 (row 13 33 33 P) 114 3520 = block3520n114 := by decide +kernel
def block3406n228 := block3406n114 + (block3520n114 <<< 1613898)
theorem block3406n228eq : catRows 14157 (row 13 33 33 P) 228 3406 = block3406n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 3406 block3406n114 block3520n114 block3406n114eq block3520n114eq
def block3179n455 := block3179n227 + (block3406n228 <<< 3213639)
theorem block3179n455eq : catRows 14157 (row 13 33 33 P) 455 3179 = block3179n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 3179 block3179n227 block3406n228 block3179n227eq block3406n228eq
def block2725n909 := block2725n454 + (block3179n455 <<< 6427278)
theorem block2725n909eq : catRows 14157 (row 13 33 33 P) 909 2725 = block2725n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 2725 block2725n454 block3179n455 block2725n454eq block3179n455eq
def block1817n1817 := block1817n908 + (block2725n909 <<< 12854556)
theorem block1817n1817eq : catRows 14157 (row 13 33 33 P) 1817 1817 = block1817n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 1817 block1817n908 block2725n909 block1817n908eq block2725n909eq
def block0n3634 := block0n1817 + (block1817n1817 <<< 25723269)
theorem block0n3634eq : catRows 14157 (row 13 33 33 P) 3634 0 = block0n3634 :=
  PivotSteps.join 14157 (row 13 33 33 P) 1817 1817 0 block0n1817 block1817n1817 block0n1817eq block1817n1817eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3634n113 := eval% (catRows 14157 (row 13 33 33 P) 113 3634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3634n113eq : catRows 14157 (row 13 33 33 P) 113 3634 = block3634n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3747n114 := eval% (catRows 14157 (row 13 33 33 P) 114 3747)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3747n114eq : catRows 14157 (row 13 33 33 P) 114 3747 = block3747n114 := by decide +kernel
def block3634n227 := block3634n113 + (block3747n114 <<< 1599741)
theorem block3634n227eq : catRows 14157 (row 13 33 33 P) 227 3634 = block3634n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 3634 block3634n113 block3747n114 block3634n113eq block3747n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3861n113 := eval% (catRows 14157 (row 13 33 33 P) 113 3861)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3861n113eq : catRows 14157 (row 13 33 33 P) 113 3861 = block3861n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3974n114 := eval% (catRows 14157 (row 13 33 33 P) 114 3974)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3974n114eq : catRows 14157 (row 13 33 33 P) 114 3974 = block3974n114 := by decide +kernel
def block3861n227 := block3861n113 + (block3974n114 <<< 1599741)
theorem block3861n227eq : catRows 14157 (row 13 33 33 P) 227 3861 = block3861n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 3861 block3861n113 block3974n114 block3861n113eq block3974n114eq
def block3634n454 := block3634n227 + (block3861n227 <<< 3213639)
theorem block3634n454eq : catRows 14157 (row 13 33 33 P) 454 3634 = block3634n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 3634 block3634n227 block3861n227 block3634n227eq block3861n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4088n113 := eval% (catRows 14157 (row 13 33 33 P) 113 4088)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4088n113eq : catRows 14157 (row 13 33 33 P) 113 4088 = block4088n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4201n114 := eval% (catRows 14157 (row 13 33 33 P) 114 4201)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4201n114eq : catRows 14157 (row 13 33 33 P) 114 4201 = block4201n114 := by decide +kernel
def block4088n227 := block4088n113 + (block4201n114 <<< 1599741)
theorem block4088n227eq : catRows 14157 (row 13 33 33 P) 227 4088 = block4088n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 4088 block4088n113 block4201n114 block4088n113eq block4201n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4315n113 := eval% (catRows 14157 (row 13 33 33 P) 113 4315)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4315n113eq : catRows 14157 (row 13 33 33 P) 113 4315 = block4315n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4428n114 := eval% (catRows 14157 (row 13 33 33 P) 114 4428)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4428n114eq : catRows 14157 (row 13 33 33 P) 114 4428 = block4428n114 := by decide +kernel
def block4315n227 := block4315n113 + (block4428n114 <<< 1599741)
theorem block4315n227eq : catRows 14157 (row 13 33 33 P) 227 4315 = block4315n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 4315 block4315n113 block4428n114 block4315n113eq block4428n114eq
def block4088n454 := block4088n227 + (block4315n227 <<< 3213639)
theorem block4088n454eq : catRows 14157 (row 13 33 33 P) 454 4088 = block4088n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 4088 block4088n227 block4315n227 block4088n227eq block4315n227eq
def block3634n908 := block3634n454 + (block4088n454 <<< 6427278)
theorem block3634n908eq : catRows 14157 (row 13 33 33 P) 908 3634 = block3634n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 3634 block3634n454 block4088n454 block3634n454eq block4088n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4542n113 := eval% (catRows 14157 (row 13 33 33 P) 113 4542)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4542n113eq : catRows 14157 (row 13 33 33 P) 113 4542 = block4542n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4655n114 := eval% (catRows 14157 (row 13 33 33 P) 114 4655)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4655n114eq : catRows 14157 (row 13 33 33 P) 114 4655 = block4655n114 := by decide +kernel
def block4542n227 := block4542n113 + (block4655n114 <<< 1599741)
theorem block4542n227eq : catRows 14157 (row 13 33 33 P) 227 4542 = block4542n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 4542 block4542n113 block4655n114 block4542n113eq block4655n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4769n113 := eval% (catRows 14157 (row 13 33 33 P) 113 4769)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4769n113eq : catRows 14157 (row 13 33 33 P) 113 4769 = block4769n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4882n114 := eval% (catRows 14157 (row 13 33 33 P) 114 4882)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4882n114eq : catRows 14157 (row 13 33 33 P) 114 4882 = block4882n114 := by decide +kernel
def block4769n227 := block4769n113 + (block4882n114 <<< 1599741)
theorem block4769n227eq : catRows 14157 (row 13 33 33 P) 227 4769 = block4769n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 4769 block4769n113 block4882n114 block4769n113eq block4882n114eq
def block4542n454 := block4542n227 + (block4769n227 <<< 3213639)
theorem block4542n454eq : catRows 14157 (row 13 33 33 P) 454 4542 = block4542n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 4542 block4542n227 block4769n227 block4542n227eq block4769n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4996n113 := eval% (catRows 14157 (row 13 33 33 P) 113 4996)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4996n113eq : catRows 14157 (row 13 33 33 P) 113 4996 = block4996n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5109n114 := eval% (catRows 14157 (row 13 33 33 P) 114 5109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5109n114eq : catRows 14157 (row 13 33 33 P) 114 5109 = block5109n114 := by decide +kernel
def block4996n227 := block4996n113 + (block5109n114 <<< 1599741)
theorem block4996n227eq : catRows 14157 (row 13 33 33 P) 227 4996 = block4996n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 4996 block4996n113 block5109n114 block4996n113eq block5109n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5223n114 := eval% (catRows 14157 (row 13 33 33 P) 114 5223)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5223n114eq : catRows 14157 (row 13 33 33 P) 114 5223 = block5223n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5337n114 := eval% (catRows 14157 (row 13 33 33 P) 114 5337)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5337n114eq : catRows 14157 (row 13 33 33 P) 114 5337 = block5337n114 := by decide +kernel
def block5223n228 := block5223n114 + (block5337n114 <<< 1613898)
theorem block5223n228eq : catRows 14157 (row 13 33 33 P) 228 5223 = block5223n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 5223 block5223n114 block5337n114 block5223n114eq block5337n114eq
def block4996n455 := block4996n227 + (block5223n228 <<< 3213639)
theorem block4996n455eq : catRows 14157 (row 13 33 33 P) 455 4996 = block4996n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 4996 block4996n227 block5223n228 block4996n227eq block5223n228eq
def block4542n909 := block4542n454 + (block4996n455 <<< 6427278)
theorem block4542n909eq : catRows 14157 (row 13 33 33 P) 909 4542 = block4542n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 4542 block4542n454 block4996n455 block4542n454eq block4996n455eq
def block3634n1817 := block3634n908 + (block4542n909 <<< 12854556)
theorem block3634n1817eq : catRows 14157 (row 13 33 33 P) 1817 3634 = block3634n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 3634 block3634n908 block4542n909 block3634n908eq block4542n909eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5451n113 := eval% (catRows 14157 (row 13 33 33 P) 113 5451)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5451n113eq : catRows 14157 (row 13 33 33 P) 113 5451 = block5451n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5564n114 := eval% (catRows 14157 (row 13 33 33 P) 114 5564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5564n114eq : catRows 14157 (row 13 33 33 P) 114 5564 = block5564n114 := by decide +kernel
def block5451n227 := block5451n113 + (block5564n114 <<< 1599741)
theorem block5451n227eq : catRows 14157 (row 13 33 33 P) 227 5451 = block5451n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 5451 block5451n113 block5564n114 block5451n113eq block5564n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5678n113 := eval% (catRows 14157 (row 13 33 33 P) 113 5678)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5678n113eq : catRows 14157 (row 13 33 33 P) 113 5678 = block5678n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5791n114 := eval% (catRows 14157 (row 13 33 33 P) 114 5791)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5791n114eq : catRows 14157 (row 13 33 33 P) 114 5791 = block5791n114 := by decide +kernel
def block5678n227 := block5678n113 + (block5791n114 <<< 1599741)
theorem block5678n227eq : catRows 14157 (row 13 33 33 P) 227 5678 = block5678n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 5678 block5678n113 block5791n114 block5678n113eq block5791n114eq
def block5451n454 := block5451n227 + (block5678n227 <<< 3213639)
theorem block5451n454eq : catRows 14157 (row 13 33 33 P) 454 5451 = block5451n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 5451 block5451n227 block5678n227 block5451n227eq block5678n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5905n113 := eval% (catRows 14157 (row 13 33 33 P) 113 5905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5905n113eq : catRows 14157 (row 13 33 33 P) 113 5905 = block5905n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6018n114 := eval% (catRows 14157 (row 13 33 33 P) 114 6018)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6018n114eq : catRows 14157 (row 13 33 33 P) 114 6018 = block6018n114 := by decide +kernel
def block5905n227 := block5905n113 + (block6018n114 <<< 1599741)
theorem block5905n227eq : catRows 14157 (row 13 33 33 P) 227 5905 = block5905n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 5905 block5905n113 block6018n114 block5905n113eq block6018n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6132n113 := eval% (catRows 14157 (row 13 33 33 P) 113 6132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6132n113eq : catRows 14157 (row 13 33 33 P) 113 6132 = block6132n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6245n114 := eval% (catRows 14157 (row 13 33 33 P) 114 6245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6245n114eq : catRows 14157 (row 13 33 33 P) 114 6245 = block6245n114 := by decide +kernel
def block6132n227 := block6132n113 + (block6245n114 <<< 1599741)
theorem block6132n227eq : catRows 14157 (row 13 33 33 P) 227 6132 = block6132n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 6132 block6132n113 block6245n114 block6132n113eq block6245n114eq
def block5905n454 := block5905n227 + (block6132n227 <<< 3213639)
theorem block5905n454eq : catRows 14157 (row 13 33 33 P) 454 5905 = block5905n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 5905 block5905n227 block6132n227 block5905n227eq block6132n227eq
def block5451n908 := block5451n454 + (block5905n454 <<< 6427278)
theorem block5451n908eq : catRows 14157 (row 13 33 33 P) 908 5451 = block5451n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 5451 block5451n454 block5905n454 block5451n454eq block5905n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6359n113 := eval% (catRows 14157 (row 13 33 33 P) 113 6359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6359n113eq : catRows 14157 (row 13 33 33 P) 113 6359 = block6359n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6472n114 := eval% (catRows 14157 (row 13 33 33 P) 114 6472)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6472n114eq : catRows 14157 (row 13 33 33 P) 114 6472 = block6472n114 := by decide +kernel
def block6359n227 := block6359n113 + (block6472n114 <<< 1599741)
theorem block6359n227eq : catRows 14157 (row 13 33 33 P) 227 6359 = block6359n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 6359 block6359n113 block6472n114 block6359n113eq block6472n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6586n113 := eval% (catRows 14157 (row 13 33 33 P) 113 6586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6586n113eq : catRows 14157 (row 13 33 33 P) 113 6586 = block6586n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6699n114 := eval% (catRows 14157 (row 13 33 33 P) 114 6699)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6699n114eq : catRows 14157 (row 13 33 33 P) 114 6699 = block6699n114 := by decide +kernel
def block6586n227 := block6586n113 + (block6699n114 <<< 1599741)
theorem block6586n227eq : catRows 14157 (row 13 33 33 P) 227 6586 = block6586n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 6586 block6586n113 block6699n114 block6586n113eq block6699n114eq
def block6359n454 := block6359n227 + (block6586n227 <<< 3213639)
theorem block6359n454eq : catRows 14157 (row 13 33 33 P) 454 6359 = block6359n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 6359 block6359n227 block6586n227 block6359n227eq block6586n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6813n113 := eval% (catRows 14157 (row 13 33 33 P) 113 6813)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6813n113eq : catRows 14157 (row 13 33 33 P) 113 6813 = block6813n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6926n114 := eval% (catRows 14157 (row 13 33 33 P) 114 6926)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6926n114eq : catRows 14157 (row 13 33 33 P) 114 6926 = block6926n114 := by decide +kernel
def block6813n227 := block6813n113 + (block6926n114 <<< 1599741)
theorem block6813n227eq : catRows 14157 (row 13 33 33 P) 227 6813 = block6813n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 6813 block6813n113 block6926n114 block6813n113eq block6926n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7040n114 := eval% (catRows 14157 (row 13 33 33 P) 114 7040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7040n114eq : catRows 14157 (row 13 33 33 P) 114 7040 = block7040n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7154n114 := eval% (catRows 14157 (row 13 33 33 P) 114 7154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7154n114eq : catRows 14157 (row 13 33 33 P) 114 7154 = block7154n114 := by decide +kernel
def block7040n228 := block7040n114 + (block7154n114 <<< 1613898)
theorem block7040n228eq : catRows 14157 (row 13 33 33 P) 228 7040 = block7040n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 7040 block7040n114 block7154n114 block7040n114eq block7154n114eq
def block6813n455 := block6813n227 + (block7040n228 <<< 3213639)
theorem block6813n455eq : catRows 14157 (row 13 33 33 P) 455 6813 = block6813n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 6813 block6813n227 block7040n228 block6813n227eq block7040n228eq
def block6359n909 := block6359n454 + (block6813n455 <<< 6427278)
theorem block6359n909eq : catRows 14157 (row 13 33 33 P) 909 6359 = block6359n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 6359 block6359n454 block6813n455 block6359n454eq block6813n455eq
def block5451n1817 := block5451n908 + (block6359n909 <<< 12854556)
theorem block5451n1817eq : catRows 14157 (row 13 33 33 P) 1817 5451 = block5451n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 5451 block5451n908 block6359n909 block5451n908eq block6359n909eq
def block3634n3634 := block3634n1817 + (block5451n1817 <<< 25723269)
theorem block3634n3634eq : catRows 14157 (row 13 33 33 P) 3634 3634 = block3634n3634 :=
  PivotSteps.join 14157 (row 13 33 33 P) 1817 1817 3634 block3634n1817 block5451n1817 block3634n1817eq block5451n1817eq
def block0n7268 := block0n3634 + (block3634n3634 <<< 51446538)
theorem block0n7268eq : catRows 14157 (row 13 33 33 P) 7268 0 = block0n7268 :=
  PivotSteps.join 14157 (row 13 33 33 P) 3634 3634 0 block0n3634 block3634n3634 block0n3634eq block3634n3634eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7268n113 := eval% (catRows 14157 (row 13 33 33 P) 113 7268)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7268n113eq : catRows 14157 (row 13 33 33 P) 113 7268 = block7268n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7381n114 := eval% (catRows 14157 (row 13 33 33 P) 114 7381)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7381n114eq : catRows 14157 (row 13 33 33 P) 114 7381 = block7381n114 := by decide +kernel
def block7268n227 := block7268n113 + (block7381n114 <<< 1599741)
theorem block7268n227eq : catRows 14157 (row 13 33 33 P) 227 7268 = block7268n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 7268 block7268n113 block7381n114 block7268n113eq block7381n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7495n113 := eval% (catRows 14157 (row 13 33 33 P) 113 7495)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7495n113eq : catRows 14157 (row 13 33 33 P) 113 7495 = block7495n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7608n114 := eval% (catRows 14157 (row 13 33 33 P) 114 7608)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7608n114eq : catRows 14157 (row 13 33 33 P) 114 7608 = block7608n114 := by decide +kernel
def block7495n227 := block7495n113 + (block7608n114 <<< 1599741)
theorem block7495n227eq : catRows 14157 (row 13 33 33 P) 227 7495 = block7495n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 7495 block7495n113 block7608n114 block7495n113eq block7608n114eq
def block7268n454 := block7268n227 + (block7495n227 <<< 3213639)
theorem block7268n454eq : catRows 14157 (row 13 33 33 P) 454 7268 = block7268n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 7268 block7268n227 block7495n227 block7268n227eq block7495n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7722n113 := eval% (catRows 14157 (row 13 33 33 P) 113 7722)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7722n113eq : catRows 14157 (row 13 33 33 P) 113 7722 = block7722n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7835n114 := eval% (catRows 14157 (row 13 33 33 P) 114 7835)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7835n114eq : catRows 14157 (row 13 33 33 P) 114 7835 = block7835n114 := by decide +kernel
def block7722n227 := block7722n113 + (block7835n114 <<< 1599741)
theorem block7722n227eq : catRows 14157 (row 13 33 33 P) 227 7722 = block7722n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 7722 block7722n113 block7835n114 block7722n113eq block7835n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7949n113 := eval% (catRows 14157 (row 13 33 33 P) 113 7949)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7949n113eq : catRows 14157 (row 13 33 33 P) 113 7949 = block7949n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8062n114 := eval% (catRows 14157 (row 13 33 33 P) 114 8062)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8062n114eq : catRows 14157 (row 13 33 33 P) 114 8062 = block8062n114 := by decide +kernel
def block7949n227 := block7949n113 + (block8062n114 <<< 1599741)
theorem block7949n227eq : catRows 14157 (row 13 33 33 P) 227 7949 = block7949n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 7949 block7949n113 block8062n114 block7949n113eq block8062n114eq
def block7722n454 := block7722n227 + (block7949n227 <<< 3213639)
theorem block7722n454eq : catRows 14157 (row 13 33 33 P) 454 7722 = block7722n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 7722 block7722n227 block7949n227 block7722n227eq block7949n227eq
def block7268n908 := block7268n454 + (block7722n454 <<< 6427278)
theorem block7268n908eq : catRows 14157 (row 13 33 33 P) 908 7268 = block7268n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 7268 block7268n454 block7722n454 block7268n454eq block7722n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8176n113 := eval% (catRows 14157 (row 13 33 33 P) 113 8176)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8176n113eq : catRows 14157 (row 13 33 33 P) 113 8176 = block8176n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8289n114 := eval% (catRows 14157 (row 13 33 33 P) 114 8289)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8289n114eq : catRows 14157 (row 13 33 33 P) 114 8289 = block8289n114 := by decide +kernel
def block8176n227 := block8176n113 + (block8289n114 <<< 1599741)
theorem block8176n227eq : catRows 14157 (row 13 33 33 P) 227 8176 = block8176n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 8176 block8176n113 block8289n114 block8176n113eq block8289n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8403n113 := eval% (catRows 14157 (row 13 33 33 P) 113 8403)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8403n113eq : catRows 14157 (row 13 33 33 P) 113 8403 = block8403n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8516n114 := eval% (catRows 14157 (row 13 33 33 P) 114 8516)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8516n114eq : catRows 14157 (row 13 33 33 P) 114 8516 = block8516n114 := by decide +kernel
def block8403n227 := block8403n113 + (block8516n114 <<< 1599741)
theorem block8403n227eq : catRows 14157 (row 13 33 33 P) 227 8403 = block8403n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 8403 block8403n113 block8516n114 block8403n113eq block8516n114eq
def block8176n454 := block8176n227 + (block8403n227 <<< 3213639)
theorem block8176n454eq : catRows 14157 (row 13 33 33 P) 454 8176 = block8176n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 8176 block8176n227 block8403n227 block8176n227eq block8403n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8630n113 := eval% (catRows 14157 (row 13 33 33 P) 113 8630)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8630n113eq : catRows 14157 (row 13 33 33 P) 113 8630 = block8630n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8743n114 := eval% (catRows 14157 (row 13 33 33 P) 114 8743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8743n114eq : catRows 14157 (row 13 33 33 P) 114 8743 = block8743n114 := by decide +kernel
def block8630n227 := block8630n113 + (block8743n114 <<< 1599741)
theorem block8630n227eq : catRows 14157 (row 13 33 33 P) 227 8630 = block8630n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 8630 block8630n113 block8743n114 block8630n113eq block8743n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8857n114 := eval% (catRows 14157 (row 13 33 33 P) 114 8857)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8857n114eq : catRows 14157 (row 13 33 33 P) 114 8857 = block8857n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8971n114 := eval% (catRows 14157 (row 13 33 33 P) 114 8971)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8971n114eq : catRows 14157 (row 13 33 33 P) 114 8971 = block8971n114 := by decide +kernel
def block8857n228 := block8857n114 + (block8971n114 <<< 1613898)
theorem block8857n228eq : catRows 14157 (row 13 33 33 P) 228 8857 = block8857n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 8857 block8857n114 block8971n114 block8857n114eq block8971n114eq
def block8630n455 := block8630n227 + (block8857n228 <<< 3213639)
theorem block8630n455eq : catRows 14157 (row 13 33 33 P) 455 8630 = block8630n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 8630 block8630n227 block8857n228 block8630n227eq block8857n228eq
def block8176n909 := block8176n454 + (block8630n455 <<< 6427278)
theorem block8176n909eq : catRows 14157 (row 13 33 33 P) 909 8176 = block8176n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 8176 block8176n454 block8630n455 block8176n454eq block8630n455eq
def block7268n1817 := block7268n908 + (block8176n909 <<< 12854556)
theorem block7268n1817eq : catRows 14157 (row 13 33 33 P) 1817 7268 = block7268n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 7268 block7268n908 block8176n909 block7268n908eq block8176n909eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9085n113 := eval% (catRows 14157 (row 13 33 33 P) 113 9085)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9085n113eq : catRows 14157 (row 13 33 33 P) 113 9085 = block9085n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9198n114 := eval% (catRows 14157 (row 13 33 33 P) 114 9198)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9198n114eq : catRows 14157 (row 13 33 33 P) 114 9198 = block9198n114 := by decide +kernel
def block9085n227 := block9085n113 + (block9198n114 <<< 1599741)
theorem block9085n227eq : catRows 14157 (row 13 33 33 P) 227 9085 = block9085n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 9085 block9085n113 block9198n114 block9085n113eq block9198n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9312n113 := eval% (catRows 14157 (row 13 33 33 P) 113 9312)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9312n113eq : catRows 14157 (row 13 33 33 P) 113 9312 = block9312n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9425n114 := eval% (catRows 14157 (row 13 33 33 P) 114 9425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9425n114eq : catRows 14157 (row 13 33 33 P) 114 9425 = block9425n114 := by decide +kernel
def block9312n227 := block9312n113 + (block9425n114 <<< 1599741)
theorem block9312n227eq : catRows 14157 (row 13 33 33 P) 227 9312 = block9312n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 9312 block9312n113 block9425n114 block9312n113eq block9425n114eq
def block9085n454 := block9085n227 + (block9312n227 <<< 3213639)
theorem block9085n454eq : catRows 14157 (row 13 33 33 P) 454 9085 = block9085n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 9085 block9085n227 block9312n227 block9085n227eq block9312n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9539n113 := eval% (catRows 14157 (row 13 33 33 P) 113 9539)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9539n113eq : catRows 14157 (row 13 33 33 P) 113 9539 = block9539n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9652n114 := eval% (catRows 14157 (row 13 33 33 P) 114 9652)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9652n114eq : catRows 14157 (row 13 33 33 P) 114 9652 = block9652n114 := by decide +kernel
def block9539n227 := block9539n113 + (block9652n114 <<< 1599741)
theorem block9539n227eq : catRows 14157 (row 13 33 33 P) 227 9539 = block9539n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 9539 block9539n113 block9652n114 block9539n113eq block9652n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9766n113 := eval% (catRows 14157 (row 13 33 33 P) 113 9766)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9766n113eq : catRows 14157 (row 13 33 33 P) 113 9766 = block9766n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9879n114 := eval% (catRows 14157 (row 13 33 33 P) 114 9879)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9879n114eq : catRows 14157 (row 13 33 33 P) 114 9879 = block9879n114 := by decide +kernel
def block9766n227 := block9766n113 + (block9879n114 <<< 1599741)
theorem block9766n227eq : catRows 14157 (row 13 33 33 P) 227 9766 = block9766n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 9766 block9766n113 block9879n114 block9766n113eq block9879n114eq
def block9539n454 := block9539n227 + (block9766n227 <<< 3213639)
theorem block9539n454eq : catRows 14157 (row 13 33 33 P) 454 9539 = block9539n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 9539 block9539n227 block9766n227 block9539n227eq block9766n227eq
def block9085n908 := block9085n454 + (block9539n454 <<< 6427278)
theorem block9085n908eq : catRows 14157 (row 13 33 33 P) 908 9085 = block9085n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 9085 block9085n454 block9539n454 block9085n454eq block9539n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9993n113 := eval% (catRows 14157 (row 13 33 33 P) 113 9993)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9993n113eq : catRows 14157 (row 13 33 33 P) 113 9993 = block9993n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10106n114 := eval% (catRows 14157 (row 13 33 33 P) 114 10106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10106n114eq : catRows 14157 (row 13 33 33 P) 114 10106 = block10106n114 := by decide +kernel
def block9993n227 := block9993n113 + (block10106n114 <<< 1599741)
theorem block9993n227eq : catRows 14157 (row 13 33 33 P) 227 9993 = block9993n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 9993 block9993n113 block10106n114 block9993n113eq block10106n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10220n113 := eval% (catRows 14157 (row 13 33 33 P) 113 10220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10220n113eq : catRows 14157 (row 13 33 33 P) 113 10220 = block10220n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10333n114 := eval% (catRows 14157 (row 13 33 33 P) 114 10333)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10333n114eq : catRows 14157 (row 13 33 33 P) 114 10333 = block10333n114 := by decide +kernel
def block10220n227 := block10220n113 + (block10333n114 <<< 1599741)
theorem block10220n227eq : catRows 14157 (row 13 33 33 P) 227 10220 = block10220n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 10220 block10220n113 block10333n114 block10220n113eq block10333n114eq
def block9993n454 := block9993n227 + (block10220n227 <<< 3213639)
theorem block9993n454eq : catRows 14157 (row 13 33 33 P) 454 9993 = block9993n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 9993 block9993n227 block10220n227 block9993n227eq block10220n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10447n113 := eval% (catRows 14157 (row 13 33 33 P) 113 10447)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10447n113eq : catRows 14157 (row 13 33 33 P) 113 10447 = block10447n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10560n114 := eval% (catRows 14157 (row 13 33 33 P) 114 10560)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10560n114eq : catRows 14157 (row 13 33 33 P) 114 10560 = block10560n114 := by decide +kernel
def block10447n227 := block10447n113 + (block10560n114 <<< 1599741)
theorem block10447n227eq : catRows 14157 (row 13 33 33 P) 227 10447 = block10447n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 10447 block10447n113 block10560n114 block10447n113eq block10560n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10674n114 := eval% (catRows 14157 (row 13 33 33 P) 114 10674)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10674n114eq : catRows 14157 (row 13 33 33 P) 114 10674 = block10674n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10788n114 := eval% (catRows 14157 (row 13 33 33 P) 114 10788)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10788n114eq : catRows 14157 (row 13 33 33 P) 114 10788 = block10788n114 := by decide +kernel
def block10674n228 := block10674n114 + (block10788n114 <<< 1613898)
theorem block10674n228eq : catRows 14157 (row 13 33 33 P) 228 10674 = block10674n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 10674 block10674n114 block10788n114 block10674n114eq block10788n114eq
def block10447n455 := block10447n227 + (block10674n228 <<< 3213639)
theorem block10447n455eq : catRows 14157 (row 13 33 33 P) 455 10447 = block10447n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 10447 block10447n227 block10674n228 block10447n227eq block10674n228eq
def block9993n909 := block9993n454 + (block10447n455 <<< 6427278)
theorem block9993n909eq : catRows 14157 (row 13 33 33 P) 909 9993 = block9993n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 9993 block9993n454 block10447n455 block9993n454eq block10447n455eq
def block9085n1817 := block9085n908 + (block9993n909 <<< 12854556)
theorem block9085n1817eq : catRows 14157 (row 13 33 33 P) 1817 9085 = block9085n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 9085 block9085n908 block9993n909 block9085n908eq block9993n909eq
def block7268n3634 := block7268n1817 + (block9085n1817 <<< 25723269)
theorem block7268n3634eq : catRows 14157 (row 13 33 33 P) 3634 7268 = block7268n3634 :=
  PivotSteps.join 14157 (row 13 33 33 P) 1817 1817 7268 block7268n1817 block9085n1817 block7268n1817eq block9085n1817eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10902n113 := eval% (catRows 14157 (row 13 33 33 P) 113 10902)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10902n113eq : catRows 14157 (row 13 33 33 P) 113 10902 = block10902n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11015n114 := eval% (catRows 14157 (row 13 33 33 P) 114 11015)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11015n114eq : catRows 14157 (row 13 33 33 P) 114 11015 = block11015n114 := by decide +kernel
def block10902n227 := block10902n113 + (block11015n114 <<< 1599741)
theorem block10902n227eq : catRows 14157 (row 13 33 33 P) 227 10902 = block10902n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 10902 block10902n113 block11015n114 block10902n113eq block11015n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11129n113 := eval% (catRows 14157 (row 13 33 33 P) 113 11129)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11129n113eq : catRows 14157 (row 13 33 33 P) 113 11129 = block11129n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11242n114 := eval% (catRows 14157 (row 13 33 33 P) 114 11242)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11242n114eq : catRows 14157 (row 13 33 33 P) 114 11242 = block11242n114 := by decide +kernel
def block11129n227 := block11129n113 + (block11242n114 <<< 1599741)
theorem block11129n227eq : catRows 14157 (row 13 33 33 P) 227 11129 = block11129n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 11129 block11129n113 block11242n114 block11129n113eq block11242n114eq
def block10902n454 := block10902n227 + (block11129n227 <<< 3213639)
theorem block10902n454eq : catRows 14157 (row 13 33 33 P) 454 10902 = block10902n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 10902 block10902n227 block11129n227 block10902n227eq block11129n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11356n113 := eval% (catRows 14157 (row 13 33 33 P) 113 11356)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11356n113eq : catRows 14157 (row 13 33 33 P) 113 11356 = block11356n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11469n114 := eval% (catRows 14157 (row 13 33 33 P) 114 11469)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11469n114eq : catRows 14157 (row 13 33 33 P) 114 11469 = block11469n114 := by decide +kernel
def block11356n227 := block11356n113 + (block11469n114 <<< 1599741)
theorem block11356n227eq : catRows 14157 (row 13 33 33 P) 227 11356 = block11356n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 11356 block11356n113 block11469n114 block11356n113eq block11469n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11583n113 := eval% (catRows 14157 (row 13 33 33 P) 113 11583)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11583n113eq : catRows 14157 (row 13 33 33 P) 113 11583 = block11583n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11696n114 := eval% (catRows 14157 (row 13 33 33 P) 114 11696)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11696n114eq : catRows 14157 (row 13 33 33 P) 114 11696 = block11696n114 := by decide +kernel
def block11583n227 := block11583n113 + (block11696n114 <<< 1599741)
theorem block11583n227eq : catRows 14157 (row 13 33 33 P) 227 11583 = block11583n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 11583 block11583n113 block11696n114 block11583n113eq block11696n114eq
def block11356n454 := block11356n227 + (block11583n227 <<< 3213639)
theorem block11356n454eq : catRows 14157 (row 13 33 33 P) 454 11356 = block11356n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 11356 block11356n227 block11583n227 block11356n227eq block11583n227eq
def block10902n908 := block10902n454 + (block11356n454 <<< 6427278)
theorem block10902n908eq : catRows 14157 (row 13 33 33 P) 908 10902 = block10902n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 10902 block10902n454 block11356n454 block10902n454eq block11356n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11810n113 := eval% (catRows 14157 (row 13 33 33 P) 113 11810)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11810n113eq : catRows 14157 (row 13 33 33 P) 113 11810 = block11810n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11923n114 := eval% (catRows 14157 (row 13 33 33 P) 114 11923)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11923n114eq : catRows 14157 (row 13 33 33 P) 114 11923 = block11923n114 := by decide +kernel
def block11810n227 := block11810n113 + (block11923n114 <<< 1599741)
theorem block11810n227eq : catRows 14157 (row 13 33 33 P) 227 11810 = block11810n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 11810 block11810n113 block11923n114 block11810n113eq block11923n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12037n113 := eval% (catRows 14157 (row 13 33 33 P) 113 12037)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12037n113eq : catRows 14157 (row 13 33 33 P) 113 12037 = block12037n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12150n114 := eval% (catRows 14157 (row 13 33 33 P) 114 12150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12150n114eq : catRows 14157 (row 13 33 33 P) 114 12150 = block12150n114 := by decide +kernel
def block12037n227 := block12037n113 + (block12150n114 <<< 1599741)
theorem block12037n227eq : catRows 14157 (row 13 33 33 P) 227 12037 = block12037n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 12037 block12037n113 block12150n114 block12037n113eq block12150n114eq
def block11810n454 := block11810n227 + (block12037n227 <<< 3213639)
theorem block11810n454eq : catRows 14157 (row 13 33 33 P) 454 11810 = block11810n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 11810 block11810n227 block12037n227 block11810n227eq block12037n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12264n113 := eval% (catRows 14157 (row 13 33 33 P) 113 12264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12264n113eq : catRows 14157 (row 13 33 33 P) 113 12264 = block12264n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12377n114 := eval% (catRows 14157 (row 13 33 33 P) 114 12377)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12377n114eq : catRows 14157 (row 13 33 33 P) 114 12377 = block12377n114 := by decide +kernel
def block12264n227 := block12264n113 + (block12377n114 <<< 1599741)
theorem block12264n227eq : catRows 14157 (row 13 33 33 P) 227 12264 = block12264n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 12264 block12264n113 block12377n114 block12264n113eq block12377n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12491n114 := eval% (catRows 14157 (row 13 33 33 P) 114 12491)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12491n114eq : catRows 14157 (row 13 33 33 P) 114 12491 = block12491n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12605n114 := eval% (catRows 14157 (row 13 33 33 P) 114 12605)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12605n114eq : catRows 14157 (row 13 33 33 P) 114 12605 = block12605n114 := by decide +kernel
def block12491n228 := block12491n114 + (block12605n114 <<< 1613898)
theorem block12491n228eq : catRows 14157 (row 13 33 33 P) 228 12491 = block12491n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 12491 block12491n114 block12605n114 block12491n114eq block12605n114eq
def block12264n455 := block12264n227 + (block12491n228 <<< 3213639)
theorem block12264n455eq : catRows 14157 (row 13 33 33 P) 455 12264 = block12264n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 12264 block12264n227 block12491n228 block12264n227eq block12491n228eq
def block11810n909 := block11810n454 + (block12264n455 <<< 6427278)
theorem block11810n909eq : catRows 14157 (row 13 33 33 P) 909 11810 = block11810n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 11810 block11810n454 block12264n455 block11810n454eq block12264n455eq
def block10902n1817 := block10902n908 + (block11810n909 <<< 12854556)
theorem block10902n1817eq : catRows 14157 (row 13 33 33 P) 1817 10902 = block10902n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 10902 block10902n908 block11810n909 block10902n908eq block11810n909eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12719n113 := eval% (catRows 14157 (row 13 33 33 P) 113 12719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12719n113eq : catRows 14157 (row 13 33 33 P) 113 12719 = block12719n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12832n114 := eval% (catRows 14157 (row 13 33 33 P) 114 12832)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12832n114eq : catRows 14157 (row 13 33 33 P) 114 12832 = block12832n114 := by decide +kernel
def block12719n227 := block12719n113 + (block12832n114 <<< 1599741)
theorem block12719n227eq : catRows 14157 (row 13 33 33 P) 227 12719 = block12719n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 12719 block12719n113 block12832n114 block12719n113eq block12832n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12946n113 := eval% (catRows 14157 (row 13 33 33 P) 113 12946)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12946n113eq : catRows 14157 (row 13 33 33 P) 113 12946 = block12946n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13059n114 := eval% (catRows 14157 (row 13 33 33 P) 114 13059)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13059n114eq : catRows 14157 (row 13 33 33 P) 114 13059 = block13059n114 := by decide +kernel
def block12946n227 := block12946n113 + (block13059n114 <<< 1599741)
theorem block12946n227eq : catRows 14157 (row 13 33 33 P) 227 12946 = block12946n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 12946 block12946n113 block13059n114 block12946n113eq block13059n114eq
def block12719n454 := block12719n227 + (block12946n227 <<< 3213639)
theorem block12719n454eq : catRows 14157 (row 13 33 33 P) 454 12719 = block12719n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 12719 block12719n227 block12946n227 block12719n227eq block12946n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13173n113 := eval% (catRows 14157 (row 13 33 33 P) 113 13173)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13173n113eq : catRows 14157 (row 13 33 33 P) 113 13173 = block13173n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13286n114 := eval% (catRows 14157 (row 13 33 33 P) 114 13286)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13286n114eq : catRows 14157 (row 13 33 33 P) 114 13286 = block13286n114 := by decide +kernel
def block13173n227 := block13173n113 + (block13286n114 <<< 1599741)
theorem block13173n227eq : catRows 14157 (row 13 33 33 P) 227 13173 = block13173n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 13173 block13173n113 block13286n114 block13173n113eq block13286n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13400n113 := eval% (catRows 14157 (row 13 33 33 P) 113 13400)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13400n113eq : catRows 14157 (row 13 33 33 P) 113 13400 = block13400n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13513n114 := eval% (catRows 14157 (row 13 33 33 P) 114 13513)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13513n114eq : catRows 14157 (row 13 33 33 P) 114 13513 = block13513n114 := by decide +kernel
def block13400n227 := block13400n113 + (block13513n114 <<< 1599741)
theorem block13400n227eq : catRows 14157 (row 13 33 33 P) 227 13400 = block13400n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 13400 block13400n113 block13513n114 block13400n113eq block13513n114eq
def block13173n454 := block13173n227 + (block13400n227 <<< 3213639)
theorem block13173n454eq : catRows 14157 (row 13 33 33 P) 454 13173 = block13173n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 13173 block13173n227 block13400n227 block13173n227eq block13400n227eq
def block12719n908 := block12719n454 + (block13173n454 <<< 6427278)
theorem block12719n908eq : catRows 14157 (row 13 33 33 P) 908 12719 = block12719n908 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 454 12719 block12719n454 block13173n454 block12719n454eq block13173n454eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13627n113 := eval% (catRows 14157 (row 13 33 33 P) 113 13627)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13627n113eq : catRows 14157 (row 13 33 33 P) 113 13627 = block13627n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13740n114 := eval% (catRows 14157 (row 13 33 33 P) 114 13740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13740n114eq : catRows 14157 (row 13 33 33 P) 114 13740 = block13740n114 := by decide +kernel
def block13627n227 := block13627n113 + (block13740n114 <<< 1599741)
theorem block13627n227eq : catRows 14157 (row 13 33 33 P) 227 13627 = block13627n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 13627 block13627n113 block13740n114 block13627n113eq block13740n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13854n113 := eval% (catRows 14157 (row 13 33 33 P) 113 13854)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13854n113eq : catRows 14157 (row 13 33 33 P) 113 13854 = block13854n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13967n114 := eval% (catRows 14157 (row 13 33 33 P) 114 13967)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13967n114eq : catRows 14157 (row 13 33 33 P) 114 13967 = block13967n114 := by decide +kernel
def block13854n227 := block13854n113 + (block13967n114 <<< 1599741)
theorem block13854n227eq : catRows 14157 (row 13 33 33 P) 227 13854 = block13854n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 13854 block13854n113 block13967n114 block13854n113eq block13967n114eq
def block13627n454 := block13627n227 + (block13854n227 <<< 3213639)
theorem block13627n454eq : catRows 14157 (row 13 33 33 P) 454 13627 = block13627n454 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 227 13627 block13627n227 block13854n227 block13627n227eq block13854n227eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14081n113 := eval% (catRows 14157 (row 13 33 33 P) 113 14081)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14081n113eq : catRows 14157 (row 13 33 33 P) 113 14081 = block14081n113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14194n114 := eval% (catRows 14157 (row 13 33 33 P) 114 14194)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14194n114eq : catRows 14157 (row 13 33 33 P) 114 14194 = block14194n114 := by decide +kernel
def block14081n227 := block14081n113 + (block14194n114 <<< 1599741)
theorem block14081n227eq : catRows 14157 (row 13 33 33 P) 227 14081 = block14081n227 :=
  PivotSteps.join 14157 (row 13 33 33 P) 113 114 14081 block14081n113 block14194n114 block14081n113eq block14194n114eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14308n114 := eval% (catRows 14157 (row 13 33 33 P) 114 14308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14308n114eq : catRows 14157 (row 13 33 33 P) 114 14308 = block14308n114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14422n114 := eval% (catRows 14157 (row 13 33 33 P) 114 14422)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14422n114eq : catRows 14157 (row 13 33 33 P) 114 14422 = block14422n114 := by decide +kernel
def block14308n228 := block14308n114 + (block14422n114 <<< 1613898)
theorem block14308n228eq : catRows 14157 (row 13 33 33 P) 228 14308 = block14308n228 :=
  PivotSteps.join 14157 (row 13 33 33 P) 114 114 14308 block14308n114 block14422n114 block14308n114eq block14422n114eq
def block14081n455 := block14081n227 + (block14308n228 <<< 3213639)
theorem block14081n455eq : catRows 14157 (row 13 33 33 P) 455 14081 = block14081n455 :=
  PivotSteps.join 14157 (row 13 33 33 P) 227 228 14081 block14081n227 block14308n228 block14081n227eq block14308n228eq
def block13627n909 := block13627n454 + (block14081n455 <<< 6427278)
theorem block13627n909eq : catRows 14157 (row 13 33 33 P) 909 13627 = block13627n909 :=
  PivotSteps.join 14157 (row 13 33 33 P) 454 455 13627 block13627n454 block14081n455 block13627n454eq block14081n455eq
def block12719n1817 := block12719n908 + (block13627n909 <<< 12854556)
theorem block12719n1817eq : catRows 14157 (row 13 33 33 P) 1817 12719 = block12719n1817 :=
  PivotSteps.join 14157 (row 13 33 33 P) 908 909 12719 block12719n908 block13627n909 block12719n908eq block13627n909eq
def block10902n3634 := block10902n1817 + (block12719n1817 <<< 25723269)
theorem block10902n3634eq : catRows 14157 (row 13 33 33 P) 3634 10902 = block10902n3634 :=
  PivotSteps.join 14157 (row 13 33 33 P) 1817 1817 10902 block10902n1817 block12719n1817 block10902n1817eq block12719n1817eq
def block7268n7268 := block7268n3634 + (block10902n3634 <<< 51446538)
theorem block7268n7268eq : catRows 14157 (row 13 33 33 P) 7268 7268 = block7268n7268 :=
  PivotSteps.join 14157 (row 13 33 33 P) 3634 3634 7268 block7268n3634 block10902n3634 block7268n3634eq block10902n3634eq
def block0n14536 := block0n7268 + (block7268n7268 <<< 102893076)
theorem block0n14536eq : catRows 14157 (row 13 33 33 P) 14536 0 = block0n14536 :=
  PivotSteps.join 14157 (row 13 33 33 P) 7268 7268 0 block0n7268 block7268n7268 block0n7268eq block7268n7268eq
def initialWord := block0n14536
theorem initialEq : catRows 14157 (row 13 33 33 P) 14536 0 = initialWord := block0n14536eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 14157 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 14157 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 14157 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 14157 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 14157 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 14157 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 14157 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 14157 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 14157 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 14157 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 14157 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 14157 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 14157 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 14157 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 14157 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 14157 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 14157 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 14157 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 14157 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 14157 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 14157 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 14157 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 14157 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 14157 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 14157 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 14157 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 14157 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 14157 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 14157 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 14157 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 14157 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 14157 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 14157 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 14157 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 14157 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 14157 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 14157 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 14157 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 14157 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 14157 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 14157 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 14157 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 14157 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 14157 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 14157 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 14157 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 14157 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 14157 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 14157 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 14157 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 14157 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 14157 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 14157 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 14157 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 14157 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 14157 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 14157 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 14157 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 14157 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 14157 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 14157 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 14157 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 14157 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 14157 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 14157 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 14157 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 14157 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 14157 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 14157 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 14157 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 14157 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 14157 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 14157 mask 10 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 14157 mask 10 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 14157 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 14157 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 14157 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 14157 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 14157 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 14157 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 14157 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 14157 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 14157 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 14157 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 14157 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 14157 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 14157 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 14157 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 14157 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 14157 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 14157 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 14157 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 14157 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 14157 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 14157 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 14157 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 14157 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 14157 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 14157 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 14157 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 14157 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 14157 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 14157 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 14157 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 14157 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 14157 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 14157 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 14157 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 14157 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 14157 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 14157 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 14157 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 14157 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 14157 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 14157 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 14157 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 14157 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 14157 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 14157 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 14157 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 14157 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 14157 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 14157 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 14157 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 14157 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 14157 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 14157 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 14157 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 14157 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 14157 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 14157 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 14157 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 14157 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 14157 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 14157 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 14157 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 14157 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 14157 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 14157 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 14157 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 14157 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 14157 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 14157 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 14157 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 14157 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 14157 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 14157 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 14157 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 14157 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 14157 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 14157 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 14157 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 14157 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 14157 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 14157 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 14157 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 14157 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 14157 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 14157 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 14157 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 14157 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 14157 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 14157 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 14157 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 14157 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 14157 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 14157 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 14157 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 14157 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 14157 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 14157 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 14157 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 14157 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 14157 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 14157 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 14157 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 14157 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 14157 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 14157 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 14157 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 14157 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 14157 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 14157 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 14157 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 14157 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 14157 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 14157 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 14157 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 14157 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 14157 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 14157 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 14157 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 14157 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 14157 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 14157 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 14157 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 14157 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 14157 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 14157 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 14157 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 14157 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 14157 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 14157 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 14157 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 14157 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 14157 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 14157 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 14157 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 14157 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 14157 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 14157 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 14157 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 14157 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 14157 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 14157 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 14157 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 14157 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 14157 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 14157 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 14157 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 14157 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 14157 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 14157 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 14157 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 14157 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 14157 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 14157 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 14157 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 14157 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 14157 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 14157 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 14157 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 14157 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 14157 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 14157 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 14157 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 14157 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 14157 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 14157 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 14157 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 14157 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 14157 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 14157 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 14157 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 14157 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 14157 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 14157 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 14157 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 14157 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 14157 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 14157 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 14157 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 14157 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 14157 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 14157 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 14157 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 14157 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 14157 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 14157 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 14157 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 14157 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 14157 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 14157 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 14157 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 14157 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 14157 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 14157 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 14157 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 14157 mask 11 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 14157 mask 11 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 14157 mask 11 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 14157 mask 11 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 14157 mask 11 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 14157 mask 11 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 14157 mask 11 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 14157 mask 11 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 14157 mask 11 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 14157 mask 11 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 14157 mask 11 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 14157 mask 11 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 14157 mask 11 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 14157 mask 11 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 14157 mask 11 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 14157 mask 11 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 14157 mask 11 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 14157 mask 11 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 14157 mask 11 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 14157 mask 11 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 14157 mask 11 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 14157 mask 11 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 14157 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 14157 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 14157 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 14157 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 14157 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 14157 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 14157 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 14157 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 14157 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 14157 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 14157 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 14157 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 14157 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 14157 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 14157 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 14157 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 14157 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 14157 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 14157 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 14157 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 14157 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 14157 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 14157 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 14157 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 14157 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 14157 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 14157 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 14157 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 14157 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 14157 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 14157 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 14157 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 14157 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 14157 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 14157 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 14157 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 14157 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 14157 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 14157 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 14157 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 14157 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 14157 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 14157 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 14157 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 14157 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 14157 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 14157 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 14157 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 14157 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 14157 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 14157 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 14157 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 14157 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 14157 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 14157 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 14157 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 14157 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 14157 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 14157 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 14157 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 14157 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 14157 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 14157 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 14157 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 14157 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 14157 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 14157 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 14157 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 14157 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 14157 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 14157 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 14157 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 14157 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 14157 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 14157 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 14157 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 14157 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 14157 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 14157 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 14157 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 14157 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 14157 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 14157 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 14157 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 14157 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 14157 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 14157 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 14157 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 14157 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 14157 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 14157 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 14157 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 14157 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 14157 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 14157 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 14157 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 14157 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 14157 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 14157 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 14157 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 14157 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 14157 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 14157 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 14157 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 14157 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 14157 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 14157 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 14157 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 14157 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 14157 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 14157 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 14157 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 14157 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 14157 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 14157 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 14157 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 14157 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 14157 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 14157 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 14157 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 14157 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 14157 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 14157 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 14157 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 14157 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 14157 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 14157 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 14157 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 14157 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 14157 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 14157 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 14157 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 14157 mask 12 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 14157 mask 12 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 14157 mask 12 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 14157 mask 12 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 14157 mask 12 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 14157 mask 12 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 14157 mask 12 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 14157 mask 12 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 14157 mask 12 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 14157 mask 12 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 14157 mask 12 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 14157 mask 12 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 14157 mask 12 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 14157 mask 12 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 14157 mask 12 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 14157 mask 12 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 14157 mask 12 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 14157 mask 12 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 14157 mask 12 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 14157 mask 12 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 14157 mask 12 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 14157 mask 12 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 14157 mask 12 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 14157 mask 12 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 14157 mask 12 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 14157 mask 12 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 14157 mask 12 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 14157 mask 12 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 14157 mask 12 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 14157 mask 12 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 14157 mask 12 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 14157 mask 12 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 14157 mask 12 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 14157 mask 12 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 14157 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 14157 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 14157 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 14157 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 14157 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 14157 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 14157 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 14157 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 14157 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 14157 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 14157 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 14157 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 14157 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 14157 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 14157 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 14157 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 14157 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 14157 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 14157 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 14157 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 14157 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 14157 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 14157 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 14157 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 14157 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 14157 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 14157 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 14157 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 14157 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 14157 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 14157 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 14157 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 14157 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 14157 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 14157 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 14157 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 14157 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 14157 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 14157 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 14157 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 14157 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 14157 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 14157 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 14157 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 14157 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 14157 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 14157 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 14157 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 14157 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 14157 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 14157 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 14157 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 14157 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 14157 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 14157 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 14157 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 14157 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 14157 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 14157 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 14157 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 14157 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 14157 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 14157 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 14157 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 14157 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 14157 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 14157 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 14157 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 14157 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 14157 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 14157 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 14157 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 14157 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 14157 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 14157 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 14157 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 14157 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 14157 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 14157 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 14157 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 14157 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 14157 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 14157 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 14157 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 14157 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 14157 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 14157 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 14157 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 14157 mask 13 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 14157 mask 13 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 14157 mask 13 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 14157 mask 13 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 14157 mask 13 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 14157 mask 13 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 14157 mask 13 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 14157 mask 13 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 14157 mask 13 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 14157 mask 13 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 14157 mask 13 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 14157 mask 13 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 14157 mask 13 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 14157 mask 13 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 14157 mask 13 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 14157 mask 13 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 14157 mask 13 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 14157 mask 13 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 14157 mask 13 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 14157 mask 13 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 14157 mask 13 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 14157 mask 13 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 14157 mask 13 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 14157 mask 13 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 14157 mask 13 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 14157 mask 13 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 14157 mask 13 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 14157 mask 13 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 14157 mask 13 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 14157 mask 13 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 14157 mask 13 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 14157 mask 13 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 14157 mask 13 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 14157 mask 13 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 14157 mask 13 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 14157 mask 13 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 14157 mask 13 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 14157 mask 13 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 14157 mask 13 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 14157 mask 13 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 14157 mask 13 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 14157 mask 13 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 14157 mask 13 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 14157 mask 13 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 14157 mask 14 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 14157 mask 14 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 14157 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 14157 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 14157 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 14157 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 14157 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 14157 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 14157 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 14157 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 14157 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 14157 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 14157 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 14157 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 14157 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 14157 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 14157 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 14157 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 14157 mask 14 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 14157 mask 14 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 14157 mask 14 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 14157 mask 14 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 14157 mask 14 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 14157 mask 14 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 14157 mask 14 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 14157 mask 14 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 14157 mask 14 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 14157 mask 14 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 14157 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 14157 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 14157 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 14157 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 14157 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 14157 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 14157 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 14157 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 14157 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 14157 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 14157 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 14157 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 14157 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 14157 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 14157 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 14157 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 14157 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 14157 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 14157 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 14157 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 14157 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 14157 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 14157 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 14157 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 14157 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 14157 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 14157 mask 14 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 14157 mask 14 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 14157 mask 14 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 14157 mask 14 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 14157 mask 14 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 14157 mask 14 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 14157 mask 14 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 14157 mask 14 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 14157 mask 14 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 14157 mask 14 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 14157 mask 14 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 14157 mask 14 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 14157 mask 14 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 14157 mask 14 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 14157 mask 14 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 14157 mask 14 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 14157 mask 14 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 14157 mask 14 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 14157 mask 14 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 14157 mask 14 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 14157 mask 14 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 14157 mask 14 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 14157 mask 14 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 14157 mask 14 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 14157 mask 14 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 14157 mask 14 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 14157 mask 14 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 14157 mask 14 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 14157 mask 14 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 14157 mask 14 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 14157 mask 14 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 14157 mask 14 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 14157 mask 14 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 14157 mask 14 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 14157 mask 14 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 14157 mask 14 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 14157 mask 14 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 14157 mask 14 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 14157 mask 14 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 14157 mask 14 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 14157 mask 14 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 14157 mask 14 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 14157 mask 14 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 14157 mask 14 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 14157 mask 14 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 14157 mask 14 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 14157 mask 14 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 14157 mask 14 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 14157 mask 14 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 14157 mask 14 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 14157 mask 14 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 14157 mask 14 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 14157 mask 15 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 14157 mask 15 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 14157 mask 15 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 14157 mask 15 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 14157 mask 15 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 14157 mask 15 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 14157 mask 15 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 14157 mask 15 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 14157 mask 15 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 14157 mask 15 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 14157 mask 15 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 14157 mask 15 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 14157 mask 15 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 14157 mask 15 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 14157 mask 15 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 14157 mask 15 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 14157 mask 15 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 14157 mask 15 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 14157 mask 15 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 14157 mask 15 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 14157 mask 15 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 14157 mask 15 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 14157 mask 15 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 14157 mask 15 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 14157 mask 15 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 14157 mask 15 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 14157 mask 15 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 14157 mask 15 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 14157 mask 15 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 14157 mask 15 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 14157 mask 15 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 14157 mask 15 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 14157 mask 15 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 14157 mask 15 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 14157 mask 15 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 14157 mask 15 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 14157 mask 15 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 14157 mask 15 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 14157 mask 15 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 14157 mask 15 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 14157 mask 15 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 14157 mask 15 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 14157 mask 15 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 14157 mask 15 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 14157 mask 15 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 14157 mask 15 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 14157 mask 15 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 14157 mask 15 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 14157 mask 15 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 14157 mask 15 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 14157 mask 15 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 14157 mask 15 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 14157 mask 15 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 14157 mask 15 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 14157 mask 15 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 14157 mask 15 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 14157 mask 15 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 14157 mask 15 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 14157 mask 15 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 14157 mask 15 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 14157 mask 15 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 14157 mask 15 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 14157 mask 15 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 14157 mask 15 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 14157 mask 15 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 14157 mask 15 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 14157 mask 15 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 14157 mask 15 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 14157 mask 15 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 14157 mask 15 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 14157 mask 15 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 14157 mask 15 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 14157 mask 15 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 14157 mask 15 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 14157 mask 15 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 14157 mask 15 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 14157 mask 15 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 14157 mask 15 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 14157 mask 15 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 14157 mask 15 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 14157 mask 15 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 14157 mask 15 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 14157 mask 15 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 14157 mask 15 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 14157 mask 15 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 14157 mask 15 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 14157 mask 16 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 14157 mask 16 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 14157 mask 16 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 14157 mask 16 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 14157 mask 16 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 14157 mask 16 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 14157 mask 16 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 14157 mask 16 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 14157 mask 16 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 14157 mask 16 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 14157 mask 16 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 14157 mask 16 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 14157 mask 16 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 14157 mask 16 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 14157 mask 16 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 14157 mask 16 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 14157 mask 16 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 14157 mask 16 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 14157 mask 16 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 14157 mask 16 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 14157 mask 16 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 14157 mask 16 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 14157 mask 16 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 14157 mask 16 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 14157 mask 16 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 14157 mask 16 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 14157 mask 16 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 14157 mask 16 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 14157 mask 16 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 14157 mask 16 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 14157 mask 16 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 14157 mask 16 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 14157 mask 16 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 14157 mask 16 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 14157 mask 16 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 14157 mask 16 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 14157 mask 16 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 14157 mask 16 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 14157 mask 16 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 14157 mask 16 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 14157 mask 16 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 14157 mask 16 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 14157 mask 16 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 14157 mask 16 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 14157 mask 16 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 14157 mask 16 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 14157 mask 16 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 14157 mask 16 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 14157 mask 16 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 14157 mask 16 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 14157 mask 16 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 14157 mask 16 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 14157 mask 16 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 14157 mask 16 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 14157 mask 16 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 14157 mask 16 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 14157 mask 16 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 14157 mask 16 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 14157 mask 16 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 14157 mask 16 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 14157 mask 16 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 14157 mask 16 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 14157 mask 16 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 14157 mask 16 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 14157 mask 16 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 14157 mask 16 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 14157 mask 16 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 14157 mask 16 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 14157 mask 16 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 14157 mask 16 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 14157 mask 16 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 14157 mask 16 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 14157 mask 17 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 14157 mask 17 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 14157 mask 17 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 14157 mask 17 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 14157 mask 17 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 14157 mask 17 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 14157 mask 17 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 14157 mask 17 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 14157 mask 17 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 14157 mask 17 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 14157 mask 17 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 14157 mask 17 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 14157 mask 17 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 14157 mask 17 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 14157 mask 17 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 14157 mask 17 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 14157 mask 17 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 14157 mask 17 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 14157 mask 17 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 14157 mask 17 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 14157 mask 17 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 14157 mask 17 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 14157 mask 17 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 14157 mask 17 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 14157 mask 17 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 14157 mask 17 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 14157 mask 17 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 14157 mask 17 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 14157 mask 17 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 14157 mask 17 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 14157 mask 17 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 14157 mask 17 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 14157 mask 17 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 14157 mask 17 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 14157 mask 17 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 14157 mask 17 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 14157 mask 17 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 14157 mask 17 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 14157 mask 17 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 14157 mask 17 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 14157 mask 17 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 14157 mask 17 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 14157 mask 17 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 14157 mask 17 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 14157 mask 17 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 14157 mask 17 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 14157 mask 17 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 14157 mask 17 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 14157 mask 17 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 14157 mask 17 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 14157 mask 17 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 14157 mask 17 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 14157 mask 17 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 14157 mask 17 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 14157 mask 17 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 14157 mask 17 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 14157 mask 17 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 14157 mask 17 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 14157 mask 17 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 14157 mask 17 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 14157 mask 18 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 14157 mask 18 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 14157 mask 18 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 14157 mask 18 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 14157 mask 18 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 14157 mask 18 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 14157 mask 18 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 14157 mask 18 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 14157 mask 18 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 14157 mask 18 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 14157 mask 18 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 14157 mask 18 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 14157 mask 18 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 14157 mask 18 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 14157 mask 18 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 14157 mask 18 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 14157 mask 18 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 14157 mask 18 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 14157 mask 18 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 14157 mask 18 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 14157 mask 18 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 14157 mask 18 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 14157 mask 18 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 14157 mask 18 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 14157 mask 18 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 14157 mask 18 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 14157 mask 18 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 14157 mask 18 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 14157 mask 18 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 14157 mask 18 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 14157 mask 18 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 14157 mask 18 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 14157 mask 18 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 14157 mask 18 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 14157 mask 18 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 14157 mask 18 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 14157 mask 18 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 14157 mask 18 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 14157 mask 18 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 14157 mask 18 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 14157 mask 18 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 14157 mask 18 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 14157 mask 18 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 14157 mask 18 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 14157 mask 18 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 14157 mask 18 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 14157 mask 18 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 14157 mask 18 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 14157 mask 18 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 14157 mask 18 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 14157 mask 19 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 14157 mask 19 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 14157 mask 19 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 14157 mask 19 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 14157 mask 19 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 14157 mask 19 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 14157 mask 19 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 14157 mask 19 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 14157 mask 19 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 14157 mask 19 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 14157 mask 19 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 14157 mask 19 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 14157 mask 19 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 14157 mask 19 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 14157 mask 19 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 14157 mask 19 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 14157 mask 19 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 14157 mask 19 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 14157 mask 19 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 14157 mask 19 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 14157 mask 19 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 14157 mask 19 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 14157 mask 19 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 14157 mask 19 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 14157 mask 19 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 14157 mask 19 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 14157 mask 19 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 14157 mask 19 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 14157 mask 19 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 14157 mask 19 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 14157 mask 19 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 14157 mask 19 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 14157 mask 19 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 14157 mask 19 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 14157 mask 19 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 14157 mask 19 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 14157 mask 19 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 14157 mask 19 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 14157 mask 19 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 14157 mask 19 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 14157 mask 19 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 14157 mask 19 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 14157 mask 19 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 14157 mask 19 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 14157 mask 20 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 14157 mask 20 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 14157 mask 20 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 14157 mask 20 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 14157 mask 20 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 14157 mask 20 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 14157 mask 20 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 14157 mask 20 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 14157 mask 20 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 14157 mask 20 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 14157 mask 20 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 14157 mask 20 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 14157 mask 20 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 14157 mask 20 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 14157 mask 20 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 14157 mask 20 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 14157 mask 20 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 14157 mask 20 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 14157 mask 20 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 14157 mask 20 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 14157 mask 20 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 14157 mask 20 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 14157 mask 20 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 14157 mask 20 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 14157 mask 20 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 14157 mask 20 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 14157 mask 20 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 14157 mask 20 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 14157 mask 20 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 14157 mask 20 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 14157 mask 20 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 14157 mask 20 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 14157 mask 20 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 14157 mask 20 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 14157 mask 20 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 14157 mask 20 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 14157 mask 21 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 14157 mask 21 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 14157 mask 21 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 14157 mask 21 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 14157 mask 21 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 14157 mask 21 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 14157 mask 21 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 14157 mask 21 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 14157 mask 21 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 14157 mask 21 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 14157 mask 21 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 14157 mask 21 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 14157 mask 21 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 14157 mask 21 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 14157 mask 21 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 14157 mask 21 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 14157 mask 21 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 14157 mask 21 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 14157 mask 21 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 14157 mask 21 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 14157 mask 21 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 14157 mask 21 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 14157 mask 21 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 14157 mask 21 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 14157 mask 21 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 14157 mask 21 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 14157 mask 21 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 14157 mask 21 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 14157 mask 21 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 14157 mask 21 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 14157 mask 21 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 14157 mask 21 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 14157 mask 22 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 14157 mask 22 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 14157 mask 22 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 14157 mask 22 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 14157 mask 22 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 14157 mask 22 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 14157 mask 22 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 14157 mask 22 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 14157 mask 22 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 14157 mask 22 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 14157 mask 22 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 14157 mask 22 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 14157 mask 22 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 14157 mask 22 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 14157 mask 22 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 14157 mask 22 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 14157 mask 22 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 14157 mask 22 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 14157 mask 22 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 14157 mask 22 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 14157 mask 22 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 14157 mask 22 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 14157 mask 22 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 14157 mask 22 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 14157 mask 22 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 14157 mask 22 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 14157 mask 22 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 14157 mask 22 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 14157 mask 23 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 14157 mask 23 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 14157 mask 23 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 14157 mask 23 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 14157 mask 23 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 14157 mask 23 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 14157 mask 23 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 14157 mask 23 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 14157 mask 23 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 14157 mask 23 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 14157 mask 23 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 14157 mask 23 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 14157 mask 23 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 14157 mask 23 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 14157 mask 23 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 14157 mask 23 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 14157 mask 23 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 14157 mask 23 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 14157 mask 23 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 14157 mask 23 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 14157 mask 23 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 14157 mask 23 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 14157 mask 23 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 14157 mask 23 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 14157 mask 23 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 14157 mask 23 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 14157 mask 24 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 14157 mask 24 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 14157 mask 24 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 14157 mask 24 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 14157 mask 24 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 14157 mask 24 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 14157 mask 24 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 14157 mask 24 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 14157 mask 24 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 14157 mask 24 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 14157 mask 24 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 14157 mask 24 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 14157 mask 24 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 14157 mask 24 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 14157 mask 24 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 14157 mask 24 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 14157 mask 24 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 14157 mask 24 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 14157 mask 24 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 14157 mask 24 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 14157 mask 24 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 14157 mask 24 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 14157 mask 25 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 14157 mask 25 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 14157 mask 25 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 14157 mask 25 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 14157 mask 25 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 14157 mask 25 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 14157 mask 25 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 14157 mask 25 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 14157 mask 25 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 14157 mask 25 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 14157 mask 25 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 14157 mask 25 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 14157 mask 25 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 14157 mask 25 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 14157 mask 25 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 14157 mask 25 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 14157 mask 25 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 14157 mask 25 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 14157 mask 26 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 14157 mask 26 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 14157 mask 26 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 14157 mask 26 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 14157 mask 26 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 14157 mask 26 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 14157 mask 26 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 14157 mask 26 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 14157 mask 26 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 14157 mask 26 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 14157 mask 26 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 14157 mask 26 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 14157 mask 26 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 14157 mask 26 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 14157 mask 26 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 14157 mask 26 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 14157 mask 26 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 14157 mask 26 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 14157 mask 27 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 14157 mask 27 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 14157 mask 27 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 14157 mask 27 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 14157 mask 27 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 14157 mask 27 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 14157 mask 27 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 14157 mask 27 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 14157 mask 27 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 14157 mask 27 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 14157 mask 27 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 14157 mask 27 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 14157 mask 27 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 14157 mask 27 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 14157 mask 28 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 14157 mask 28 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 14157 mask 28 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 14157 mask 28 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 14157 mask 28 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 14157 mask 28 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 14157 mask 28 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 14157 mask 28 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 14157 mask 28 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 14157 mask 28 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 14157 mask 28 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 14157 mask 28 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 14157 mask 28 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 14157 mask 28 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 14157 mask 29 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 14157 mask 29 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 14157 mask 29 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 14157 mask 29 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 14157 mask 29 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 14157 mask 29 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 14157 mask 29 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 14157 mask 29 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 14157 mask 29 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 14157 mask 29 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 14157 mask 29 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 14157 mask 29 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 14157 mask 30 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 14157 mask 30 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 14157 mask 30 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 14157 mask 30 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 14157 mask 30 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 14157 mask 30 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 14157 mask 30 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 14157 mask 30 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 14157 mask 30 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 14157 mask 30 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 14157 mask 30 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 14157 mask 30 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 14157 mask 31 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 14157 mask 31 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 14157 mask 31 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 14157 mask 31 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 14157 mask 31 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 14157 mask 31 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 14157 mask 31 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 14157 mask 31 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 14157 mask 31 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 14157 mask 31 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 14157 mask 32 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 14157 mask 32 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 14157 mask 32 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 14157 mask 32 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 14157 mask 32 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 14157 mask 32 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 14157 mask 32 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 14157 mask 32 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 14157 mask 32 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 14157 mask 32 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 14157 mask 33 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 14157 mask 33 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 14157 mask 33 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 14157 mask 33 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 14157 mask 33 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 14157 mask 33 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 14157 mask 33 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 14157 mask 33 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 14157 mask 34 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 14157 mask 34 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 14157 mask 34 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 14157 mask 34 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 14157 mask 34 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 14157 mask 34 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 14157 mask 34 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 14157 mask 34 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 14157 mask 35 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 14157 mask 35 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 14157 mask 35 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 14157 mask 35 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 14157 mask 35 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 14157 mask 35 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 14157 mask 36 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 14157 mask 36 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 14157 mask 36 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 14157 mask 36 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 14157 mask 36 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 14157 mask 36 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 14157 mask 36 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 14157 mask 36 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 14157 mask 37 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 14157 mask 37 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 14157 mask 37 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 14157 mask 37 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 14157 mask 37 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 14157 mask 37 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 14157 mask 38 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 14157 mask 38 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 14157 mask 38 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 14157 mask 38 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z650 : State := eval% ((advance 14157 mask 39 z649).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step649 : advance 14157 mask 39 z649 = some z650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z651 : State := eval% ((advance 14157 mask 39 z650).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step650 : advance 14157 mask 39 z650 = some z651 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z652 : State := eval% ((advance 14157 mask 39 z651).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step651 : advance 14157 mask 39 z651 = some z652 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z653 : State := eval% ((advance 14157 mask 40 z652).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step652 : advance 14157 mask 40 z652 = some z653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z654 : State := eval% ((advance 14157 mask 40 z653).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step653 : advance 14157 mask 40 z653 = some z654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z655 : State := eval% ((advance 14157 mask 41 z654).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step654 : advance 14157 mask 41 z654 = some z655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z656 : State := eval% ((advance 14157 mask 41 z655).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step655 : advance 14157 mask 41 z655 = some z656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 : State := eval% ((advance 14157 mask 41 z656).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step656 : advance 14157 mask 41 z656 = some z657 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z658 : State := eval% ((advance 14157 mask 42 z657).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step657 : advance 14157 mask 42 z657 = some z658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z659 : State := eval% ((advance 14157 mask 42 z658).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step658 : advance 14157 mask 42 z658 = some z659 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z660 : State := eval% ((advance 14157 mask 43 z659).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step659 : advance 14157 mask 43 z659 = some z660 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z661 : State := eval% ((advance 14157 mask 43 z660).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step660 : advance 14157 mask 43 z660 = some z661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z662 : State := eval% ((advance 14157 mask 44 z661).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step661 : advance 14157 mask 44 z661 = some z662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 : State := eval% ((advance 14157 mask 45 z662).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step662 : advance 14157 mask 45 z662 = some z663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z664 : State := eval% ((advance 14157 mask 45 z663).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step663 : advance 14157 mask 45 z663 = some z664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z665 : State := eval% ((advance 14157 mask 46 z664).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step664 : advance 14157 mask 46 z664 = some z665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z666 : State := eval% ((advance 14157 mask 46 z665).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step665 : advance 14157 mask 46 z665 = some z666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z667 : State := eval% ((advance 14157 mask 47 z666).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step666 : advance 14157 mask 47 z666 = some z667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z668 : State := eval% ((advance 14157 mask 48 z667).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step667 : advance 14157 mask 48 z667 = some z668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z669 : State := eval% ((advance 14157 mask 48 z668).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step668 : advance 14157 mask 48 z668 = some z669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 : State := eval% ((advance 14157 mask 49 z669).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step669 : advance 14157 mask 49 z669 = some z670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z671 : State := eval% ((advance 14157 mask 50 z670).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step670 : advance 14157 mask 50 z670 = some z671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z672 : State := eval% ((advance 14157 mask 51 z671).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step671 : advance 14157 mask 51 z671 = some z672 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z673 : State := eval% ((advance 14157 mask 52 z672).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step672 : advance 14157 mask 52 z672 = some z673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z674 : State := eval% ((advance 14157 mask 53 z673).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step673 : advance 14157 mask 53 z673 = some z674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z675 : State := eval% ((advance 14157 mask 54 z674).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step674 : advance 14157 mask 54 z674 = some z675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z676 : State := eval% ((advance 14157 mask 55 z675).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step675 : advance 14157 mask 55 z675 = some z676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z677 : State := eval% ((advance 14157 mask 56 z676).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step676 : advance 14157 mask 56 z676 = some z677 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z678 : State := eval% ((advance 14157 mask 57 z677).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step677 : advance 14157 mask 57 z677 = some z678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z679 : State := eval% ((advance 14157 mask 58 z678).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step678 : advance 14157 mask 58 z678 = some z679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z680 : State := eval% ((advance 14157 mask 59 z679).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step679 : advance 14157 mask 59 z679 = some z680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z681 : State := eval% ((advance 14157 mask 61 z680).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step680 : advance 14157 mask 61 z680 = some z681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 : State := eval% ((advance 14157 mask 62 z681).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step681 : advance 14157 mask 62 z681 = some z682 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z683 : State := eval% ((advance 14157 mask 64 z682).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step682 : advance 14157 mask 64 z682 = some z683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z684 : State := eval% ((advance 14157 mask 66 z683).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step683 : advance 14157 mask 66 z683 = some z684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z685 : State := eval% ((advance 14157 mask 68 z684).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step684 : advance 14157 mask 68 z684 = some z685 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z686 : State := eval% ((advance 14157 mask 70 z685).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step685 : advance 14157 mask 70 z685 = some z686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z687 : State := eval% ((advance 14157 mask 72 z686).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step686 : advance 14157 mask 72 z686 = some z687 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z688 : State := eval% ((advance 14157 mask 75 z687).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step687 : advance 14157 mask 75 z687 = some z688 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z689 : State := eval% ((advance 14157 mask 77 z688).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step688 : advance 14157 mask 77 z688 = some z689 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z690 : State := eval% ((advance 14157 mask 81 z689).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step689 : advance 14157 mask 81 z689 = some z690 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z691 : State := eval% ((advance 14157 mask 84 z690).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step690 : advance 14157 mask 84 z690 = some z691 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z692 : State := eval% ((advance 14157 mask 88 z691).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step691 : advance 14157 mask 88 z691 = some z692 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z693 : State := eval% ((advance 14157 mask 93 z692).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step692 : advance 14157 mask 93 z692 = some z693 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z694 : State := eval% ((advance 14157 mask 98 z693).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step693 : advance 14157 mask 98 z693 = some z694 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z695 : State := eval% ((advance 14157 mask 105 z694).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step694 : advance 14157 mask 105 z694 = some z695 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z696 : State := eval% ((advance 14157 mask 113 z695).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step695 : advance 14157 mask 113 z695 = some z696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z697 : State := eval% ((advance 14157 mask 123 z696).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step696 : advance 14157 mask 123 z696 = some z697 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z698 : State := eval% ((advance 14157 mask 136 z697).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step697 : advance 14157 mask 136 z697 = some z698 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z699 : State := eval% ((advance 14157 mask 155 z698).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step698 : advance 14157 mask 155 z698 = some z699 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z700 : State := eval% ((advance 14157 mask 184 z699).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step699 : advance 14157 mask 184 z699 = some z700 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z701 : State := eval% ((advance 14157 mask 235 z700).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step700 : advance 14157 mask 235 z700 = some z701 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z702 : State := eval% ((advance 14157 mask 364 z701).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step701 : advance 14157 mask 364 z701 = some z702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z703 : State := eval% ((advance 14157 mask 62 z702).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step702 : advance 14157 mask 62 z702 = some z703 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 14157 mask 1 z703 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 33 33 184 P 14527 ops=true :=
  PivotSteps.verify_of_pass 13 33 33 184 P 14527 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 14157 mask 10 14517 z0 z1 step0 (PivotSteps.append 14157 mask 10 14507 z1 z2 step1 (PivotSteps.append 14157 mask 10 14497 z2 z3 step2 (PivotSteps.append 14157 mask 10 14487 z3 z4 step3 (PivotSteps.append 14157 mask 10 14477 z4 z5 step4 (PivotSteps.append 14157 mask 10 14467 z5 z6 step5 (PivotSteps.append 14157 mask 10 14457 z6 z7 step6 (PivotSteps.append 14157 mask 10 14447 z7 z8 step7 (PivotSteps.append 14157 mask 10 14437 z8 z9 step8 (PivotSteps.append 14157 mask 10 14427 z9 z10 step9 (PivotSteps.append 14157 mask 10 14417 z10 z11 step10 (PivotSteps.append 14157 mask 10 14407 z11 z12 step11 (PivotSteps.append 14157 mask 10 14397 z12 z13 step12 (PivotSteps.append 14157 mask 10 14387 z13 z14 step13 (PivotSteps.append 14157 mask 10 14377 z14 z15 step14 (PivotSteps.append 14157 mask 10 14367 z15 z16 step15 (PivotSteps.append 14157 mask 10 14357 z16 z17 step16 (PivotSteps.append 14157 mask 10 14347 z17 z18 step17 (PivotSteps.append 14157 mask 10 14337 z18 z19 step18 (PivotSteps.append 14157 mask 10 14327 z19 z20 step19 (PivotSteps.append 14157 mask 10 14317 z20 z21 step20 (PivotSteps.append 14157 mask 10 14307 z21 z22 step21 (PivotSteps.append 14157 mask 10 14297 z22 z23 step22 (PivotSteps.append 14157 mask 10 14287 z23 z24 step23 (PivotSteps.append 14157 mask 10 14277 z24 z25 step24 (PivotSteps.append 14157 mask 10 14267 z25 z26 step25 (PivotSteps.append 14157 mask 10 14257 z26 z27 step26 (PivotSteps.append 14157 mask 10 14247 z27 z28 step27 (PivotSteps.append 14157 mask 10 14237 z28 z29 step28 (PivotSteps.append 14157 mask 10 14227 z29 z30 step29 (PivotSteps.append 14157 mask 10 14217 z30 z31 step30 (PivotSteps.append 14157 mask 10 14207 z31 z32 step31 (PivotSteps.append 14157 mask 10 14197 z32 z33 step32 (PivotSteps.append 14157 mask 10 14187 z33 z34 step33 (PivotSteps.append 14157 mask 10 14177 z34 z35 step34 (PivotSteps.append 14157 mask 10 14167 z35 z36 step35 (PivotSteps.append 14157 mask 10 14157 z36 z37 step36 (PivotSteps.append 14157 mask 11 14146 z37 z38 step37 (PivotSteps.append 14157 mask 11 14135 z38 z39 step38 (PivotSteps.append 14157 mask 11 14124 z39 z40 step39 (PivotSteps.append 14157 mask 11 14113 z40 z41 step40 (PivotSteps.append 14157 mask 11 14102 z41 z42 step41 (PivotSteps.append 14157 mask 11 14091 z42 z43 step42 (PivotSteps.append 14157 mask 11 14080 z43 z44 step43 (PivotSteps.append 14157 mask 11 14069 z44 z45 step44 (PivotSteps.append 14157 mask 11 14058 z45 z46 step45 (PivotSteps.append 14157 mask 11 14047 z46 z47 step46 (PivotSteps.append 14157 mask 11 14036 z47 z48 step47 (PivotSteps.append 14157 mask 11 14025 z48 z49 step48 (PivotSteps.append 14157 mask 11 14014 z49 z50 step49 (PivotSteps.append 14157 mask 11 14003 z50 z51 step50 (PivotSteps.append 14157 mask 11 13992 z51 z52 step51 (PivotSteps.append 14157 mask 11 13981 z52 z53 step52 (PivotSteps.append 14157 mask 11 13970 z53 z54 step53 (PivotSteps.append 14157 mask 11 13959 z54 z55 step54 (PivotSteps.append 14157 mask 11 13948 z55 z56 step55 (PivotSteps.append 14157 mask 11 13937 z56 z57 step56 (PivotSteps.append 14157 mask 11 13926 z57 z58 step57 (PivotSteps.append 14157 mask 11 13915 z58 z59 step58 (PivotSteps.append 14157 mask 11 13904 z59 z60 step59 (PivotSteps.append 14157 mask 11 13893 z60 z61 step60 (PivotSteps.append 14157 mask 11 13882 z61 z62 step61 (PivotSteps.append 14157 mask 11 13871 z62 z63 step62 (PivotSteps.append 14157 mask 11 13860 z63 z64 step63 (PivotSteps.append 14157 mask 11 13849 z64 z65 step64 (PivotSteps.append 14157 mask 11 13838 z65 z66 step65 (PivotSteps.append 14157 mask 11 13827 z66 z67 step66 (PivotSteps.append 14157 mask 11 13816 z67 z68 step67 (PivotSteps.append 14157 mask 11 13805 z68 z69 step68 (PivotSteps.append 14157 mask 11 13794 z69 z70 step69 (PivotSteps.append 14157 mask 11 13783 z70 z71 step70 (PivotSteps.append 14157 mask 11 13772 z71 z72 step71 (PivotSteps.append 14157 mask 11 13761 z72 z73 step72 (PivotSteps.append 14157 mask 11 13750 z73 z74 step73 (PivotSteps.append 14157 mask 11 13739 z74 z75 step74 (PivotSteps.append 14157 mask 11 13728 z75 z76 step75 (PivotSteps.append 14157 mask 11 13717 z76 z77 step76 (PivotSteps.append 14157 mask 11 13706 z77 z78 step77 (PivotSteps.append 14157 mask 11 13695 z78 z79 step78 (PivotSteps.append 14157 mask 11 13684 z79 z80 step79 (PivotSteps.append 14157 mask 11 13673 z80 z81 step80 (PivotSteps.append 14157 mask 11 13662 z81 z82 step81 (PivotSteps.append 14157 mask 11 13651 z82 z83 step82 (PivotSteps.append 14157 mask 11 13640 z83 z84 step83 (PivotSteps.append 14157 mask 11 13629 z84 z85 step84 (PivotSteps.append 14157 mask 11 13618 z85 z86 step85 (PivotSteps.append 14157 mask 11 13607 z86 z87 step86 (PivotSteps.append 14157 mask 11 13596 z87 z88 step87 (PivotSteps.append 14157 mask 11 13585 z88 z89 step88 (PivotSteps.append 14157 mask 11 13574 z89 z90 step89 (PivotSteps.append 14157 mask 11 13563 z90 z91 step90 (PivotSteps.append 14157 mask 11 13552 z91 z92 step91 (PivotSteps.append 14157 mask 11 13541 z92 z93 step92 (PivotSteps.append 14157 mask 11 13530 z93 z94 step93 (PivotSteps.append 14157 mask 11 13519 z94 z95 step94 (PivotSteps.append 14157 mask 11 13508 z95 z96 step95 (PivotSteps.append 14157 mask 11 13497 z96 z97 step96 (PivotSteps.append 14157 mask 11 13486 z97 z98 step97 (PivotSteps.append 14157 mask 11 13475 z98 z99 step98 (PivotSteps.append 14157 mask 11 13464 z99 z100 step99 (PivotSteps.append 14157 mask 11 13453 z100 z101 step100 (PivotSteps.append 14157 mask 11 13442 z101 z102 step101 (PivotSteps.append 14157 mask 11 13431 z102 z103 step102 (PivotSteps.append 14157 mask 11 13420 z103 z104 step103 (PivotSteps.append 14157 mask 11 13409 z104 z105 step104 (PivotSteps.append 14157 mask 11 13398 z105 z106 step105 (PivotSteps.append 14157 mask 11 13387 z106 z107 step106 (PivotSteps.append 14157 mask 11 13376 z107 z108 step107 (PivotSteps.append 14157 mask 11 13365 z108 z109 step108 (PivotSteps.append 14157 mask 11 13354 z109 z110 step109 (PivotSteps.append 14157 mask 11 13343 z110 z111 step110 (PivotSteps.append 14157 mask 11 13332 z111 z112 step111 (PivotSteps.append 14157 mask 11 13321 z112 z113 step112 (PivotSteps.append 14157 mask 11 13310 z113 z114 step113 (PivotSteps.append 14157 mask 11 13299 z114 z115 step114 (PivotSteps.append 14157 mask 11 13288 z115 z116 step115 (PivotSteps.append 14157 mask 11 13277 z116 z117 step116 (PivotSteps.append 14157 mask 11 13266 z117 z118 step117 (PivotSteps.append 14157 mask 11 13255 z118 z119 step118 (PivotSteps.append 14157 mask 11 13244 z119 z120 step119 (PivotSteps.append 14157 mask 11 13233 z120 z121 step120 (PivotSteps.append 14157 mask 11 13222 z121 z122 step121 (PivotSteps.append 14157 mask 11 13211 z122 z123 step122 (PivotSteps.append 14157 mask 11 13200 z123 z124 step123 (PivotSteps.append 14157 mask 11 13189 z124 z125 step124 (PivotSteps.append 14157 mask 11 13178 z125 z126 step125 (PivotSteps.append 14157 mask 11 13167 z126 z127 step126 (PivotSteps.append 14157 mask 11 13156 z127 z128 step127 (PivotSteps.append 14157 mask 11 13145 z128 z129 step128 (PivotSteps.append 14157 mask 11 13134 z129 z130 step129 (PivotSteps.append 14157 mask 11 13123 z130 z131 step130 (PivotSteps.append 14157 mask 11 13112 z131 z132 step131 (PivotSteps.append 14157 mask 11 13101 z132 z133 step132 (PivotSteps.append 14157 mask 11 13090 z133 z134 step133 (PivotSteps.append 14157 mask 11 13079 z134 z135 step134 (PivotSteps.append 14157 mask 11 13068 z135 z136 step135 (PivotSteps.append 14157 mask 11 13057 z136 z137 step136 (PivotSteps.append 14157 mask 11 13046 z137 z138 step137 (PivotSteps.append 14157 mask 11 13035 z138 z139 step138 (PivotSteps.append 14157 mask 11 13024 z139 z140 step139 (PivotSteps.append 14157 mask 11 13013 z140 z141 step140 (PivotSteps.append 14157 mask 11 13002 z141 z142 step141 (PivotSteps.append 14157 mask 11 12991 z142 z143 step142 (PivotSteps.append 14157 mask 11 12980 z143 z144 step143 (PivotSteps.append 14157 mask 11 12969 z144 z145 step144 (PivotSteps.append 14157 mask 12 12957 z145 z146 step145 (PivotSteps.append 14157 mask 12 12945 z146 z147 step146 (PivotSteps.append 14157 mask 12 12933 z147 z148 step147 (PivotSteps.append 14157 mask 12 12921 z148 z149 step148 (PivotSteps.append 14157 mask 12 12909 z149 z150 step149 (PivotSteps.append 14157 mask 12 12897 z150 z151 step150 (PivotSteps.append 14157 mask 12 12885 z151 z152 step151 (PivotSteps.append 14157 mask 12 12873 z152 z153 step152 (PivotSteps.append 14157 mask 12 12861 z153 z154 step153 (PivotSteps.append 14157 mask 12 12849 z154 z155 step154 (PivotSteps.append 14157 mask 12 12837 z155 z156 step155 (PivotSteps.append 14157 mask 12 12825 z156 z157 step156 (PivotSteps.append 14157 mask 12 12813 z157 z158 step157 (PivotSteps.append 14157 mask 12 12801 z158 z159 step158 (PivotSteps.append 14157 mask 12 12789 z159 z160 step159 (PivotSteps.append 14157 mask 12 12777 z160 z161 step160 (PivotSteps.append 14157 mask 12 12765 z161 z162 step161 (PivotSteps.append 14157 mask 12 12753 z162 z163 step162 (PivotSteps.append 14157 mask 12 12741 z163 z164 step163 (PivotSteps.append 14157 mask 12 12729 z164 z165 step164 (PivotSteps.append 14157 mask 12 12717 z165 z166 step165 (PivotSteps.append 14157 mask 12 12705 z166 z167 step166 (PivotSteps.append 14157 mask 12 12693 z167 z168 step167 (PivotSteps.append 14157 mask 12 12681 z168 z169 step168 (PivotSteps.append 14157 mask 12 12669 z169 z170 step169 (PivotSteps.append 14157 mask 12 12657 z170 z171 step170 (PivotSteps.append 14157 mask 12 12645 z171 z172 step171 (PivotSteps.append 14157 mask 12 12633 z172 z173 step172 (PivotSteps.append 14157 mask 12 12621 z173 z174 step173 (PivotSteps.append 14157 mask 12 12609 z174 z175 step174 (PivotSteps.append 14157 mask 12 12597 z175 z176 step175 (PivotSteps.append 14157 mask 12 12585 z176 z177 step176 (PivotSteps.append 14157 mask 12 12573 z177 z178 step177 (PivotSteps.append 14157 mask 12 12561 z178 z179 step178 (PivotSteps.append 14157 mask 12 12549 z179 z180 step179 (PivotSteps.append 14157 mask 12 12537 z180 z181 step180 (PivotSteps.append 14157 mask 12 12525 z181 z182 step181 (PivotSteps.append 14157 mask 12 12513 z182 z183 step182 (PivotSteps.append 14157 mask 12 12501 z183 z184 step183 (PivotSteps.append 14157 mask 12 12489 z184 z185 step184 (PivotSteps.append 14157 mask 12 12477 z185 z186 step185 (PivotSteps.append 14157 mask 12 12465 z186 z187 step186 (PivotSteps.append 14157 mask 12 12453 z187 z188 step187 (PivotSteps.append 14157 mask 12 12441 z188 z189 step188 (PivotSteps.append 14157 mask 12 12429 z189 z190 step189 (PivotSteps.append 14157 mask 12 12417 z190 z191 step190 (PivotSteps.append 14157 mask 12 12405 z191 z192 step191 (PivotSteps.append 14157 mask 12 12393 z192 z193 step192 (PivotSteps.append 14157 mask 12 12381 z193 z194 step193 (PivotSteps.append 14157 mask 12 12369 z194 z195 step194 (PivotSteps.append 14157 mask 12 12357 z195 z196 step195 (PivotSteps.append 14157 mask 12 12345 z196 z197 step196 (PivotSteps.append 14157 mask 12 12333 z197 z198 step197 (PivotSteps.append 14157 mask 12 12321 z198 z199 step198 (PivotSteps.append 14157 mask 12 12309 z199 z200 step199 (PivotSteps.append 14157 mask 12 12297 z200 z201 step200 (PivotSteps.append 14157 mask 12 12285 z201 z202 step201 (PivotSteps.append 14157 mask 12 12273 z202 z203 step202 (PivotSteps.append 14157 mask 12 12261 z203 z204 step203 (PivotSteps.append 14157 mask 12 12249 z204 z205 step204 (PivotSteps.append 14157 mask 12 12237 z205 z206 step205 (PivotSteps.append 14157 mask 12 12225 z206 z207 step206 (PivotSteps.append 14157 mask 12 12213 z207 z208 step207 (PivotSteps.append 14157 mask 12 12201 z208 z209 step208 (PivotSteps.append 14157 mask 12 12189 z209 z210 step209 (PivotSteps.append 14157 mask 12 12177 z210 z211 step210 (PivotSteps.append 14157 mask 12 12165 z211 z212 step211 (PivotSteps.append 14157 mask 12 12153 z212 z213 step212 (PivotSteps.append 14157 mask 12 12141 z213 z214 step213 (PivotSteps.append 14157 mask 12 12129 z214 z215 step214 (PivotSteps.append 14157 mask 12 12117 z215 z216 step215 (PivotSteps.append 14157 mask 12 12105 z216 z217 step216 (PivotSteps.append 14157 mask 12 12093 z217 z218 step217 (PivotSteps.append 14157 mask 12 12081 z218 z219 step218 (PivotSteps.append 14157 mask 12 12069 z219 z220 step219 (PivotSteps.append 14157 mask 12 12057 z220 z221 step220 (PivotSteps.append 14157 mask 12 12045 z221 z222 step221 (PivotSteps.append 14157 mask 12 12033 z222 z223 step222 (PivotSteps.append 14157 mask 12 12021 z223 z224 step223 (PivotSteps.append 14157 mask 12 12009 z224 z225 step224 (PivotSteps.append 14157 mask 12 11997 z225 z226 step225 (PivotSteps.append 14157 mask 12 11985 z226 z227 step226 (PivotSteps.append 14157 mask 12 11973 z227 z228 step227 (PivotSteps.append 14157 mask 13 11960 z228 z229 step228 (PivotSteps.append 14157 mask 13 11947 z229 z230 step229 (PivotSteps.append 14157 mask 13 11934 z230 z231 step230 (PivotSteps.append 14157 mask 13 11921 z231 z232 step231 (PivotSteps.append 14157 mask 13 11908 z232 z233 step232 (PivotSteps.append 14157 mask 13 11895 z233 z234 step233 (PivotSteps.append 14157 mask 13 11882 z234 z235 step234 (PivotSteps.append 14157 mask 13 11869 z235 z236 step235 (PivotSteps.append 14157 mask 13 11856 z236 z237 step236 (PivotSteps.append 14157 mask 13 11843 z237 z238 step237 (PivotSteps.append 14157 mask 13 11830 z238 z239 step238 (PivotSteps.append 14157 mask 13 11817 z239 z240 step239 (PivotSteps.append 14157 mask 13 11804 z240 z241 step240 (PivotSteps.append 14157 mask 13 11791 z241 z242 step241 (PivotSteps.append 14157 mask 13 11778 z242 z243 step242 (PivotSteps.append 14157 mask 13 11765 z243 z244 step243 (PivotSteps.append 14157 mask 13 11752 z244 z245 step244 (PivotSteps.append 14157 mask 13 11739 z245 z246 step245 (PivotSteps.append 14157 mask 13 11726 z246 z247 step246 (PivotSteps.append 14157 mask 13 11713 z247 z248 step247 (PivotSteps.append 14157 mask 13 11700 z248 z249 step248 (PivotSteps.append 14157 mask 13 11687 z249 z250 step249 (PivotSteps.append 14157 mask 13 11674 z250 z251 step250 (PivotSteps.append 14157 mask 13 11661 z251 z252 step251 (PivotSteps.append 14157 mask 13 11648 z252 z253 step252 (PivotSteps.append 14157 mask 13 11635 z253 z254 step253 (PivotSteps.append 14157 mask 13 11622 z254 z255 step254 (PivotSteps.append 14157 mask 13 11609 z255 z256 step255 (PivotSteps.append 14157 mask 13 11596 z256 z257 step256 (PivotSteps.append 14157 mask 13 11583 z257 z258 step257 (PivotSteps.append 14157 mask 13 11570 z258 z259 step258 (PivotSteps.append 14157 mask 13 11557 z259 z260 step259 (PivotSteps.append 14157 mask 13 11544 z260 z261 step260 (PivotSteps.append 14157 mask 13 11531 z261 z262 step261 (PivotSteps.append 14157 mask 13 11518 z262 z263 step262 (PivotSteps.append 14157 mask 13 11505 z263 z264 step263 (PivotSteps.append 14157 mask 13 11492 z264 z265 step264 (PivotSteps.append 14157 mask 13 11479 z265 z266 step265 (PivotSteps.append 14157 mask 13 11466 z266 z267 step266 (PivotSteps.append 14157 mask 13 11453 z267 z268 step267 (PivotSteps.append 14157 mask 13 11440 z268 z269 step268 (PivotSteps.append 14157 mask 13 11427 z269 z270 step269 (PivotSteps.append 14157 mask 13 11414 z270 z271 step270 (PivotSteps.append 14157 mask 13 11401 z271 z272 step271 (PivotSteps.append 14157 mask 13 11388 z272 z273 step272 (PivotSteps.append 14157 mask 13 11375 z273 z274 step273 (PivotSteps.append 14157 mask 13 11362 z274 z275 step274 (PivotSteps.append 14157 mask 13 11349 z275 z276 step275 (PivotSteps.append 14157 mask 13 11336 z276 z277 step276 (PivotSteps.append 14157 mask 13 11323 z277 z278 step277 (PivotSteps.append 14157 mask 13 11310 z278 z279 step278 (PivotSteps.append 14157 mask 13 11297 z279 z280 step279 (PivotSteps.append 14157 mask 13 11284 z280 z281 step280 (PivotSteps.append 14157 mask 13 11271 z281 z282 step281 (PivotSteps.append 14157 mask 13 11258 z282 z283 step282 (PivotSteps.append 14157 mask 13 11245 z283 z284 step283 (PivotSteps.append 14157 mask 13 11232 z284 z285 step284 (PivotSteps.append 14157 mask 13 11219 z285 z286 step285 (PivotSteps.append 14157 mask 13 11206 z286 z287 step286 (PivotSteps.append 14157 mask 13 11193 z287 z288 step287 (PivotSteps.append 14157 mask 13 11180 z288 z289 step288 (PivotSteps.append 14157 mask 13 11167 z289 z290 step289 (PivotSteps.append 14157 mask 13 11154 z290 z291 step290 (PivotSteps.append 14157 mask 13 11141 z291 z292 step291 (PivotSteps.append 14157 mask 13 11128 z292 z293 step292 (PivotSteps.append 14157 mask 13 11115 z293 z294 step293 (PivotSteps.append 14157 mask 14 11101 z294 z295 step294 (PivotSteps.append 14157 mask 14 11087 z295 z296 step295 (PivotSteps.append 14157 mask 14 11073 z296 z297 step296 (PivotSteps.append 14157 mask 14 11059 z297 z298 step297 (PivotSteps.append 14157 mask 14 11045 z298 z299 step298 (PivotSteps.append 14157 mask 14 11031 z299 z300 step299 (PivotSteps.append 14157 mask 14 11017 z300 z301 step300 (PivotSteps.append 14157 mask 14 11003 z301 z302 step301 (PivotSteps.append 14157 mask 14 10989 z302 z303 step302 (PivotSteps.append 14157 mask 14 10975 z303 z304 step303 (PivotSteps.append 14157 mask 14 10961 z304 z305 step304 (PivotSteps.append 14157 mask 14 10947 z305 z306 step305 (PivotSteps.append 14157 mask 14 10933 z306 z307 step306 (PivotSteps.append 14157 mask 14 10919 z307 z308 step307 (PivotSteps.append 14157 mask 14 10905 z308 z309 step308 (PivotSteps.append 14157 mask 14 10891 z309 z310 step309 (PivotSteps.append 14157 mask 14 10877 z310 z311 step310 (PivotSteps.append 14157 mask 14 10863 z311 z312 step311 (PivotSteps.append 14157 mask 14 10849 z312 z313 step312 (PivotSteps.append 14157 mask 14 10835 z313 z314 step313 (PivotSteps.append 14157 mask 14 10821 z314 z315 step314 (PivotSteps.append 14157 mask 14 10807 z315 z316 step315 (PivotSteps.append 14157 mask 14 10793 z316 z317 step316 (PivotSteps.append 14157 mask 14 10779 z317 z318 step317 (PivotSteps.append 14157 mask 14 10765 z318 z319 step318 (PivotSteps.append 14157 mask 14 10751 z319 z320 step319 (PivotSteps.append 14157 mask 14 10737 z320 z321 step320 (PivotSteps.append 14157 mask 14 10723 z321 z322 step321 (PivotSteps.append 14157 mask 14 10709 z322 z323 step322 (PivotSteps.append 14157 mask 14 10695 z323 z324 step323 (PivotSteps.append 14157 mask 14 10681 z324 z325 step324 (PivotSteps.append 14157 mask 14 10667 z325 z326 step325 (PivotSteps.append 14157 mask 14 10653 z326 z327 step326 (PivotSteps.append 14157 mask 14 10639 z327 z328 step327 (PivotSteps.append 14157 mask 14 10625 z328 z329 step328 (PivotSteps.append 14157 mask 14 10611 z329 z330 step329 (PivotSteps.append 14157 mask 14 10597 z330 z331 step330 (PivotSteps.append 14157 mask 14 10583 z331 z332 step331 (PivotSteps.append 14157 mask 14 10569 z332 z333 step332 (PivotSteps.append 14157 mask 14 10555 z333 z334 step333 (PivotSteps.append 14157 mask 14 10541 z334 z335 step334 (PivotSteps.append 14157 mask 14 10527 z335 z336 step335 (PivotSteps.append 14157 mask 14 10513 z336 z337 step336 (PivotSteps.append 14157 mask 14 10499 z337 z338 step337 (PivotSteps.append 14157 mask 14 10485 z338 z339 step338 (PivotSteps.append 14157 mask 14 10471 z339 z340 step339 (PivotSteps.append 14157 mask 14 10457 z340 z341 step340 (PivotSteps.append 14157 mask 14 10443 z341 z342 step341 (PivotSteps.append 14157 mask 14 10429 z342 z343 step342 (PivotSteps.append 14157 mask 14 10415 z343 z344 step343 (PivotSteps.append 14157 mask 14 10401 z344 z345 step344 (PivotSteps.append 14157 mask 14 10387 z345 z346 step345 (PivotSteps.append 14157 mask 14 10373 z346 z347 step346 (PivotSteps.append 14157 mask 15 10358 z347 z348 step347 (PivotSteps.append 14157 mask 15 10343 z348 z349 step348 (PivotSteps.append 14157 mask 15 10328 z349 z350 step349 (PivotSteps.append 14157 mask 15 10313 z350 z351 step350 (PivotSteps.append 14157 mask 15 10298 z351 z352 step351 (PivotSteps.append 14157 mask 15 10283 z352 z353 step352 (PivotSteps.append 14157 mask 15 10268 z353 z354 step353 (PivotSteps.append 14157 mask 15 10253 z354 z355 step354 (PivotSteps.append 14157 mask 15 10238 z355 z356 step355 (PivotSteps.append 14157 mask 15 10223 z356 z357 step356 (PivotSteps.append 14157 mask 15 10208 z357 z358 step357 (PivotSteps.append 14157 mask 15 10193 z358 z359 step358 (PivotSteps.append 14157 mask 15 10178 z359 z360 step359 (PivotSteps.append 14157 mask 15 10163 z360 z361 step360 (PivotSteps.append 14157 mask 15 10148 z361 z362 step361 (PivotSteps.append 14157 mask 15 10133 z362 z363 step362 (PivotSteps.append 14157 mask 15 10118 z363 z364 step363 (PivotSteps.append 14157 mask 15 10103 z364 z365 step364 (PivotSteps.append 14157 mask 15 10088 z365 z366 step365 (PivotSteps.append 14157 mask 15 10073 z366 z367 step366 (PivotSteps.append 14157 mask 15 10058 z367 z368 step367 (PivotSteps.append 14157 mask 15 10043 z368 z369 step368 (PivotSteps.append 14157 mask 15 10028 z369 z370 step369 (PivotSteps.append 14157 mask 15 10013 z370 z371 step370 (PivotSteps.append 14157 mask 15 9998 z371 z372 step371 (PivotSteps.append 14157 mask 15 9983 z372 z373 step372 (PivotSteps.append 14157 mask 15 9968 z373 z374 step373 (PivotSteps.append 14157 mask 15 9953 z374 z375 step374 (PivotSteps.append 14157 mask 15 9938 z375 z376 step375 (PivotSteps.append 14157 mask 15 9923 z376 z377 step376 (PivotSteps.append 14157 mask 15 9908 z377 z378 step377 (PivotSteps.append 14157 mask 15 9893 z378 z379 step378 (PivotSteps.append 14157 mask 15 9878 z379 z380 step379 (PivotSteps.append 14157 mask 15 9863 z380 z381 step380 (PivotSteps.append 14157 mask 15 9848 z381 z382 step381 (PivotSteps.append 14157 mask 15 9833 z382 z383 step382 (PivotSteps.append 14157 mask 15 9818 z383 z384 step383 (PivotSteps.append 14157 mask 15 9803 z384 z385 step384 (PivotSteps.append 14157 mask 15 9788 z385 z386 step385 (PivotSteps.append 14157 mask 15 9773 z386 z387 step386 (PivotSteps.append 14157 mask 15 9758 z387 z388 step387 (PivotSteps.append 14157 mask 15 9743 z388 z389 step388 (PivotSteps.append 14157 mask 15 9728 z389 z390 step389 (PivotSteps.append 14157 mask 16 9712 z390 z391 step390 (PivotSteps.append 14157 mask 16 9696 z391 z392 step391 (PivotSteps.append 14157 mask 16 9680 z392 z393 step392 (PivotSteps.append 14157 mask 16 9664 z393 z394 step393 (PivotSteps.append 14157 mask 16 9648 z394 z395 step394 (PivotSteps.append 14157 mask 16 9632 z395 z396 step395 (PivotSteps.append 14157 mask 16 9616 z396 z397 step396 (PivotSteps.append 14157 mask 16 9600 z397 z398 step397 (PivotSteps.append 14157 mask 16 9584 z398 z399 step398 (PivotSteps.append 14157 mask 16 9568 z399 z400 step399 (PivotSteps.append 14157 mask 16 9552 z400 z401 step400 (PivotSteps.append 14157 mask 16 9536 z401 z402 step401 (PivotSteps.append 14157 mask 16 9520 z402 z403 step402 (PivotSteps.append 14157 mask 16 9504 z403 z404 step403 (PivotSteps.append 14157 mask 16 9488 z404 z405 step404 (PivotSteps.append 14157 mask 16 9472 z405 z406 step405 (PivotSteps.append 14157 mask 16 9456 z406 z407 step406 (PivotSteps.append 14157 mask 16 9440 z407 z408 step407 (PivotSteps.append 14157 mask 16 9424 z408 z409 step408 (PivotSteps.append 14157 mask 16 9408 z409 z410 step409 (PivotSteps.append 14157 mask 16 9392 z410 z411 step410 (PivotSteps.append 14157 mask 16 9376 z411 z412 step411 (PivotSteps.append 14157 mask 16 9360 z412 z413 step412 (PivotSteps.append 14157 mask 16 9344 z413 z414 step413 (PivotSteps.append 14157 mask 16 9328 z414 z415 step414 (PivotSteps.append 14157 mask 16 9312 z415 z416 step415 (PivotSteps.append 14157 mask 16 9296 z416 z417 step416 (PivotSteps.append 14157 mask 16 9280 z417 z418 step417 (PivotSteps.append 14157 mask 16 9264 z418 z419 step418 (PivotSteps.append 14157 mask 16 9248 z419 z420 step419 (PivotSteps.append 14157 mask 16 9232 z420 z421 step420 (PivotSteps.append 14157 mask 16 9216 z421 z422 step421 (PivotSteps.append 14157 mask 16 9200 z422 z423 step422 (PivotSteps.append 14157 mask 16 9184 z423 z424 step423 (PivotSteps.append 14157 mask 16 9168 z424 z425 step424 (PivotSteps.append 14157 mask 16 9152 z425 z426 step425 (PivotSteps.append 14157 mask 17 9135 z426 z427 step426 (PivotSteps.append 14157 mask 17 9118 z427 z428 step427 (PivotSteps.append 14157 mask 17 9101 z428 z429 step428 (PivotSteps.append 14157 mask 17 9084 z429 z430 step429 (PivotSteps.append 14157 mask 17 9067 z430 z431 step430 (PivotSteps.append 14157 mask 17 9050 z431 z432 step431 (PivotSteps.append 14157 mask 17 9033 z432 z433 step432 (PivotSteps.append 14157 mask 17 9016 z433 z434 step433 (PivotSteps.append 14157 mask 17 8999 z434 z435 step434 (PivotSteps.append 14157 mask 17 8982 z435 z436 step435 (PivotSteps.append 14157 mask 17 8965 z436 z437 step436 (PivotSteps.append 14157 mask 17 8948 z437 z438 step437 (PivotSteps.append 14157 mask 17 8931 z438 z439 step438 (PivotSteps.append 14157 mask 17 8914 z439 z440 step439 (PivotSteps.append 14157 mask 17 8897 z440 z441 step440 (PivotSteps.append 14157 mask 17 8880 z441 z442 step441 (PivotSteps.append 14157 mask 17 8863 z442 z443 step442 (PivotSteps.append 14157 mask 17 8846 z443 z444 step443 (PivotSteps.append 14157 mask 17 8829 z444 z445 step444 (PivotSteps.append 14157 mask 17 8812 z445 z446 step445 (PivotSteps.append 14157 mask 17 8795 z446 z447 step446 (PivotSteps.append 14157 mask 17 8778 z447 z448 step447 (PivotSteps.append 14157 mask 17 8761 z448 z449 step448 (PivotSteps.append 14157 mask 17 8744 z449 z450 step449 (PivotSteps.append 14157 mask 17 8727 z450 z451 step450 (PivotSteps.append 14157 mask 17 8710 z451 z452 step451 (PivotSteps.append 14157 mask 17 8693 z452 z453 step452 (PivotSteps.append 14157 mask 17 8676 z453 z454 step453 (PivotSteps.append 14157 mask 17 8659 z454 z455 step454 (PivotSteps.append 14157 mask 17 8642 z455 z456 step455 (PivotSteps.append 14157 mask 18 8624 z456 z457 step456 (PivotSteps.append 14157 mask 18 8606 z457 z458 step457 (PivotSteps.append 14157 mask 18 8588 z458 z459 step458 (PivotSteps.append 14157 mask 18 8570 z459 z460 step459 (PivotSteps.append 14157 mask 18 8552 z460 z461 step460 (PivotSteps.append 14157 mask 18 8534 z461 z462 step461 (PivotSteps.append 14157 mask 18 8516 z462 z463 step462 (PivotSteps.append 14157 mask 18 8498 z463 z464 step463 (PivotSteps.append 14157 mask 18 8480 z464 z465 step464 (PivotSteps.append 14157 mask 18 8462 z465 z466 step465 (PivotSteps.append 14157 mask 18 8444 z466 z467 step466 (PivotSteps.append 14157 mask 18 8426 z467 z468 step467 (PivotSteps.append 14157 mask 18 8408 z468 z469 step468 (PivotSteps.append 14157 mask 18 8390 z469 z470 step469 (PivotSteps.append 14157 mask 18 8372 z470 z471 step470 (PivotSteps.append 14157 mask 18 8354 z471 z472 step471 (PivotSteps.append 14157 mask 18 8336 z472 z473 step472 (PivotSteps.append 14157 mask 18 8318 z473 z474 step473 (PivotSteps.append 14157 mask 18 8300 z474 z475 step474 (PivotSteps.append 14157 mask 18 8282 z475 z476 step475 (PivotSteps.append 14157 mask 18 8264 z476 z477 step476 (PivotSteps.append 14157 mask 18 8246 z477 z478 step477 (PivotSteps.append 14157 mask 18 8228 z478 z479 step478 (PivotSteps.append 14157 mask 18 8210 z479 z480 step479 (PivotSteps.append 14157 mask 18 8192 z480 z481 step480 (PivotSteps.append 14157 mask 19 8173 z481 z482 step481 (PivotSteps.append 14157 mask 19 8154 z482 z483 step482 (PivotSteps.append 14157 mask 19 8135 z483 z484 step483 (PivotSteps.append 14157 mask 19 8116 z484 z485 step484 (PivotSteps.append 14157 mask 19 8097 z485 z486 step485 (PivotSteps.append 14157 mask 19 8078 z486 z487 step486 (PivotSteps.append 14157 mask 19 8059 z487 z488 step487 (PivotSteps.append 14157 mask 19 8040 z488 z489 step488 (PivotSteps.append 14157 mask 19 8021 z489 z490 step489 (PivotSteps.append 14157 mask 19 8002 z490 z491 step490 (PivotSteps.append 14157 mask 19 7983 z491 z492 step491 (PivotSteps.append 14157 mask 19 7964 z492 z493 step492 (PivotSteps.append 14157 mask 19 7945 z493 z494 step493 (PivotSteps.append 14157 mask 19 7926 z494 z495 step494 (PivotSteps.append 14157 mask 19 7907 z495 z496 step495 (PivotSteps.append 14157 mask 19 7888 z496 z497 step496 (PivotSteps.append 14157 mask 19 7869 z497 z498 step497 (PivotSteps.append 14157 mask 19 7850 z498 z499 step498 (PivotSteps.append 14157 mask 19 7831 z499 z500 step499 (PivotSteps.append 14157 mask 19 7812 z500 z501 step500 (PivotSteps.append 14157 mask 19 7793 z501 z502 step501 (PivotSteps.append 14157 mask 19 7774 z502 z503 step502 (PivotSteps.append 14157 mask 20 7754 z503 z504 step503 (PivotSteps.append 14157 mask 20 7734 z504 z505 step504 (PivotSteps.append 14157 mask 20 7714 z505 z506 step505 (PivotSteps.append 14157 mask 20 7694 z506 z507 step506 (PivotSteps.append 14157 mask 20 7674 z507 z508 step507 (PivotSteps.append 14157 mask 20 7654 z508 z509 step508 (PivotSteps.append 14157 mask 20 7634 z509 z510 step509 (PivotSteps.append 14157 mask 20 7614 z510 z511 step510 (PivotSteps.append 14157 mask 20 7594 z511 z512 step511 (PivotSteps.append 14157 mask 20 7574 z512 z513 step512 (PivotSteps.append 14157 mask 20 7554 z513 z514 step513 (PivotSteps.append 14157 mask 20 7534 z514 z515 step514 (PivotSteps.append 14157 mask 20 7514 z515 z516 step515 (PivotSteps.append 14157 mask 20 7494 z516 z517 step516 (PivotSteps.append 14157 mask 20 7474 z517 z518 step517 (PivotSteps.append 14157 mask 20 7454 z518 z519 step518 (PivotSteps.append 14157 mask 20 7434 z519 z520 step519 (PivotSteps.append 14157 mask 20 7414 z520 z521 step520 (PivotSteps.append 14157 mask 21 7393 z521 z522 step521 (PivotSteps.append 14157 mask 21 7372 z522 z523 step522 (PivotSteps.append 14157 mask 21 7351 z523 z524 step523 (PivotSteps.append 14157 mask 21 7330 z524 z525 step524 (PivotSteps.append 14157 mask 21 7309 z525 z526 step525 (PivotSteps.append 14157 mask 21 7288 z526 z527 step526 (PivotSteps.append 14157 mask 21 7267 z527 z528 step527 (PivotSteps.append 14157 mask 21 7246 z528 z529 step528 (PivotSteps.append 14157 mask 21 7225 z529 z530 step529 (PivotSteps.append 14157 mask 21 7204 z530 z531 step530 (PivotSteps.append 14157 mask 21 7183 z531 z532 step531 (PivotSteps.append 14157 mask 21 7162 z532 z533 step532 (PivotSteps.append 14157 mask 21 7141 z533 z534 step533 (PivotSteps.append 14157 mask 21 7120 z534 z535 step534 (PivotSteps.append 14157 mask 21 7099 z535 z536 step535 (PivotSteps.append 14157 mask 21 7078 z536 z537 step536 (PivotSteps.append 14157 mask 22 7056 z537 z538 step537 (PivotSteps.append 14157 mask 22 7034 z538 z539 step538 (PivotSteps.append 14157 mask 22 7012 z539 z540 step539 (PivotSteps.append 14157 mask 22 6990 z540 z541 step540 (PivotSteps.append 14157 mask 22 6968 z541 z542 step541 (PivotSteps.append 14157 mask 22 6946 z542 z543 step542 (PivotSteps.append 14157 mask 22 6924 z543 z544 step543 (PivotSteps.append 14157 mask 22 6902 z544 z545 step544 (PivotSteps.append 14157 mask 22 6880 z545 z546 step545 (PivotSteps.append 14157 mask 22 6858 z546 z547 step546 (PivotSteps.append 14157 mask 22 6836 z547 z548 step547 (PivotSteps.append 14157 mask 22 6814 z548 z549 step548 (PivotSteps.append 14157 mask 22 6792 z549 z550 step549 (PivotSteps.append 14157 mask 22 6770 z550 z551 step550 (PivotSteps.append 14157 mask 23 6747 z551 z552 step551 (PivotSteps.append 14157 mask 23 6724 z552 z553 step552 (PivotSteps.append 14157 mask 23 6701 z553 z554 step553 (PivotSteps.append 14157 mask 23 6678 z554 z555 step554 (PivotSteps.append 14157 mask 23 6655 z555 z556 step555 (PivotSteps.append 14157 mask 23 6632 z556 z557 step556 (PivotSteps.append 14157 mask 23 6609 z557 z558 step557 (PivotSteps.append 14157 mask 23 6586 z558 z559 step558 (PivotSteps.append 14157 mask 23 6563 z559 z560 step559 (PivotSteps.append 14157 mask 23 6540 z560 z561 step560 (PivotSteps.append 14157 mask 23 6517 z561 z562 step561 (PivotSteps.append 14157 mask 23 6494 z562 z563 step562 (PivotSteps.append 14157 mask 23 6471 z563 z564 step563 (PivotSteps.append 14157 mask 24 6447 z564 z565 step564 (PivotSteps.append 14157 mask 24 6423 z565 z566 step565 (PivotSteps.append 14157 mask 24 6399 z566 z567 step566 (PivotSteps.append 14157 mask 24 6375 z567 z568 step567 (PivotSteps.append 14157 mask 24 6351 z568 z569 step568 (PivotSteps.append 14157 mask 24 6327 z569 z570 step569 (PivotSteps.append 14157 mask 24 6303 z570 z571 step570 (PivotSteps.append 14157 mask 24 6279 z571 z572 step571 (PivotSteps.append 14157 mask 24 6255 z572 z573 step572 (PivotSteps.append 14157 mask 24 6231 z573 z574 step573 (PivotSteps.append 14157 mask 24 6207 z574 z575 step574 (PivotSteps.append 14157 mask 25 6182 z575 z576 step575 (PivotSteps.append 14157 mask 25 6157 z576 z577 step576 (PivotSteps.append 14157 mask 25 6132 z577 z578 step577 (PivotSteps.append 14157 mask 25 6107 z578 z579 step578 (PivotSteps.append 14157 mask 25 6082 z579 z580 step579 (PivotSteps.append 14157 mask 25 6057 z580 z581 step580 (PivotSteps.append 14157 mask 25 6032 z581 z582 step581 (PivotSteps.append 14157 mask 25 6007 z582 z583 step582 (PivotSteps.append 14157 mask 25 5982 z583 z584 step583 (PivotSteps.append 14157 mask 26 5956 z584 z585 step584 (PivotSteps.append 14157 mask 26 5930 z585 z586 step585 (PivotSteps.append 14157 mask 26 5904 z586 z587 step586 (PivotSteps.append 14157 mask 26 5878 z587 z588 step587 (PivotSteps.append 14157 mask 26 5852 z588 z589 step588 (PivotSteps.append 14157 mask 26 5826 z589 z590 step589 (PivotSteps.append 14157 mask 26 5800 z590 z591 step590 (PivotSteps.append 14157 mask 26 5774 z591 z592 step591 (PivotSteps.append 14157 mask 26 5748 z592 z593 step592 (PivotSteps.append 14157 mask 27 5721 z593 z594 step593 (PivotSteps.append 14157 mask 27 5694 z594 z595 step594 (PivotSteps.append 14157 mask 27 5667 z595 z596 step595 (PivotSteps.append 14157 mask 27 5640 z596 z597 step596 (PivotSteps.append 14157 mask 27 5613 z597 z598 step597 (PivotSteps.append 14157 mask 27 5586 z598 z599 step598 (PivotSteps.append 14157 mask 27 5559 z599 z600 step599 (PivotSteps.append 14157 mask 28 5531 z600 z601 step600 (PivotSteps.append 14157 mask 28 5503 z601 z602 step601 (PivotSteps.append 14157 mask 28 5475 z602 z603 step602 (PivotSteps.append 14157 mask 28 5447 z603 z604 step603 (PivotSteps.append 14157 mask 28 5419 z604 z605 step604 (PivotSteps.append 14157 mask 28 5391 z605 z606 step605 (PivotSteps.append 14157 mask 28 5363 z606 z607 step606 (PivotSteps.append 14157 mask 29 5334 z607 z608 step607 (PivotSteps.append 14157 mask 29 5305 z608 z609 step608 (PivotSteps.append 14157 mask 29 5276 z609 z610 step609 (PivotSteps.append 14157 mask 29 5247 z610 z611 step610 (PivotSteps.append 14157 mask 29 5218 z611 z612 step611 (PivotSteps.append 14157 mask 29 5189 z612 z613 step612 (PivotSteps.append 14157 mask 30 5159 z613 z614 step613 (PivotSteps.append 14157 mask 30 5129 z614 z615 step614 (PivotSteps.append 14157 mask 30 5099 z615 z616 step615 (PivotSteps.append 14157 mask 30 5069 z616 z617 step616 (PivotSteps.append 14157 mask 30 5039 z617 z618 step617 (PivotSteps.append 14157 mask 30 5009 z618 z619 step618 (PivotSteps.append 14157 mask 31 4978 z619 z620 step619 (PivotSteps.append 14157 mask 31 4947 z620 z621 step620 (PivotSteps.append 14157 mask 31 4916 z621 z622 step621 (PivotSteps.append 14157 mask 31 4885 z622 z623 step622 (PivotSteps.append 14157 mask 31 4854 z623 z624 step623 (PivotSteps.append 14157 mask 32 4822 z624 z625 step624 (PivotSteps.append 14157 mask 32 4790 z625 z626 step625 (PivotSteps.append 14157 mask 32 4758 z626 z627 step626 (PivotSteps.append 14157 mask 32 4726 z627 z628 step627 (PivotSteps.append 14157 mask 32 4694 z628 z629 step628 (PivotSteps.append 14157 mask 33 4661 z629 z630 step629 (PivotSteps.append 14157 mask 33 4628 z630 z631 step630 (PivotSteps.append 14157 mask 33 4595 z631 z632 step631 (PivotSteps.append 14157 mask 33 4562 z632 z633 step632 (PivotSteps.append 14157 mask 34 4528 z633 z634 step633 (PivotSteps.append 14157 mask 34 4494 z634 z635 step634 (PivotSteps.append 14157 mask 34 4460 z635 z636 step635 (PivotSteps.append 14157 mask 34 4426 z636 z637 step636 (PivotSteps.append 14157 mask 35 4391 z637 z638 step637 (PivotSteps.append 14157 mask 35 4356 z638 z639 step638 (PivotSteps.append 14157 mask 35 4321 z639 z640 step639 (PivotSteps.append 14157 mask 36 4285 z640 z641 step640 (PivotSteps.append 14157 mask 36 4249 z641 z642 step641 (PivotSteps.append 14157 mask 36 4213 z642 z643 step642 (PivotSteps.append 14157 mask 36 4177 z643 z644 step643 (PivotSteps.append 14157 mask 37 4140 z644 z645 step644 (PivotSteps.append 14157 mask 37 4103 z645 z646 step645 (PivotSteps.append 14157 mask 37 4066 z646 z647 step646 (PivotSteps.append 14157 mask 38 4028 z647 z648 step647 (PivotSteps.append 14157 mask 38 3990 z648 z649 step648 (PivotSteps.append 14157 mask 39 3951 z649 z650 step649 (PivotSteps.append 14157 mask 39 3912 z650 z651 step650 (PivotSteps.append 14157 mask 39 3873 z651 z652 step651 (PivotSteps.append 14157 mask 40 3833 z652 z653 step652 (PivotSteps.append 14157 mask 40 3793 z653 z654 step653 (PivotSteps.append 14157 mask 41 3752 z654 z655 step654 (PivotSteps.append 14157 mask 41 3711 z655 z656 step655 (PivotSteps.append 14157 mask 41 3670 z656 z657 step656 (PivotSteps.append 14157 mask 42 3628 z657 z658 step657 (PivotSteps.append 14157 mask 42 3586 z658 z659 step658 (PivotSteps.append 14157 mask 43 3543 z659 z660 step659 (PivotSteps.append 14157 mask 43 3500 z660 z661 step660 (PivotSteps.append 14157 mask 44 3456 z661 z662 step661 (PivotSteps.append 14157 mask 45 3411 z662 z663 step662 (PivotSteps.append 14157 mask 45 3366 z663 z664 step663 (PivotSteps.append 14157 mask 46 3320 z664 z665 step664 (PivotSteps.append 14157 mask 46 3274 z665 z666 step665 (PivotSteps.append 14157 mask 47 3227 z666 z667 step666 (PivotSteps.append 14157 mask 48 3179 z667 z668 step667 (PivotSteps.append 14157 mask 48 3131 z668 z669 step668 (PivotSteps.append 14157 mask 49 3082 z669 z670 step669 (PivotSteps.append 14157 mask 50 3032 z670 z671 step670 (PivotSteps.append 14157 mask 51 2981 z671 z672 step671 (PivotSteps.append 14157 mask 52 2929 z672 z673 step672 (PivotSteps.append 14157 mask 53 2876 z673 z674 step673 (PivotSteps.append 14157 mask 54 2822 z674 z675 step674 (PivotSteps.append 14157 mask 55 2767 z675 z676 step675 (PivotSteps.append 14157 mask 56 2711 z676 z677 step676 (PivotSteps.append 14157 mask 57 2654 z677 z678 step677 (PivotSteps.append 14157 mask 58 2596 z678 z679 step678 (PivotSteps.append 14157 mask 59 2537 z679 z680 step679 (PivotSteps.append 14157 mask 61 2476 z680 z681 step680 (PivotSteps.append 14157 mask 62 2414 z681 z682 step681 (PivotSteps.append 14157 mask 64 2350 z682 z683 step682 (PivotSteps.append 14157 mask 66 2284 z683 z684 step683 (PivotSteps.append 14157 mask 68 2216 z684 z685 step684 (PivotSteps.append 14157 mask 70 2146 z685 z686 step685 (PivotSteps.append 14157 mask 72 2074 z686 z687 step686 (PivotSteps.append 14157 mask 75 1999 z687 z688 step687 (PivotSteps.append 14157 mask 77 1922 z688 z689 step688 (PivotSteps.append 14157 mask 81 1841 z689 z690 step689 (PivotSteps.append 14157 mask 84 1757 z690 z691 step690 (PivotSteps.append 14157 mask 88 1669 z691 z692 step691 (PivotSteps.append 14157 mask 93 1576 z692 z693 step692 (PivotSteps.append 14157 mask 98 1478 z693 z694 step693 (PivotSteps.append 14157 mask 105 1373 z694 z695 step694 (PivotSteps.append 14157 mask 113 1260 z695 z696 step695 (PivotSteps.append 14157 mask 123 1137 z696 z697 step696 (PivotSteps.append 14157 mask 136 1001 z697 z698 step697 (PivotSteps.append 14157 mask 155 846 z698 z699 step698 (PivotSteps.append 14157 mask 184 662 z699 z700 step699 (PivotSteps.append 14157 mask 235 427 z700 z701 step700 (PivotSteps.append 14157 mask 364 63 z701 z702 step701 (PivotSteps.append 14157 mask 62 1 z702 z703 step702 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex14157

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness14157 : BoundedSquare 13 33 :=
  LiftTwo.bounded 13 33 Ex14157.P 14527 Ex14157.ops (by decide) (by decide) Ex14157.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness14157
