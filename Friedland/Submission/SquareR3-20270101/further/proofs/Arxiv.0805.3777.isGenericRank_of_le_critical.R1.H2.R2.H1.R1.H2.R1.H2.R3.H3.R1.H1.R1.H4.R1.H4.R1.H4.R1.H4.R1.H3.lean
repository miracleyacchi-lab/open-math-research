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
namespace Friedland.Binary.Ex15129
def P : Array Point := #[(433,377074862649,791517508024),(198,937731102430,2174949070423),(389,136648306244,285823563664),(456,1718419024398,250368276670),(216,1877529313275,1608371040815),(21,484032809735,2054023897277),(133,1795490608562,674517124976),(495,1394034139754,1881966995272),(262,2061197823795,1604269285034),(249,1325144289966,661729317351),(208,161836898029,1835682633690),(471,270697601513,658540982013),(402,415044164273,238004417025),(425,1827965304449,1233082535140),(156,264466704160,1060464609302),(496,199248727254,740770209386),(245,1831245807039,1755958072842),(184,257614357410,1786604301413),(299,1331596164372,272058912031),(457,425294690424,255460731417),(465,2134431376706,1093926432077),(112,1577047446059,83436333899),(259,1052799113211,735736071645),(72,1598632253339,1510689252364),(145,136583166620,343143834207),(488,1494377903609,369022253670),(387,1194098758708,1243937385121),(49,1363332651798,1771139592602),(317,1834386975518,2181734124632),(410,151440202787,191722523389),(129,155567277178,1774104251030),(466,664203488409,434155349922),(273,959282208153,488551969743),(362,133918445670,846371220998),(415,1028660286063,214782084637),(309,1310134155531,1221462104340),(462,1538031745393,637884263847),(76,863237896834,2024856079454),(159,572086876975,1732970422058),(51,1990109841343,1570175140878),(374,1033934341836,479658952170),(38,1983580508611,182205561142),(461,1253780333559,482618308707),(436,1534030997811,2198973687567),(351,449565568019,1285315849502),(170,1687778475961,368409839924),(242,1731121147180,422758875204),(287,350796615521,250647936492),(52,355818389266,1804160532109),(182,1165406358386,1876314784359),(223,258774731696,63144627032),(162,2025492795910,1159224604088),(313,1462188604934,1655502066825),(328,26520647770,445288984918),(105,1496674234742,1091432408986),(283,1977445486432,564349913492),(504,1922294701918,1409639327630),(227,2016524082724,2190614145205),(444,1427266792641,1756418119776),(267,851937479400,1371021826661),(134,1446706738793,228261854449),(32,336085196676,1005872622113),(413,1518531215096,796192584686),(281,1005075760843,1819117898815),(8,174983729564,228283242869),(48,1624940388495,1314211416015),(369,1194197173233,1073668763226),(431,297559127444,1237587963071),(205,1676068597666,1401902695268),(364,1060655614168,930633210825),(423,1341542593628,1146230807068),(499,1478705176046,1492481403952),(343,1298622880773,1953853837829),(321,1962572016555,1831041024578),(1,1879622634654,2196869075572),(314,290430313573,1398006041995),(253,681678394480,1922728302086),(424,1646638995704,1190573487055),(171,1822846045213,2047023377717),(125,178888964998,18119492506),(500,1305676604464,1551944428963),(167,1534129287864,1644811698537),(361,349328595318,699645912068),(33,490654555474,707888428239),(98,986285120368,1151203570350),(291,1560699409522,1920487612222),(114,1481228664657,1323953226586),(123,1922290573067,342670386172),(412,70499338670,836841449533),(73,1917283137930,646748837775),(441,1248554851117,1553567545805),(279,1698308351291,1034258427505),(230,1561917238114,1756926634366),(47,360978170096,1134234905634),(42,139351726564,2013776571468),(164,1543006630401,141903210488),(261,979929802165,284434598544),(251,1947886094413,657304509519),(56,1994957615142,1666512960003),(155,1329556110252,987172268573),(508,3244782400,1895500469510),(150,85400593505,1757331782617),(478,715088787536,1907604654266),(64,1839586282651,1012135172445),(448,109379469286,820203884160),(511,1811656057105,839687579893),(277,2142651879910,1167806291359),(492,914022362334,75172358436),(476,1203398302301,200033259146),(407,2121711354679,1746671163958),(301,2154497710790,1141624254507),(148,1838604490930,1321809885308),(228,286584073774,171758029533),(418,34303137079,939511062460),(306,2089079895957,1661747674841),(510,917742233804,636540373323),(163,5652937772,1982279518961),(295,30981852533,917399062727),(124,1660938259979,2138145086058),(149,2151788740956,1857496963340),(95,1485297321620,2137996237936),(97,1346593992338,1337403719734),(96,417031808278,513619627472),(17,1336245517395,1902031921804),(468,436580270685,46377312290),(337,665177278190,1948441912236),(451,1513031004919,1627793638974),(244,403634649280,662206514155),(36,1044107325724,1252012420761),(46,2030892199960,731237335132),(348,1380388299135,1082613597970),(67,47594016189,579218788834),(77,2006929614177,1816526125529),(20,1758587150553,1697812618950),(417,256806151445,843566250924),(359,566340228392,845292674724),(405,1435092113774,356749684921),(350,1797533430123,2055747376496),(201,1420134300385,524532848850),(409,250598684535,1603255836443),(269,343047043070,738003975737),(142,1869506534815,2070412723495),(268,90274089347,1056716289463),(121,451146213519,311032366305),(111,569860541952,1956322517557),(381,693887854293,1326557880577),(302,807224081881,179173961359),(215,1249571079787,1536196173305),(297,1867923587508,1778766605928),(141,1859901247246,777331982970),(231,2116341419178,79075245032),(435,1338746996220,1024829752308),(339,1089441483656,1006683138133),(329,1416103793191,219245336936),(183,1008899457827,1711419437559),(43,956232125244,43599792517),(430,1917155071414,1314399430682),(485,393152410473,290414523484),(60,825526404474,711375288474),(250,642471811960,1538050521216),(401,300685923424,1428287696793),(323,593354126438,426690689951),(172,740166353030,1723928636605),(427,810845257294,1712731681869),(432,204949394461,242624075558),(9,1715144749437,132634073144),(139,79974602227,1540218736299),(353,592882452168,1350626289891),(113,327121290184,2055710129576),(191,1284117543015,1431675230307)]
def ops : ℕ := 0xfffc00100080030018005001000700240080028010002c00e0044012004c00c003400f0058015005001d005c01a0060019007001e007c023006c02000880210094024009bfff00a402b009c02a00b403100b002f00b803700c003200cc03500d003600e003a00e403b00f003e00f403f01040400108046010c044011c045012004a012c04d012404c014004e015c053013c0560148058015005a0173fff017805501640600174062016c065017c0630190061019806701a406801b806a01b406c01bc06b01c407201c007301d007501d807701e407b01f007801f808101f407f02100820200088fffc083021408a021808702340930238089022c08c024008f0244094025809702480990254098026809b027009f02740a0028809e02900a102940a802a80a702a40ad02980ab02bc0ae02c40ac02c00b402d40b2fffc0b602dc0ba02cc0b802ec0b902f00bd02fc0be03040c0030c0c203100c603140c703200d003240ca03380cd032c0cf03440d303580d203540da03740d4035c0db037c0d803640dcfffc0de03800e303840e403940e203a00e6039c0ec03b80e903ac0ea03b40f203cc0f003bc0f103d00f603e80f803e40fb03dc0fd04040fc03fc0fe0400102041c10304101050418108042410f042810c042c1100447fff0434112043811504501130460119045811b045c11d048011a047c11c04841230488124049412604a412a04a012704b012b04b812d04bc13104d013004c813304d413604dc13a04e013904f8141fffc13c04f413f054014404ec142050014305141460530148052414a053414b054414e0548153053c15605501550560157056415a056c15f058415d057015e0580162058c164059c16605a016505a416b05b016d05b816afffc16f05d017105c817505e817305d817805f817705e417b05f017f05f41810608180060c184061418706201860628189062c18c063818d063c1900644193064bfff0658195066019b065019d065c19f068019e066819c06841a206901a606941a8068c1a706a41aa06b01af06b41ab06b81b006cc1b506d01b106c81bf06dc1b906e01b606ec1bc06e81be06f41c107001c307101c507181c707201cdfffc1cc07381d107241cb07481d307281cf07501d007581d5075c1de076c1d807741d907681dc077c1e007841e2078c1e407941e607a41e707a01ea07b01ee07c01ed07d81f107cffff07c81f507d01ef07dc1fc07e81f907f81f807fc1fb08001fd0804207080820308102050820206082420b083820c083c20d084420a0840218084821308542170858219086c21d087021a088021e088821ffffc221088c224089422608a822708c422908ac22c08a022e08b422f08c023208d823308dc23908d023508e023a090023e08fc23b08f0241090824309102470920246092424a091424efffc24b093c250095c24c0934251094c2520950258095425a095825c096c25e097425f0984259098026309902650988268099c26909a826b09bc26d09b026e09c027109d427209cc27409d827809e827909ec27709f3fff09f82810a0027d09fc2830a182820a102850a1c2880a2428a0a3428b0a302900a382910a482980a502990a4c2950a702a10a582970a6829d0a6c29f0a782a00a902a30a982a20aa3fff0a9c2a50aa82ab0ab02a90ab82af0ab42b30ac02b40ac82b50ac42b60adc2be0ae42bc0af42ba0aec2bf0b002c60b202c10b142c20b102c70b0c2cc0b282c90b2c2cf0b442ce0b342d00b482d30b542d70b502dc0b582d8fffc2e20b742d90b782db0b7c2da0b802e40b8c2e50b9c2e80b982e90ba82eb0bb42ee0be42ec0bc02ef0bc42f20bcc2f40bd42f60bdc2f80be82fe0bec2fc0c043020bf4303fffc2ff0c003050c1c3060c103090c2030b0c3c3100c3430c0c4430e0c543130c483160c503170c603190c6831b0c7031d0c783200c7c3210c883240c9c3230c943260cb83280ca432a0cac32c0cc032f0cb43370ccbfff0cc43360cd03350ce83380cf033f0d043390cf833b0d083430cf43400d143470d103480d283460d2c3490d343500d3834c0d443530d503520d3c3550d6035a0d643560d6c3570d74362fffc3600d7835f0d903630d843660d943670dac3690da03710da836d0dbc36c0db83730dc03720dd43770de03760df437b0de437a0dd037e0dfc37c0e003820e0c3810e183840e203870e3038e0e2c3890e34390fffc38a0e4438f0e483930e503970e583950e6039a0e6439b0e7839c0e7439f0e803a20e843a30e903a60e943a70ec03a80eb03ab0eb43b40ea43af0ec83aa0ecc3b60ef03b10ed43b7fffc3b80eec3bf0f003b90ee83be0f043c40f083bd0f0c3c50f183c70f243cc0f203cd0f2c3ca0f503d00f443ce0f483cf0f543d30f603da0f583dd0f6c3d90f703de0f7c3e00f843e60f903e20f8c3e50f9c3e80fa83ecfffc3e90fac3ed0fb83f00fc83f30fd03f50fdc3ef0fd83f10fe43f80fe83fc0ffc3fb10044040ff83fd100c405102440710084081028406102c40e103c40c104440d1048410104ffff1050415105841b1064417108041a107c41c1060422108441d10904271078426109442a108c42810ac42c10b842d10d843010bc43210d043310dc43110d443810e443c10f844010ec43a10fc441110c44211244451110446fffc448112c43d111c44c113444a113844f11444541140455116c45311604561164457116845f118c45e117046011844621194464117446611a046711a846911bc46b11b846c11b7fff11c047211e847411c447311d447c11d847711e047911f447e120048211fc48412044831218488121c485122448a123448e122c48f12484901244493125048c1254496125c498126449d126c49f12684a3128bfff12784a512844a612a449c12804a712a04aa12b84ab12b04b112b44af12c84b312c04b412d84b512dc4ba12e04bb12f04b912fc4bd12f84c013044c2130c4c413144c713184c8fffc4ce13304c9133c4cb13404d1134c4d213284d513504d713584dc13644db13604da13744de137c4e013884e113a84e313984eb13944e713a44e413a04ec13b84ed13bc4f413c04f113cc4f713c84f513e44f813e84fb13f04fd14104fe13fffff14005011408505140c506142850714485081424510142c50d143050f1438511144c5141454516145c518146451b1480522148451c1468527148c5251490526fffc52e14a052914b452a14c853414ac52f14b053014e853514c453614e453714e053b14f053314f853d14fc5411500542150c544152454c153854b15345461540551154c54f154855615285541564555156c558155ffff156855c15785621574560157c56315905691594561159c56d15a056a159856b15b057315b857015c857515bc57715e057415d857915e858515ec57e160c57c15fc57d16045821613fff16005881618587162458a162c58d163058e16445921640593166c59e167059d16a05a2168059f168c5a1169c5a416945ab1a445a61a485a916c86931a506961a546971a606991a6869d1a6c69e1a706a11a7c5aa1a806a216b3fff1a8c6a51a906a61a9c6a81aa86ac1aac6a91abc6b11ab86b21ac06b41acc6ad1ad86b51adc6b91ae06ba1aec6be1af46bc1afc6c01b046c21b0c6c41b186c51b23fff1b1c6c91b286cb1b345971b386cc1b406d21b446cf1b506d31b5c6d61b546d91b606da1b6c6dd1b706de1b806e21b906e31b946e61b7c6ea1b846e71bac6e81ba46ed1bb86ec1bbc6f01bc46f21bd06f61bdc6f316b46f8fffc6f51bec6fc1be86fe1be47001bfc6fd1c107011c087051c1c7031c287081c1870c1c2c70f1c247111c387141c4870d1c407151c587131c607171c707191c687201c7c7221c7bfff1c8471d1c907251c6c7231ca07261c9c7291cac72c1ca872e1cbc7301cb47311cc87331cd47341cd87371ce073a1cec7391cf07421cf873f1cf47401d107451d047431d207461d2474a1d2c74c1d347471d3c5b11d4bfff1d407541d387511d587551d4c7581d5c75b1d707621d6475d1d6875e1d8075f1d8c7611d907651da07661d9c7691db476a1dbc76b1db076e1dc47721dc07731dd47741ddbfff1ddc77b1de477c1de077d1de877f1e007811e1077e1e087831e187871e247881e1478a1e3478b1e3078e1e3c7901e507911e5c7921e4c7951e6479b1e587981e6879c1e747a01e7c7a21e8c79e1e907a11e9c7a616b85af1ea07a51eabfff1ea47ac1eb47ab1ebc7b01eb87b21ecc7b11ed07b51edc7b61ee07bc1eec7b91ee87bf1ef87bd1f007c11f087c81f107c51f0c7c71f2c7c61f287c91f307cffffc5b01f387cd1f487d01f447d31f607d41f547d71f587da1f647db1f707dd1f787df1f807e11f947e21f9c7e41f8c7e81fac7ed1f987e91fa87ec1fc87ee1fbc7f01fcc7f41fd47f11fdc7f61fe07fa1fec7fe1fe45b41ff7fff1ff07ff2000804200880120148032018808201c80a202480c202c812203480e2040813205080f2058811205c818205481b207081d206481a2078820207c82120888232097fff2098827209082a20ac82820b882c20cc83020a482f20c483220b483420d483720d883820e883920f483b210883c20f883f21048432118845213c8402120849211084a211c84d214084b213885321308512150852163ffff215885a2154859216085b217085d215c8622178861218085f2190863219c86521a0869219886a21ac86d21b086e21c486f21c087321dc87221d087621e887521ec87821e487cfffc87e21fc87d2200881220c8852208884221c8862234889222088c222c88e224088a223c8952244899224889a226c896224c89822708942278897228489d227c8a222808a322908a522a08a6229c8aa22a48ae22ac594fffc8b222b48ac22bc8b422cc8b022d48b622c48b722e08ba22e48bb22f08c122f48be23088c022fc8c323108c623148ca231c8c823348c923308cb23388d1233c8d023488d72353fff234c8d823548d623708db23688dd23788d923808e2237c8e523848e323a08e6239c8ea23a48e423ac8ec23b48ee23bc8f723c88f423c48f023cc8f523d88f823e48fa23f090023ec8fd240c8ff240490223f890416cc9052434906fffc908242890b2424907243090e243c9102444915244c9142448916245c91a2460919246c91e2470920247c9212474922248c926249492424a092724a492a24ac92d24bffff24b093024c492e24d093324c893924d493624f893824ec93d24e893f24dc94024f09432504942251894425149492520947253094a2540952252c94d254494e253c955255c9532550956256495a256c95e25605b8fffc95c258c95f258095d25849622594964259896725b096825a496a25ac96e25b497025bc97325c897125d497725d097625e497c25e897825ec97d25f897f260098126089832610986fffc985261c988262498a263098b264498f263898d26589932640994265c9922654998266c99c266499a267c9a1268099d26889a4268c9a526789a6269c9aa26a09ab26b09ad26b89b126a49b226c09af26cc9b416d7fff26dc9b626d49b926e09ba26ec9bd26f09be27009bf27049c5271c9c927089c627289cb27109c8270c9cd27389cc27449cf27489d327409d527589d727509d827649da27709dd276ffff27809df278c9e627849e727889e427a09de27b09ee27a49ea27949eb27bc9ed27c09f327d49f127c89f627dc9f427e09f927f09fb28009ff27e8a012808a0327f4a062820a0527f8a092810a07282ca0c28285ba2834a0efffca0f2844a122840a152860a192858a132870a142868a172880a1b287ca1e2894a262874a27288ca2128a0a222890a2f28aca2928a8a2d28c4a2c28b8a3028c8a3328d0a3628e3fff28d4a3d28e4a3728e8a3c28eca3e28fca412908a432900a442914a462924a48291ca4b2934a4e2930a4a2940a51293ca532948a552950a562960a572964a5b2968a5c2978a5d297ca602984a662988a6316d8a64fffc5b72994a6829a4a6b299ca6c29a8a6d29b8a7029c4a7229bca7329d4a7429dca8029d8a7829e4a7b2a10a7a29f4a7f29f0a812a0ca8529f8a822a18a872a20a8d2a24a8a2a2ca8c16eca8efffca902a48a8f2a50a912a58a952a5ca932a64a982a68a9c2a7ca9e2a74aa02a90aa52a88aa12a8ca9b2a98aa82aa4aac2ab8aa72ab4aaa2aacab22accaaf2ad4ab02ad8ab12ad0abb2ae4ab82ae85bcfffcab72af0abf2af4ac22af8ac12b0cac52b10ac02b20aca2b24ac62b1cacb2b3cacc2b38ad52b34ad02b48ad12b4cad82b68ad42b5cad62b64adf2b70add2b6cade2b80ae32b8bfff2b90ae52b84ae72b98ae82ba4aea2bacaec2bb8aed2bc4aef2bd8af02bd0af32be0af52bc8afa2bdcafb2bf8afc2be4afd2c00b072c04b022c0caff2c14b062c28b082c10b092c2cb0c2c34b0e2c48b102c44b0f1658b19fffcb222c50b162c4cb152c68b182c74b172c6cb1e2c84b1f2c80b232c90b252c70b282c98b292c9cb2a2cb4b2b2cb8b2f2cc0b352cb0b312cc8b372cccb362ce0b342ce8b392cecb3cfffcb3e2d10b3d2d00b482cfcb412d14b422d18b432d30b4a2d1cb492d34b4b2d38b4f2d44b522d4cb542d40b562d54b572d60b592d68b5d2d70b5b2d78b622d90b5f2d84b632d80b662d94b6a2dbcb682db05c5fffcb6b2d9cb692db4b6e2dc4b702dd0b732dc8b762de0b752ddcb7b2de8b7e2de4b7f2df0b802df4b832e04b842e1cb882e08b852e18b8a2e2cb8c2e38b8d2e24b8f2e4cb912e50b922e54b96fffcb902e5cb982e68b992e6cb9d2e70b9e2e7cba12e80ba92e90ba32e88ba52e9cba82e98baa2eacbad2eb0bb12ec8bb32ed4bb62edcbb92eecbb42ee0bba2ef0bbd2efcbc12ef8bc02f08bc42f1cbc816f8bc32f17fff2f18bcc2f24bcb2f3cbca2f34bd12f40bd22f4cbd52f38bd62f5cbda2f50bd82f70bdb2f78be02f74bdf2f8cbe22f84be42f94be72f98be82fa4bee2fb4bf12fa8bebfffcbef2fb0bf02fc8bf32fd0bf62fd4bf72fe0bfc2fe4bfd2fecbfe2fe8c003004c033018c043014c09301cc083028c0b3034c103030c0e3044c0f3048c13305cc143054c163060c193070c1b3074c1e3068c21307c5c8fffc5b93088c243080c28308cc2530acc2e30b0c2d30c4c3230dcc3030d0c2f30e4c3530e0c3330d8c3a30ecc3d30f8c4030f0c3f3104c423110c433118c473114c49312cc4c313ffff31285c63120c4d3140c4e3144c55315cc543160c5a3164c5b3158c5d3170c63317cc5e3488d233494c60349cd2634a0d2434a4d2b34a8d2d34b0d3634bcd2e34c4d3034d0d3334c8d3534dcd3a34e0d3934ecc611710c6234f3fff34f4d3f3500d3e3504d423514d433510d463520d473528d493530d4f3534d4b3538d503548d513558d533550d593554d57356cd583570d5a3580d5e3588d5f3584d66fffcc65358cd673574d653590d6935a0d6c35b4d6f35a8d6e35c8d6b35d4d7135ccd7635c0d7835f4d7735e8d7435e4d8335ecd7c35fcd7e3604d823610d803620d85361cd8a3618d893638d8b3640d8f3634d8c31905c73647fff364cd963650d923668d95365cd983664d9b3670d9d3678da13680d9f368cda53690da23698daa36a0dac36b8dad36acda9369cdaf36c0db136c8db336d0db536d8db836dcdb9fffcdbc36ecdbf36e8dbd36f8dc1370cdc0371cdc53708dc43718dc83724dca3734dcb3730dce3758dcf3740dd43744dd2375cdd5374cdd83768dd93778ddb377cddc3774de1378cde03790de93788de73794c661724de6fffcde837a8c6837b4dec37bcdeb37c8dee37c4df337c0df437dcdf537e0df937d8dfa37ecdfe37f0dff37f4e003804e023810e05380ce09381ce0a382ce063834e083830e0e383ce113843fff3848e13309ce163854e1d385ce143860e193868e1b3880e1c387ce213878e243894e22388ce2638a0e2938a8e2b389ce2c38b8e2d38bce3138c0e3338c8e3438d4e3638dce3938e0e3a38fce3b319c5cafffce3c173ce3d3900e4238f8e433904e443914e463920e49391ce4a3930e4d3938e4b393ce563950e503944e52394ce583954e573964e5a3974e5e397ce5c3998e5b3980e61398bfff398c5cb3994e673990e6839a4e6d39c0e6b39a8e6c39cce7539bce7439e0e6e39c4e7239e8e7639f0e8239dce8139e4e7b39f8e8039f4e8739fce833a10e863a2ce8c3a24e883a34e8e3a3ce853a28e913a48c691733fff3a4c5ce3a50e903a54e9b3a60e9c3a58e973a64e9a3a80e9e3a7ce9d3a84ea33a98eaa3a90ea23a94ea73aa4eac3aa0eae3aacead3ac8eaf3ac0eb13ad4eb73aeceb43ad8eb3fffc5cd3ae0eb93ae8ebd3af8ebc3b04ebf3b00ec23b0cec53b10ec73b18ec83b24eca3b2cece3b34ecf3b40ecc3b48ed13b4ced63b50edd3b5ced53b60ed93b7cedc3b68ede3b84ee03ba4ee33b88ee53b6cee431a85d23babfff3148ee63b9ceeb3ba0ef23bb0ef33bb4eee3bbcef43bc4ef03bd4ef63be0ef93bdcefe3bf0efa3bf4eff3becf003c04f043c08f053c0cf073c20f093c28f063c2cf0c3c34c6b3c3cf0e3c48f13fffcf103c44f163c54f173c64f213c50f1f3c68f1b3c70f183c74f1e3c90f203c9cf223c8cf253ca4f263ca0f2a3cb0f2b3cc0f2d3cbcf2e3cc8f343cccf313cd4f363ce0f373ce4f3c3ce8c5316f4c6cfffcf3b3cf4f3e3d04f433d00f443d08f473cfcf453d20f4a3d24f463d2cf4c3d34f4f3d38f513d40f523d4cf543d54f593d60f573d58f5a3d6cf5d3d78f5c3d7cf603d90f61fffcf6231b4f633d98f653d9cf6a3da0f693dacf6d3db8f6c3dbcf703dc4f773dc8f743dd8f783dd4f733de8f7b3df8f793df0f7d3e04f7f3e18f833e00f823e10f883e1cf853e2cf8d3e24f8e3e30f8a3e3cf9231c05d01757fff3e54f913e50f963e4cf903e60f993e74f9a3e70f973e80f9b3e78f9f3e84fa43e88fa83e8cfa53e9cfad3e98fa93eb0faa3eb8fb03eacfaf3ec8fb13eccfb43ed4fb63eeffff3ee05d13edcfba3ee4fbe3efcfbc3ef4fc03f04fc23f14fc43f20fc33f1cfc93f18fcc3f28fce3f34fd03f44fcb3f3cfd23f5cfd33f58fd43f64fdd3f68fdc3f80fd53f60fdb3f7cfe23f98fe33f84fe73f78c6e1753fff3f94fe431bcfe83fa4fea3fb0feb3fb8ff03fb4ff33fbcff43fc4ff23fd4ff63fe4ff83fecff73fe8ffc3ff8fff4000ffd4005002400d00440150064029008402d009403100e31c7fff403500f401d0104051011404901340590154061017406501b407501c406901f408102140790234089025409902740a102440a502b40b502c40b902a40bd03040c503340c903540e503740d103640f103831fc5d317cffff40e903d40fd03b40f9041411504441010434119049411d042412104a413504e413104b413d05041510514149056414d0584155057416d05c416505a4175060417905f41845d8418bfff4195063419d064419906841a906b41bd06c41a507041b906d41c507441d507641dd07841c907941cd07a41f107b41fd07e420107d420908142110834215088421908b421d089422908c423508e423cc7e17b7fff32090924241093424509442550974259098426509b426909e427109d427d0a042850a2428d0a442950a642a10ab42a50ac429d0aa42bd0ad42b90b242c10b142cd0b642dd0b5fffd0ba42f10b431cd0b842f90b943050bb42fd0c0430d0c443090bd43150c743250ca43210cb43190ce43350cc433d0d1434d0d243510d043550d643610d743690e5436d0dc43750df43790d943810e143890e331c85eefffd0e643910e743a10e943a90eb43b50ec43bd0ee43c10f243cd0f543d10f143e10f743ed0f943d90fc43f50fa43fd10343f9101440910044211044419105442510a4431107442d10dfffd10e443d111444911444651104455113445911a445d11c447511e446111f446d120448512244911234495126449d12a44a112944ad13144b112e44b512f44c113344d513244d113644dd13944e113b44f0c8117c113a320113d44fd13efffd142451514145011434511146452114a452514b451d14f453514c45491504539151454d1564551157455515a456115b4571159457515e457d1614581164458d162fffcc83459516745a1169459916f45a916c45ad17045b916d45c917345c517545d917445ed17f45e517845e917745f1180460517e460d17d461518246111874621186464118b4629189463118d464918f32105f5fffd18e4645196464d1954661194465d19a4671199466d19d467d1a146991a246791a346911a546811a746a51ac46a11aa46bd1ae46d11ab46c51b046c91b346b51b546dd1b846dbfff46f11ba46fd1bd47011b947051c246f91bb470d1c447211c747351c547191ca47251ce472d1cc473d1d047451d347511d247551d747591d847651dd47811db47791dc47691df47891e147911e5479d1ea478cc8917c45ef47affff32151e647b11e847b91ef47a51ed47c91f347c11f447f51f147fd1f647dd1f847e51f547e91fc47ed20047f9202480d205480520648112074825208482920e482d20c17d0c8bfffd20d483d211485d2164851218484d21b48492104869215486521d487921c487d22048852284889224488d22948b1226489522b48b522f48c122a48b922748c523448d523248cd23648e123948dd23e32185f2fffd23a48ecc8748f523f4909244490d23c4919248491524f492524a492d24c491d24d49392504945254494d255495d2524961256496d259496925c497525e498925f49852604993fff322926349b526649ad26549b926849b126f49c527049c927549cd27449d927749e527b49e927849fd28049f128149f528349f92824a112854a2d2864a352874a212894a2928c4a412914a5528e4a5d29a4a60c8d17dbfff4a6529b4a5129e4a5929c4a7d29d4a812a24a912a34a852a84a9d2a54aa92a64aa52ab4ab12ad4ab92b24abd2b04acd2b54ac52b94ad12b84afd2be4af52c34b092c14b112c0fffd2c64b153b44ed53b74ed93b94ee13b34ef53ba4ef93bb4ef13bf4f013c54f053c44f093c34f193c74f213ca4f2d3cc4f253cd4f393cf4f453d04f493d44f4d3d54f693db4f593dc4f5d3de4f7d3d94f812c832205f8fffc5f74b28c8c4f753e14f893e44f8d3e54f993e94fa93e74fad3ec4fa13ef4fc13ee4fb53f14fc93f34fd53fb4fdd3f44fd93f84ff53fa4ffd3fc50094034fe54004ff94065013fff50145d7501cc744b1d40c5021409502940b503940d504540f50414175049413505141550594185069419506d41c508141d50854275079422507d4285091426509542350ad42950b142d50b943050bd4314b2cc8f17effff50d12c950c943350d85d650d543850dd43950ed43a50f943c510143f511943d511144151214435109447513144a5125445514144b5135451513d44e515145651494555171457fffd45951605db4b3545a517945d516d460517d461518946551a946451b146651ad468518d46751a546d51b946f51cd47051c547651d147851c947751e547551f947a51ed48151fd480520d47d520948452152cc32405fc4adbfff5219487522d488522548a523548c523d48e5241496524d497524949152554945265498528549a526d49d52714a0527949f52914a2528d4a652a14a752a94ab52b14ad52b92cf52a54b052bd4b352c7fff52e14b252d14b752d54b952e94bb52f54bf52d94bc52f94c053094c553054c353114c753194c953214cf53294d053354cb534d4cc53454d253614d753514d553594d953714da4adcc261657fff151d269499d4de536d4dd53854e353814df53894e553994e753914e953a14eb53a94f053b54f353b14ee53bd4f253d14f153e54fa53d54f653ed4f853f54fe54054fc540150717e52ce53fd502540d506541128ffffd5055429509542150b543150e544150f544950d54455135455516545d514546551a5471518547d51b5475523549951e54895275495524548552b54a152a54b952954c126a2f64545323bfff17e92d254c552c54bd53354d953254b553454dd53554e153954e953c54ed53d54f95405515543550554654fd54855095445531547552d54a553554f554554e554155255505dafffd555554d2d5555955855655572eb955a556d55c557555e558555f5581562558d564559556755ad56a559956855b556955b156e55bd57055c557455cd57755e157555d957a55e557d55f957b55f157f4b44c9117fbfff4b4d580560958356055855621584562d586561d589562958d563158e5641591564d592563d59856515995679596565d595566959f567159d56815a156915a356955a6569d5a2fffd2d056b15a956ad5a856b55aa56bd5ae56c55b356d15b256d55b656dd5b056e55b856ed5ba56f15be57095bf57055c057155c6571d5bd572d5c357295c857315c957395cd57415cf57455d2575d5d557512d4324c6024af3fff57655d357615da576d5de57595dc57755df57895e057915e357855e5579d5e657a15ee57a55ea57ad5ef57c95f057cd5ec57c55f457dd5f557ed5f657e15f957f95fc57f52d657e95ff5805600580bfff580d6045819605581d6085829609583160d582d610583d611584960e584d6185851615585d61a586561b587161d587961f58816235885624588962558a5627589962a58a162b4aecc2a1664c9558b52d7fffd62f58b163058c563258d163358b963558dd63958f163658e963b58e1642590564858f563e591964359016455911647592564c593564b592964e59456525941653329d2dbfffd64f595d65859516555965656596965b597165d598165f5979661598d6625995664599966e599d66b59a566a59bd66c59c166d59c567359c967559d167959d967b59dd67a59e167d59f167e59fd2d832485fdfffcc964b696815a016825a0d6855a116875a1968a5a2568b5a2168f5a3568c5a4d6995a396905a496975a556945a616965a6969b5a7169f5a8169d5a796a15a896a95a996a35a97fff5a916ae5aa0c764b756a75aa96ab5ab16b05ab56b25add6b55ac56b45abd6b85ad96bb5afd6b95acd6bc5af56be5b016c15b116c35b196c55b1d6c25b216c95b316ca5b2d6d05b356d15b3d6d25b516ce4b64c971767fff5b596d84b716d55b5d6d95b4d6db5b716da5b756df5b796e05b856e25b916e55b996e95b9d6ea5ba16ec5bc16eb5bbd6ed5bb96f35bc56f65be96f75bc96f45bd56fb5bf16f8fffd2de5be57015c0d6fe5c096fd5bfd7005c217055c1170a5c1d70b5c197095c3d7105c357115c397145c497135c557175c697185c757205c6571b5c717165c7d7215c797235c897245c997255c9d72b5ca12df32b4616fffd7295ca92e05cb172f5cb572e5cc97305ccd7315ce17345cdd73a5ce573b5cd973f5d0973c5cf573e5d0d7405d057445d157475d197495d2174c5d2d74e5d3d74a5d357515d4ffff5d412e65d497555d517565d697575d6575c5d6175d5d817615d7d75b5d897635d917655d9976b5d9d7685da576d5da976f5db17705dc576e5dcd7745de97755dd97725de17775df577b5de577f5df177e4b9ccaa1804c945e05784fffd7885e097835e197895e0178a5e1578c5e2d78d5e4178e5e457935e497945e6178f5e557975e597995e6979b5e7179d5e8179e5e8d7a25e857a45e7d7a55e9d7a9fffccae5e997aa5eb57ab5eb97a85eb17b15ed17b25ebd7b35ed57b65ee97b85efd7b75eed7b95ef17bd5f097c15ef97c05f0d7c45f197c75f157c85f257cb5f297cc5f397d05f3d7cd5f457d25f517d35f552e432a061732bd7db4b897d6fffd7d85f5d7da5f757dc5f817e65f797df5f917e15f897e35f957e85f9d7e95fb57ea5fbd7eb5fb17ee5fc17f45fc97f55fc57f35fdd7f65fe17f95fed7fa5ff0ca9fffd7fd60012e160057ff600d8045ff98056021806601d809602980b6039810603580f6031812605d814604581660558186069813607181d6089819607981b6085825607d820609182860a582d608d8274ba8cab1867fff32c12e860b182a609982f60b983160d183260c183360e583560d983760e183a60ed83c60f983f60f58436105842611184061158466121847612584c612984b613984d6141855fffd2f232c584f614d851614985761658586169856617985d616d85c619185f61818626185865618d86661a586761ad86c61a186a61b587061c987361c586e61d586f61d187761d987b61e187961e987c61f92ee32b061a32cffff62012ec620988161fd88362118856221887622588b622988c621988d623d88e624d890624589462498956259897626589c627989d62618a0626989f62898a1628d8a86293fff62ad8aa629d2e9626d8a562b18ad2ebd8b062b98af62c58b862cd8b262d98b962d58bb62d18ba62dd8bc62fd8bd63018c262f98c563058c6630d8c863118c763258ca632d8ce63358d463618d6634d8d74bb4cb217798dcfffd8d5636d8d963758da638d8de63858df63818e263918e5639d8e663a18eb63a58ed63c58ea63b18ee63bd8f063c98f363d18fd63d98fe63f18ff640990064059036411905641d9086425906fffd90a643590b643990f6431911644d9126451910645591b6459917646191e6475919647192069119266919a45691da486925a4a692da4c693da4d6945a526939a556951a536965a5064952f031d45dd649ffff64a1a5764a5a566975a5f6961a5a6971a5b6979a606985a62698da656999a676991a6869b5a6969b9a6a69bda7069ada7169c9a7569cda7469dda7669e1a7969e9a7c69effff64a9a7d69f992c69fda81647da806a0da846a25a866a09a886a1da856a2da8c6a45a8d6a29a906a3da966a49a936a39a976a51a996a69a9b6a61aa36a75a9c6a79aa06a85aa26a7daa46a95aa66aa192b4baccb6177ffff64b59306aa5aa76aa9aad64bdaac6aadab06ab9ab46abdab16acdab56ac9ab96ad9ab86addabb6ae9abd6af1abf6b0dac16b01ac56b09ac76b11ac96b21ac66b2dacd6b29acc64bbfff6b3d9336b41ad16b3991a6b4dad26b59ad46b55ad76b61adb6b65ada6b79add6b71ae06b85ae46b7dae56b89ae36ba9ae86ba5ae66bb5aee6badaec6bd5af16bbdaf06bcdaf66bc9af46bddaf964c92f132dc618fffd9314b8daf864f99346bfdafa6bedafd6c05afe6bf1b056c01b066c09b076c21b046c0db096c29b0e6c31b0b6c35b116c49b0f6c4db146c6db156c59b186c5db1a6c65b1c6c7593664ddb2064e3fff4b95b1f6c79b226c91b286c85b256c99b236ca5b276ca9b2d6cd9b2b6cb9b2c6cc1b336cbdb316cd1b326cddb356cedb386ce9b3e6cf5b3c6d01b3f6d15b416d25b426d0db476d1993a4bbcc7d1773fff49018d063318d16d41b446d29b486d2db4f6d31b536d35b526d45b4e6d5db546d55b566d65b5a6d61b5b6d79b5c6d85b5d6d7db606d8db646d95b666da1b676dadb6a6db5b6e4bcd93564e59406dbdb6c6da5b706dc7fff6dc9b736dd1b776dd5b796dd9b786de9b7b6df1b7d6dfdb7e6e01b826e0db846e19b856e05b886e1db8a6e3db8c6e39b896e35b906e49b916e51b936e69b9563492412ec051d4bdbfff64edb974bd5b966e61b996e6dba26e71ba06e75ba16e99ba46e7db9e6ea5ba36e95baa6ea1bab6eb9ba76eb5bac6ec1baf6ec5bb56ecdbb66ec9bb86eddbb96ee9bbc6eeffff4bd1bbd4bdd93d6f09bbe6f05bbf6f01bc36f15bc66f1dbc86f25bc46f2dbca6f31bce6f3dbcd6f41bd36f45bd76f55bd46f59bd26f71bd86f65bdb6f69bdf6f81bde6f85be26f8dbe46f9dbed6f959414be4cb5186ffff64f194264fd9456fa1be66fa5bec6fa9bef6fc9bee6fadbf46fcdbf06fc5bf56fddbf66fe1bfb6fe9bf96ffdbfc7001c027011c016ff9c037015c077021c0b6ff5c0a7031c10fffd9476519c0e6539943703dc0d7045c137049c147025c187055c16706dc177069c1c7065c1d7079c1f7081c217095c237091c227099c29709dc2870a9c2d70adc2c70cdc2e70c9c3070d1c3570ddc31653d2f832d061c4bf3fff651195070e9c3b70f0cd370e1c3670e5c3e7109c3d7101c3f7111c437115c46711dc417125c4c7121c4a7135c4f7141c4b7149c537139c567145c577175c5a716dc547173fff32e12fd6545c5e7165c557181c61717d9527195c66718dc627191c6771a5c6871a9c6b71b1c6f71c5c6d71b9c7371c9c7771c1c7471d9c7571e9c7871e5c7b7201c7d71f9c7c71fdc827211c85720d9534beccba1874cb94bfbfff7219c896555c887229c8c721dc8b7235c93723dc927245c8e7241c957259c94725dc987265c9b7269c9c727dc9e7275ca07289ca5728dca17299ca472a5ca772adca832f3fff72b19584be9cad72b9cb072c9caf72c5cb372d5cb472e1cb672e5cb772e9cbe72edcbc72f5cbf730dcc07311cc27305cc67315cc87325cca731dccb733dccc7335cd07339cd47345cd57361cd76551301334061f30099234a4bfff7349cda6489cdc7359cd9736dcdd7379ce0737dce27399ce373a1ce4739dce573a5cea73b1ceb73bdcf273b9cf17385ced73c1cf373d1cf973d5cf673ddcf873ebfff4bfd9566569cfb73f5cfe2ffdd047401cff7405d027415d03741dd067421d0b7429d097439d0d743dd157445d0c7441d127451d197459d18746dd1a744dd1c7479d177475d1f7489d20748dd2674859594c00cbb1883fff4c09948655d95c749dd2474bdd2974a9d2b74a1d2c74c1d2d74b9d3274c5d3974e9d3374d9d3474edd3874d5d3c74ddd3e74f5d3f7509d417501d437515d477519d447525d486579d4a4c1bfff6581d4d6575d4c7541d53752dd4f7545d527555d567551d587569d577571d5e7565d5b757dd5d7589d607585d647595d6775a5d66758dd6a75b1d6875add6e75b5d6f75c1d7175c9d74656d30f3260600fffd95f658596275cdd7875d9d7a75d5d7e75edd7975f1d7d75fdd827601d837615d817619d84761dd8e763dd887629d95762dd8d7631d927641d897645d937659d987651d977665964766bfff659d9637671d9e766dda27699d9f768dd9d7685da47695da776a5da876b1dae76a9daf76b5dab76c1db176c9db376d1db976d5db676dddb876e9dbb76f1dbe76fddc47701dbd770ddc677159694c44cbd187bfff77093127705dc77735dcc7729dc8773ddd37741dd1772ddd27739dd67755dd47761dda775ddd9776dddd7789ddc7779ddf7785de07791de577a1dea778dde6779ddeb77b5de9fffd30377b1df077c5df577cddf477b9df677bddf777e1dfa77e5dfb77f5dfc7801dfe7809e067811dff781de057821e097805e0b7829e037839e0d7849e107831e0f7855e137845e14785de1f7861e1665a131333506216597fff4c419667869e19787196a7875e1e7881e217889e24789de237895e2678a1e2a78a5e2b78b1e3078b5e3178bde2e78d1e3278cde3678e5e3578dde3878ede3d78f1e4078fbfff4c5197865dd9797905e3a78fde437919e427915e4d791de487925e4b7941e537929e51793de547931e4e7949e55795de607959e5a7961e59796de5c7975e5e797de617989e637999e64799de6579a197b4c54cd517fffff4c5d97c65e9e6b79a9e6979c5e7079b9e6f79cde7279d1e7679dde7579e9e7979ede7c79e1e7e79fde7d7a09e807a05e837a11e867a15e887a29e877a31e8d7a25e8b7a3de90fffde944c6997d65f9e927a39e917a4de957a5de997a61e9a7a6de9c7a75e9e7a85e9f7a89ea07a8dea47a99ea87a95ea77aa9ead7aadeb07aa5eac7ab9eb27acdeb17abdeb47ad5eb77ad9eb97ae1ebe65fd318334462516fffff7aedebd4a4dec07af1eba7b09ec17b0dec47b15ec77b25ec87b19eca7b2decc7b35ece7b3ded17b41ed27b4ded47b59ed57b5ded87b65edb7b69edc7b75edf7b79ee27b9bfff188dee07b95ee47b9dee34c71eec7b85ee97badeee7ba9eed7bc1eef7bcdef57bd9ef17bd1efa7bc9efb7be5ef77bf5ef87bf1efe7c09f007bfdf037c05f097c11f057c19f077c21f0a7c2df0f7c319814c6ccd71701f0efffc5e031e530b7c519837c35f107c4df157c5df167c49f197c6df187c69f1d7c71f1f7c85f1e7c81f227c8df267c95f247ca5f277ca1f2d7ca9f2e7cb1f2f7cadf327cc5f301904cd26611319fffdf337cd5f367cd1f387cf1f407d05f3b7ce5f3d7d09f3e7cfdf437d11f467d1df457d21f497d2df4c7d29f4f7d39f517d35f527d51f557d41f537d5df597d59f5a7d71f5b7d75f5f660930431dc5e16629f5efffdf586615f624c75f607d95f617d920d58359f6783620d983720d783760db836a0de837e0e0838e0e583860e283920e9839a0e8839e0ea83b20eb83b60ee83d60f083bffff66020f14c5998683c9f667da20f383da0f783fa0ff8402101840a103841a1048416108842610a843210b841e10f843a10d8446110844a1148466113845a115847211a846211b847a117847e1287da598e4c78cd91707fff7dae1207da8c9a849d98784b612984c612b84aa12f84ba13084b213384d613284de13684d213884e613a84fe13c84fa13d84ee14485021428546145852214985061438542147fffdf6c8554c9c63ea1537dba152855a1578562154856a1598572165857a15d857e160856e1638592162859a161859e16b85a216a85a616c85ba17085ee16d85f217e85c617285fe17a85e618185f5f6f662131f32fc622fffdf6d7dc198c7dc6180860e1827dde184861618b861a188862618a864219186321878636193864a18e865218f866e195865a19a865e1a2868e199869e1a486961ab86a21a686a7fff7dc99897dd1f7586b5f7686b21ae86be1aa86c21b186ca1b386d21b686ee1b786e21b586e61ba86f21bf870e1bd87021be87321c4870a1cd873e1cb873a1d187421d2874e1d587621d4875a1da7de998b4c80cda1893fff67261d7876df738765f7c877e1e087721de87861e2878e1e487961e787761e8879a1e987b21eb87b61f487d61f787da1f887e61fa87ee1fc87fe1fd87fa200880a20188122056733fff880df7b7de2206882220d881e209882e20a884220c883e214885620e884621f885a21288762208892222888e21e889a22188aa225889e22888b222988b622e88be23788c223188ae23588c9f796729338337062779b3fff18113217df5f7e88da23988cdf8088e223a88ee24688f623e892624788d223f892a24d892224f892e24c894224e894e254895e2518956252895a258896625a896e25c89753227e0ffff1819f817e1e25f7dfe25e8982261899a267898e26289a227489be27089c6272899227589ce27889da27989ea27b89f2277899623c884e1ea870619885be14684760f489f627e89fe2827e119ce4ce4cbe189a281fffccc07e0933c7e1a2838a162808a1a2848a262878a2a28d8a2228f8a2e28c8a4228e8a8229a8a622918a7229b8a6629d8a7a2a28a7e2a18a8e2a58a9e2a48aa62a68ab22ab7e1533dfffe2a831ea2aa7e222b08abe2ae8ad62b18ab62b28ace2b78ad22b68ae22b98b0a2c18b0e2ba8b162c68b122c78b2a2cb8b222c98b362cf8b462d08b322ce8b562d28b522d38b5a2d78b61f8d674133a330c628fffd9cd4ced9cb7e25f908b6a2dc8b662db8b762de8b7e2e28b8e2e18bb22eb8b822ed8baa2ef8bba2f08bca2f18bce2f78be22f68bd22f58be63038bea2fb8bf22fd8bfa2ff8c03fff4cf99d265adf8b7e3e3018c0a3048c1e3068c163098c2e30a8c4e3088c5230c8c563188c663168c6a3178c7231d8c7e31b8c8631e8c8a3208c8e3258c923268ca23278ca632a8cb232d8cae32e7e399d14cfccd818fffff4d01f914d099d48cbdf938cc23328cc63348cce33c8cd633d8cfe3408cfa3428d123468d063498d0e3478d223458d2e34d8d2a34e8d3234f8d423518d4e3558d4a3568d52357fffd9d64d0d3257e2a3588d69f958d6635c8d6e3658d7a35d8d9a3678da636b8db23688dc236a8db636e8dbe3728dc63748dce3768de23758dde3798dea37b8df63818e0237e8df23828dfe3848e15f9267d9341336c6408e19f968e3a38363de387fffe38f8e463908e4a3938e563948e5a3988e6639a8e7239b8e5e39e8e7e39d8e8e3a28e823a18e963a48e9a3a78eaa3a88eae3ae8ea676a8eb63b78eb19cf8ee63affffdf998ec23bb8ee23bc8efa3c08f063ba8ef63c38efe3c68f263c58f0a3c48f1e3c88f2e3cc8f2a3cd8f3a3d18f3e3d48f4a3d09d9a3d38f563d68f5e7689da67678f623d99dae3e07e518f54c98c9b183ffff65b05e37e5df988f863e58f8a3e38f9a3e78f923e88faa3e98fae3ec8fba3f08fbe3ed8fc63f28fda3f38fd23f58fde3f98fea3fd8fee3fc8fe23ff8ffa4099006400900a40afffdf9a674c6097e7640d903240b9042411904a40f9062413903a4199052415905a417907a41a906e41c907641f9086422908242890964239092426909e42990aa42b90e643290ce43590d276c90d9f9b675534433785e4fffdf9f7e71349649064390de43890e9fa190ee43c90f643e91024449106443910a43f9116446912244a912e44c9126447913644e9146450913e76d914a76e9152453918245b9173fff17953477e79fa27e8e45e6762467917e4629176465919246191aa468918e46691a646b91b646c91be46e91c247291d647191e247391da47791e647491ea76f9dc27729dc67759dce7749e4247c7e819d74d20cdf190bfff4d1999062a647b9211f37921648a921a7769dde4879de677d9de277c9dee77a9dfa77f9e067809e0a7839e167849e1a7879e2e78f9e227899e467929e4e7949ee27959e5a7b94d93fff7e9598d922648c922248d922e79767667989e6a79b9e727999e7679f9e867a09e7a7a29e8e7a89e927a59ea67a79eaa7a69eb67ab9eb27bc9ec67baa02a7ae9eee7af9ed27b29ec27be9245fa767cd3453374644fffccc14d2996d7e9a496924248e925248f924a4979efe7c29f127cb9ef67c69f027c39f227c19f267cc9f1e7ca9f4a7d19f167cf9f527ce9f427d39f367d79f5a7d59f627d99f6cce04d87fff67724939261fa49266495926a49c926e7dd9f6a7e19f8e7e49f967e29f9e7e89fa67ea9fae7e69fbe7ec9fca7ed9fd27f19fce7f09fd67f69fe67ee9fee7f89ff27fa9fde7fda02e49e7ead9db4d34cc218a7fff14785e917085e817885e6180c605181c60b18a860c18b062d18b862b18bc6301924645191c6311920646193464a192c64c193c65319546511938652195c6581964650197065bfffc65418cc60a17b05c31668571152051f13d84cd129047b114842910003d70eb83850d703330c282e10ae028f099823d08501eb070819905c014704780f503300a301e805100a28009ffa80d9275fa867c934b3358656fffdfa967d24a0928dfaca00a49f928a7ffa00e804a00680ea01a80ca03e810a05a813a046812a052815a05e818a06681aa07a81ba07281da08281fa09a822a086823a092825a09ffff7ea9fad92924b09285949a0a282aa0b24ada0b682ba0a6834a0be835a0ce836a0e2837a0e683aa0f283ba10683fa0f683ea102842a112843a116846a122847a12684aa13684ca12e850a13a4a57ee99f74d8cce2196bfff67d5fb692c64b392ba854a13e4afa146853a14a85ca156856a16285fa176860a17a861a18a864a19a863a1a2865a19e870a1a686aa1ba86ba1b286fa1b6872a1d2871a1ce877fffe4b4677e4b292e68757ec2876a1e287a92d687ba1f2879a1fa87da1fe881a21e885a222886a22a889a22e88ca23688fa23a890a246892a24e896a25e899a252895a26289aa27689ca27a89f92d9fb767e1365338c66afffcce57ebe4b767ea4bd7eba4b892ea4bb92fa89b92f28a0a2868a2a28e8a6a2968a4a29e8a8a2aa8b1a2be8aea2c28b3a2ca8b6a2de8b4a2d68baa2ee8bca2fa8b8a2e68bfa313fff67e64c03281fb8930e4c47ec64bf93064c2a3024c7a30e8bda3168c2a3228c6a3068c7a3268caa3328cba3368cfa33a8d0a3468d7a3668d8a36a8dca36e8d3a37a8e1a3768e0a38a8e3a37e4c57f019ff4d98cf919a3fff7eedfb967819fe93224c9932a4cf7ef24cb931a8e6a3928e5a39e8e9a3a28eaa3ba8eba3b28eda3c28f1a3d68f2a3ce8efa3da8f8a3de8f4a3ea900a3f2902a3e6903a406904fffda006775fbe7ef5fbf935e4d693664da93624dca416908a41e906a42690ea42a90ba44290fa432911a436912a44e914a456917a462919a45a91ba47291aa47691fa47a920a4ae922a48e9219379fc2686d3623384669936ffff7f11fc14da64dda49692aa4b292da4ba92fa4a6930a4ce934a4c6932a4d693ba4da938a4de939a4f693ca4ea93ea52293fa502945a50a941a50e944a51a94ca526947b7e9fc8fffe4dfa529305a539fc5a55294ba5564e2a55a957a54a953a56295aa56695da57a963a56e95ca582961a58a95fa596966a5a2964a59e96aa5b6969a5ae96eb88296fa5c696ca5ce970a5f24e17f259fc4d9cce41983fff6805fc67f2e4e47f1e4e99382974939e977a5d6972a60697da5ee97ea5fe980a612982a616983a61e98aa61a988a636989a62edf7a63298ea642992b886991b88adf8b7f2df9fffd9fb9395fc37f29fcc938e4e693a2993a65e994a65a98fa656998a66699aa67699ea66e99ca6829a5a6a29a6a6929a7a6aa9a9a6ae9aea6b29afb88ee2aa6b6e49b896e26b7f69b0b92a9b393adfd4680936833ec66efffdfd07f4534c93aa4ed93b29b293b9fcd94024f0a6c69b8a6d69b9a6d29baa6da9bba6de9bca7069bda7029c3a6fa9c2a6fe9c6a7129c5a71e9cfa7429cda7469d2a73a9d3a72536a7f3ffff7f49fe393be4f293d64f194064ffa75a9d4a7569d8a75e9d9a7769daa77a9dba7729dfa7829e1a78a9e3a7969e4a7a29e7a79a9eaa7ae9e9a7ba9eca7b69efa7ca9f0a7dae4ba7ea5027f399de4d3ccc418d6503fffd36b7f929f894229f7a7e69fca7ee9fda7faa00a806a02a7fea04a80ea05a822a06a81ea0ca82aa09a82ea0da83aa10a84ee01a84aa0fa846e4cb94ea15b93ae9cb9cae4ffffd36c9412a147f7ea169416a17a862a19a87ea1ba882a22a892a21a88ea27a8a2a25a89aa2aa8b2a2ba8a6a2da8baa33a8bea31a8caa30a8d2a35b9d6e74b9cee76b936e24b7eea36ba6ea37941dfe7687136e33e866cfffc63733193077f81fe691f650693da50a93d24f393e250b942650c943a50f94365119442513944a514945e5159462516946a519947251d94a251b948252c94a651e94ae52e94abfff33a063894b534e7f865317f8a53394da53294d653094be51f93de4cc929a481916242f901a3dd8ed238b8d8a3398c422e78afa29589b2243886a1f1872219f85da14d84920fba8e2ea0a8e65347f959fd4dc0cfc19ad8fb65318f9fffd94d65c597065bd96e65d997265d199165d5996664d98f664999766d599b66519b266c59b066bd9ae66b59ac66ad9aa66a59a8669d9a666959a4668d9a266859a06875a03676bfff6655973652992163e18cf629987d615182b60097d95ec17875d797355c316e35ae969159a163f58595ed571159b55c954954814f753394a551f145350a94014f62a3ab9dea3b94ddfe866cd3283264608fffcce666d936f7f4dfe994865387faa53994eaa3ca8f6a49a8faa40a90aa3fa906a48a912a4aa92ea4da93aa4cb9f2a4fa946a52ba7aa53ba76a50bb1eea5bb1b489d222e9fbb10cfffffd35266d1fed7fadfec94f253b94fe53da952a55a95aa59a95ea58a96aa5ba972a5da982a62a97aa61b7fea67a97ea63b946e28ba86e78bb22eeebb2748ad2c74b2d22f48fd2d2ec5a9d653e7fb9a044dc8ce71975fd5fffdfef33f537392a9a06a992540950aa659506a66a9a2a69a9aea6aa9c6a6da9caa73a9d2a76a9dea78a9e6a7ba9f2a80a9eaa7da9fea83d2daa7ed36aa82d2cf4b8d373504fffcce967853237f59ff19516546951ea84950ea85aa06a87aa1aa88aa26a8aaa3ea8baa32a90aa36a8eaa4ea92aa72a91aa52a9baa5aa9eaa7748daa6aaa0d36f506d3774b5d2334deba8eaa29529ff0682936d340066f7fcffff93f13517fd1ff2951254e9522551954e55295525559566558955a55b9572557957e55a957a55d958a560958e5619596568959256795aa56b959a56c95ea56995f258295b53757fdffff95f5ff5960657b7fe257e95fe580960e571952e52293e64cd929e47e915642c900e3da8ec63888d7e3368c362e48aee29289a6240885e1ee871619c85ce14a84860f8d422eefaa925857fe59e24d40cc818e937133a9ff6fffdffb7f5e584962e587aa7eaa39622aa6aaa2aabaa86aa5aaa6aa7aaaaaacaabeaadaabaab1aac2ab2aaceab4aad6eceaadee7ab802eccbbc2ecabbc6ef3bbcaeedfffcced7fe93297ffa5867ff2589aada58daaeaab8aaf6590aaeeab9ab0eabcaafeac4ab16ac8ab1eac9ab1aacaab2eacdab32aceab4ae02bc5af17bbd2ecbba8ae79b942e27b7fb503bbdeaed962a00868153743404670fffd9b8681e009802a58c95be58e803aacf963ead5ab42ad1ab4ead4ab5aad9ab5eadaab62adbab7aadcbbd6f18bc66f1abc82f1bbc72f40bc774e1bcff4dfd41f505d42b52cd69da1efffe00c66de00d802e5929646add964e594ab7eae0ab86ae3ab8aae4ab9aaeeab96ae8abbee2babc2e7db81ae54b8beea6bc7af49bb3ef44d56aef8d4b752fd42f4e2d2e7490d556f43abce596803da084dd8cec197bfff688d9ba7ff659b9656597abb25989666af1abcaaf7abdaaf5abe2af4abe6afaabf2afbabf6b00abfab01ac0aaffb80eb04ac2ae05b94b530d4cee2ed55f559d563556d6a35abfffe01067959bd96965a39672b079676b06969eb05ac0eb08ac26b0eac2eb0cac3eb15ac5ab18ac5eb0dad02b19ac76b1bb812e2dd7e6e58b8a75acb8b355cd4bb50cd38f4bad2475aabd06b1a96a6011687d3783420677fffe0137ffe5a4969a5a8804ab42ac7a5abacfab3fad06b43ad12b45ad1eb48ad26b46ad32b4bad36b4aad3ae81ba02ea8b956f42bdaae56bd1ef68bda6f46bdb2f6bbdbaf6fbe4bfff80ce000805a5acac725aa96ba5afad4eb4fad46b57ad4ab67ad56b54ada6b6aadaeb68adb6b6eb81eea7adb2eaab8c2e57ba0af6dbdcaf4abc86ef9bb42ea9b9fae5bb8cae09d6a6f91adbe5b28055a254e28d0319cbfff688603196d25b196e203496c25b596ce5adadc2b71adceb72add2b75addab78ade6b7baddeb7fb9eeb7eadf2b7dba12ea4b966eabd57b55dd616eadd60f582d607580d5ff57efffe03295c19b9805e5b796e65ba96da5bf96f2b7aad6ab1fae06b80ae0eb84ae0ab89ae1eb85ae4ab8ab82eb94babee34b976e7fd6bf5fabb4b5adbb3755bd4cb509d3834b7d23b584be4eb9096f6083688938b34106738063fff68a138c82b25be96ee5c1970ab50ad5ab86ad66b91ad62f94ae4eb97ae56f22bd16f74ae62f70be5af98be5efbbbeeafbebeff531d4d35aed75b5d5d7535d3d74b5d1d743fff682d3538212019970e5c49732b96ae665d1ae6ab9cae76ba4ae7ab9bae7ee33b82ae5cbbdaed1babae85bdc6f1fbe6afe3bd235fdd802f4bd6cb586d583537d43b4e5d2f3493d75efbdae825ce8225a204e3ccfe19b65d0fffe5cfac8e036ace2b37acdab35acd2b33accab31acc2b2facbab2dacb2b2bacaab29aca2b27ac9ab25ac92ba1ac8ab21ac82ba2ae8eba5aea2ba6aeaeba7aea6badb032bacfffe5cdaeba037975abafaeaabb1aee6bb3aeeabb2aefabbcaedab88ad72b3aac46ae9ab02a97a9baa45a8729f3a72a9a1a5e294fa49a8fda3528aba20a859a0c28079f7a7b59e33623bf96bc0974e035689139134086717f625d2fffebc1aef65f7aefebe2af0abc4af1ae36b8d6e31af26f95b8def99b8e2f73bef2f9cbf92fc1bf02fc2bf0efc5bf9b589bf1b587d6c35d9d7ef624d88b5fcd7fb626d89ebc59342014ae365d4aeeffffaf92be3af2abcbaf9abe5af22be7afa6e08afaae83bab2e5abbeeed3bd36f9ebddaf24be6efe7bf23625d7ff5dad6c7588d57f536d4374e4d2ef492dd16fe9b02e5d87f6994b4ae8c291663fff678d37b806a5d797665d597d6bc7af42bceaf0ebecbe76bd3bfaebeebe7efe8be82fc4bfaafedc03b037bfb300cc047035d763601d8ab628d8a76ccdb2f6cadb276c8db1f6c6fffd37767925da97da5dd806e5dbaf32befaf36bedafa2bebafc2eb0b832e5eba1eed6bd3aefcbb536cebe86f77bc9700dbfbafc9d8af602d76f5b3d62b561d4d750fd39b4bdd2536d1c04ebf29772085689938d3414674fffe01d679a038977a525af465f897e6bd5afc65fbaed6bf4afe6bf3b036c13b052fa2ba1afa3bf32fcbbf2afefc04afc7c043015c0db038c0e7014c0ef03ac0f708ac0f3088c21ffff82219e880ea57297ea5e497fabf5b03ec34b046bf797f6c0eb04ac10b0d6e60b406e0eba26ed8bf3aeb2be9303fc05aff0bf3efa5bdd6f4cbc8eefabb5eeb1ba22e5fb8eae0dd80f08eb1765fc8219a274e48d0619d9324666601f97fe600fffeb3bb056bfb9806c16b05ec18afdac19b06ac1dbb6af03bb56f01bc02effbbfaefdc066ff1c10b018c05f01ac0fb041c10308bc2430b4c03f089c2330b04e5208b9783fff6662bfa9832602b072c1bb0dac37b17abcfb17ee0fb07ac60b986eb3bb6ee8abc0afd0c23efa7c10f01bbfcafd1bea2f78bd3ef26bc16edcbad2e8bb98ae39b8436d0c2cac62991e03c66ed32a3274610fffe6708239a29981e573b0866039816c1fb082c22b08ec25b98ef06bd5ef56bd56ed9bd4ef52bd46f50bfcf08dc247094c2c70b7c2d70b6c2e30bbc2e70bcc2fb0dcc36f0dac367fff821ec3866fa5e3981264b981ac24b18ec64b186c87982b0e0c2cf0ddc69b0dec55312bc40b0e2c2eb093c17b045c08aff9bf4efa9bdfaf58bcb2f04bb7aeb5ba32e64b8eee11dd0f1cfb40a6088229a2b4e38d0719d7fff4d5e5774d6603995d259a97165ec97ae5df95ba5e8979e5e6979660998465e2978660b985260f983a6139926648993e64c992a64d9942672993a654994a651994e6c4995a6574e4137afffe6599962671996a08c98365ed971e59e95d654c948e4fa93464a891fe45690b64048f6e3b28e263608cde30e8b962bc8a4e26a890621887be1c68676174852e12283e7742c7e2c899b0a03b679d356331463480fe00167abfff99cebf89976674b09ab12b19701cc17f044c187063c18b066c193060c1a3065c1a7067c1ab06dc1b306bd817604d8bb6a6da976a4da8f6a2da876a0da7f69eda760af6827fff82366759a66655b21acd8b2beeddbc9ef79bfd306fc077046c24b0dfc5f70bdc38f103dd071d0c4b36cfc8871a7c7e762dd81b5dcd6d358bd58b539d4434e7d2fb495daa3155b54e6c581019e94d50cc718c932766f3fff99da69ab19ec69b222c8a99decb1b2d2c8cbadaf59bff2fd2bf5304bbe9aff7bfdaff5c2570c0c2ff0e1c3970e9c43710cc39310ac427108c41f106c417104c5fb273fffda0c99e532d9a86c3bb19a615b236cb0b2cb222b36abd2c88f1fac42f1a8c5ff156c4b710ec39f0c1c25b070c11f01ebfeafd5beb2f7abd52f28bc22edfbae6e8db99ee3eb84b538c9d6d039a720ae68a9393342867882c669dfffe6789bba67aaec26ebb23ec39b242c68aff2f31bc1ef2fbcbaf2dc1d2f2bbcaaf29c31b097c2770ebc3a30eac43f110c44f15dc57315bc56b159c563157cb1f29dca73fff9842c3a80f669b99f265bb0f6cb3b1aacb5b856e909b1aee2bd6af34bc2efafbf62ffbc4530e6c30f099c1c7048c07eff8bf36fb0bdeef5ebcd6f0cbb8eebaba46e68b8fee16dd1b15eb4166a282b5a2f4e54d0d19e7fff9a7a6f0b106c3cb2dacb8b5f2d06c1bb098c3b3111c30b12fc4c3132c4bb141c4d3133c4c7135c4db137c4e3139d8bf6a7dbeb62cdbe36f7dbdb6f5dbd36f3dbcb6f1dbc36efb0a64cefffec8b9a8effeb10acb7b2eac6bbdf3020c12709bc26b072c3130edc6a715fc7ef115c603744c74713adb4b6aac893274d8c7608d77f5b6d637564d4ef512d3a74c0d25f6f9cb16d079bc601c67bd35a332463cfffd397824267e99f667f99eeb8c9a12bd6b09ec2ab0b2c28b0fac3fb102f30b10ef80bd76f7fbe1ef81bdf765abe0f5ddd95f656d957654d94f652d947650d93f64ed93764cd92ffff824535597aa6a59972680ad6ebfdb0ae6c3b23acbcb116cdbb556d7dc6131adc5831ffb1b3228dd1f1d6dbf36cddaa729ec9db635d8335e3d6eb591d5a353fd45b4edd31349bd9632c6b4126ec82c1a2c4e64d0919ea5c0332ffff4cba041800a69f810d358af5e5c6b00abfeaffec00b006c05be1afd9beab023db67002c093021db57026db4f6fbdc0b6fedc87720dc7f71edc7771cdc6f71adc67718fffd37c333535e7f6603e985e0939b226f4b2f6c91b00ec73b253112b2e713bc6071d3c6aad09c89774dc7f36fddb536abca83659d8c3607d77b5b5d633563d4eb511d3a34bfd25b722c9ded7e9a820b568b5396343067b7ece08f934ffff97265ee986261697c263d98f261298ea63998e263798da63598d263398ca63198c262f98ba62d98b262b98aa62998a2627989a6259892623988a621988261f987bfff82566ed9b1e6a49a0e65f7eca61a97a65c8967e576953652493ee4d292a6480915e42e90163dc8ece38a8d863388c3e2e68af629489ae24288661f0871e19e85d614c848e0fadc972c8b5fe63b82c9a304e68d0b19f2d54824bfffb56ad56c3bed58b55ec93c45b13cc4f7162c58f182c60f161c593167c617187d97b186c62318bda0f682da07680d9ff67ed9f767cd9ef67ad9e7678d9df676d9d7674b113fffb566d088087025b1b6cbeb37304ac31709cc1cf0eec45f13fc59b189c6af1d2c7f7278c89b749dc8f707db7b6acca87663d8eb611d7a35bfd65b56dd51351bd3cb4c9d283687cb26d5b98fa094684537933ac65ffffccef96825f198665ef97ca6409982681998e6659a1665e99866a79a0a6869aa66a89b266a69b2e6ca9bbe6f29b326f89b3a6f69c7a71d9bd671b9c6a7199c627179c5a7159c53fff33ba6f39b366af9a22662990661c97ce5ca9686578953e52693f64d492ae4829166430901e3de8ed638c8d8e33a8c462e88afe29689b6244886e1f287261a085de14e84960fcdd231d4b61271c82cda334e60d111a03fff33c1a10825ad80825ed0b98fed83c09f13eb61ed81c596f82beaf168c5af16ac503169c5b318ac63318ec63f1ddc7731dbc76b1d9c7631d7c9eb1d5cd17344cd0f342ca7f34082e3fffb118ca1667ed0a810ac6fb572cd9cb2f2a2c9e66cfc89f1fec77f1acc63716dc51311bc3cb0c9c283077c13b028bff6fd6beb6f84bd6ef32bc26ee0badee8eb996e3cb84f6b0cd06d829c8209a683937e33c8661fffd380b122bd49c7ec2db0c2c47b12ac4bb14ac7ab142c4fb126c71b1bac74b256c72b25ec70b262d12b25ad10b43ed0eb24ad0cb436d11b57ad86b6aedaab6a6da8b69eda6b69539cfffed85b5826fab452cdeb306c99b1d6c4db0cac07af66bb7ae3ab5dacf2b13abaaac1aa62a6fa91aa1da7d29cba68a979a542927a3fa8d5a2b2883a16a831a0227df9eda78ddd33346b6ca7218265a0f4e04cf3198a667fffe0034dfeb5e827e61b826d39ead82666ad7eb61ad8eb64ad9768cbfff04cc0ab04fdad7054c143051dd2b726dc9374edcc374bdf17750df0f7c2df077c0deff7bedef77bcfffd3834d720449ab6006b13209e9b46687b26ad88b586cbfb38f22cb6c31e1c6c72a3c80f2d0cd2f74fdc9f6ffdb5b6adda1365bd8cb609d7835b7d63b565d4f3513d3ab4c1d2637c4c9fad139bee0b468c53a0343867dfffda0d99a5fdb9993191b1da66ac64f1dec793229c7831e2c8ab22bdd6722dc8bb22fc8c372bc8c7232dca3751dde3777dddb775ddd3773ddcb771ddc376fddbb76dddb376bddabfff68567229b4a6acc1d9fddb37704dc46b0c8c27f0f1c50f201c6431e5c8cf1afc9f37c6ca972cadd4b729dc036d7dabb685d973633d82b5e1d6e358fd59b53dd4534ebd30b499ddeb347b62e68b82d9a324e7cd1019fe09d9c8e098fffd38499ada12b012c09b14f001b1dec78b1eec9bb273782c5bf053c64b195dde7196df1f7cbdf237f3df277f1dfc37efdfbb7eddfb37ebdfab7e9dfa37e7df9b7e582dffff67ad32c80826fd9b42c51b456c79b276cc3b58ecdfc803234b62b348c6bb2a4df2b2ccddef756dcb7704db6f6b2da27660d8df60ed7975bcd64f56ad507518d3bf4c6d2777f5c9eedac9c9209c684d37d33c4664b383fffb396ce1b39b197b3a31e3c663172c6731e7c80b204c817206deaf207c82377dc82f7a6c8277a4de8f7a2de877a0de7f79ede7779cde6f79ade67798de5f796de57794de4ec56b6bad8db593fffc1d709eb3030f0c4670c7c50b283c653235c8371e6cd271b6dfcb7ceca9f77cdd4f72adc076d8dabf686d977634d82f5e2d6e7590d59f53ed4574ecd30f49ade972cdb3a66aa807999c4c20c7c17ae0a08117fff9b4e6d5c6cf1b0c6df1b2c6e31b5c6d31bbc6e71bec6ff7ccc6f71bcddff1badd537d1dea37f4df3f7f7dfdb7fae067818e05f816e057814e04f812e047810e03f80e82ebfff9be60489a2b02bc28b0cbc1e70f4c833146c9ff11dc8e32a8c7ab2d1c7077f8df4f7aade07758dcbf706db776b4da2f662d8e7610d79f5bed65756cd50f51ad3c74c8d27f81acd32dad9c9a0a1685938233d06639a38cf5fffe0a5af626899a35385828ac08c712c57b0bac7fc666c7cdf377fcc71781bc70384ae07b848e11f820e117844e10f842e107840e0ff83ee0f783ce0ef83ae0e7838e0dcd0ffffe0224cae6b09b52c3182e72809bfacc2b632d19b39f2d2c8ded62caa7821dfef7d2dea7780dd5f72edc176dcdacf68ad987638d83f5e6d6f7594d5af542d4674f0d31f49ee11b34db6ce7298299a144e1ccf61997fff4cc6023813ebdaaf72bdb9526bdec1f707caf7f07ac82b078c7a320ec83f118c97f239c97725cc96f25ac967258c95f256c957254c94f252c947250c93f24ec93724cc92f24a4e6ec55b627fff8096daf7f7334ab27ace2cb3b2a6c9f66abc8ef212c7a71c7c66f16ec51711cc3cf0cac28707fc15b02dc012fdbbecaf89bd82f37bc3aee5baf2e93b9aae41b86384cc98ad5d9b6204666fd330327c60e812668c812ffff6706690b292d16b46ac9fc526d17b282d1cc51f14adf5381fe13781dc533873e12784ee1c384fe1bb86de1b386be1ab869e1a3867e19b865e193863e18b861e1820c09c959edfffe0279bded18b297210b1f6ce4b63ecbbca0b2d4cd3edb1e14781cdfff7d6deb7784dd6f732dc276e0dadf68ed99763cd84f5ead707598d5bf546d4774f4d32f4a2e1bf2abb57e6d681299c24cccca21847fff9bf3211829e6ffcb5f2d3c84f261cb5b2dac8f325ecb57825cb73872e1df871e1db2cfe3178c4e30f8c2e3078c0e2ff8bee2f78bce2ef8bae2e78b8e2df8b6e2d78b4e2cf8b2fffe0a39c070a39ac711ec3d70ccc7af264c853236c70b284cab7351e1d384be08b7f9df437a7ddfb755dcb3703db6b6b1da2365fd8db60dd7935bbd64b569d503517d3bb4c5d2738c6cb62db69c9e0bd68d53a2344c67efffe64299b666c9a3e6939a4a6919a526959a5a6b29c0e6da9c0a7009b6e72b9c127059ca27089caa74e9cb272e9d2e74a9d267489d1e7469d167449d0e7429d067409cfe73e9cf7fff9cb67099b726b39a62668990e61d97d25cb968a579954252793fa4d592b2483916a43190223df8eda38d8d9233b8c4a2e98b0229789ba24588721f3872a1a185e214f849a0fde08f2acb63a74d82f1a2e4e84d141a0bfff9d313a582eec849cbeca1b28ecc7b28b0f7b3130fab317824c3e3875e28389fe27b89de27389be26b899e263897e25b895e253893e24b891e24388fe23b88de23388be22b889fffe73180927064c36d1bb59eca8ca06c82b322cecb6d32aae32334ee1e3856e0b77fddf6f7b2de27760dcdf70edb976bcda4f66ad907618d7bf5c6d677574d52f522d3e74d0d29f8a1cb66d919d3e0be68d93a434546844c3a029fffe697af826ae9ad2c7e9ae7804c296ca6c2a2ca7e0a30a6e09b8f2e3c78cae3bf8d1e3b78ece3af8eae3a78e8e39f8e6e3978e4e38f8e2e3878e0e37f8dee3778dce36ffff9cc2707813530a9b76cc6991328bb3aed90cad2db5cd438cee28f87ae14f82ae0077d8debf786dd77734dc2f6e2dae7690d99f63ed8575ecd70f59ad5c7548d47f4f6d3374a4e3d72ddb59a75182fda344e8cd121a066b6667bfff80aaca9b336ccac346ccfc33f0ceb33b23dc997263c8eb306cc17260cb6f302cc07300cbff2fecbf72fccbef2facbe72f8cbdf2f6cbd72f4cbcf2f2cbc72f0cbbf2ee830ec4eb64d9c3fffedb79b83352b596c80cb832aeca17266c903217c7bb1c6c677173c52f121c3e70d0c29f07ec15702cc00efdabec6f88bd7ef36bc36ee4baeee92b9a6e40b85f8f0cc12cea9ad6026666930931e05e7fffecabb2b2cee9aeecc9b346ccbb3b6cf1b3c2cf5b3bed1db3cad1fb482d21b502d3fb4fad3db4f2d3bb4ead39b4e2d37b4dad35b4d2d33b4cad31b4c2d2fb4bad2db4b2d2bb4abfffb6f6d94b5ae6bab48acf3b332cadb20ec54b0cec0aaf86bb8ae3eb66acf6b14abaeac2aa66a70a91ea1ea7d69cca68e97aa546928a3fe8d6a2b6884a16e832a0267e09ede78ee3cf358b50a7558311a384e98d161a15386ffff2b09ae32afcac7170caef2b3e2a32b2cadb8eecadf947cad7945e513943e3df941e50393fe4fb93de4f393be4eb939e4e3937e4db935e4d3933e4cb931e4c392fe4bb92d4e77fffc4831749d43216c7b7268cae3303cb7f23fca1b8f8e31f8a5e1f3854e0af802df677b0de1f75edcd770cdb8f6bada47668d8ff616d7b75c4d66f572d527520d3df4ced29794acd4edb89cca0a4685d38833dc666b172c5bb16acd0fffec85b65acf8b3e6cf4b50edc2b656dc0b6fedbeb79adbcb6eedbab6e6de1b782ddfb706dddb772ddbb76add9b762dd7b75add5b752dd3b74add1b742dcfb73bfffb70ed9ab5a6d44b492cf7b34ecaab206c58b0bec06af76bb4ae2eb62ace6b10ab9eabeaa56a6ca90ea1aa7c69c8a67e976a536924a3ee8d2a2a6880a15e82ea0167dc9ece78ae3272deb77a7538315a374e9cd181a0e646fffd3a980a2cd59916cd6b1660c1e1ff123e333920b35f8fac48b91ce46f91ae467918e45f916e457914e44f912e447910e43f90ee43790ce42f90ae427908e41f906e417904fffe73380b13329b7ad1eb5b1fb4ca1f354b65f942b5178f6e3378a4e1ef852e0a7800df5f7aede1775cdccf70adb876b8da3f666d8f7614d7af5c2d667570d51f51ed3d74ccd28f91ecb8ede29d520c868e53a8345c6869c3202fb663fffb49670bb666cd218db948c5d787de33f91fe6671efe65f8a6e657994e64f992e647990e63f98ee63798ce62f98ae627988e61f986e617984e60f982e607980e5fc6879d4bfff813a6d7b51ed68b353288cc22de3e51b91de3d38cbe28b879e143827dffb7d5deb3783dd6b731dc236dfdadb68dd99363bd84b5e9d703597d5bb545d4734f3d32b4a1e663355b66e70a80ad9ec4d6ccca18e6734ca2728affff28dca3b28fca4b28ce487291e52799ae66f9ebe67b9e9e65b9e7e79b9e5e7939e3e78b9e1e7839dfe77b9dde7739dbe76b9d9e7639d7e75b9d5e7539d3e74b9d1fffe736c67b26ac9072baca4f307c86399ccb8794be48b8f9e3438a7e1fb855e0b3803df6b7b1de2375fdcdb70ddb936bbda4b669d903617d7bb5c5d673573d52b521d3e34cfd29b9eacd66de79d5a0c668ed3aa3464688fffe66e9b66cf6b3eacfbb3f71f0cb93269ccd6cfccccf309ccc7330ccbf30accb732cccaf32acca7328cc9f326cc97324cc8f322cc87320cc7f31ecc7731ccc6f31acc67318cc5e757b712d92fffed48b7a266fcd6acaecc2f2e2cae7290c99f23ec8571ecc70f19ac5c7148c47f0f6c3370a4c1ef052c0a7000bf5efaebe16f5cbccef0abb86eb8ba3ee66b8f6e14e7b332eb5b66df811d9c04cbcc9e1837fff68666b79cde70db3fad23c9af2bcce232e5ccd330ece13383ce0b381ce0337fcdfb37dcdf337bcdeb379cde3377cddb375cdd3373cdcb371cdc336fcdbb36dcdb336bcdab369fffda189cd66e19af2d29b5c335dccdf30ccba32bfca5b26dc91321bc7cb1c9c683177c53b125c3f30d3c2ab081c16302fc01afddbed2f8bbd8af39bc42ee7bafae95b9b2e43b86b9eece1adeb9d6a0c968e93ae347468c8133fffb49e6beb5066e4b51ad49ca53923e5d3973e5cb971e5c396fe5bb96de5b396be5ab969e5a3967e59b965e593963e58b961e58395fe57b95de57395be56b959e563957e55a0c29d6ed9cfffe6bdb52acffe7a3356e67ede4e537924e3ef8d2e2a7880e15f82ee0177dcdecf78add87738dc3f6e6daf7694d9af642d8675f0d71f59ed5d754cd48f4fad3474a8e5d7387b5aa6e281499c44cd0ca3184ad4bfffe050b5cad71cc46d6ec90b33accdb389cebf385cccb38cceaf3aacea73a8ce9f3a6ce973a4ce8f3a2ce873a0ce7f39ece7739cce6f39ace67398ce5f396ce57394ce4f392831edc5b677fffb536de5ce3b357ccf330dcbab2c1ca6326fc91b21dc7d31cbc68b179c543127c3fb0d5c2b3083c16b031c022fdfbedaf8dbd92f3bbc4aee9bb02e97b9bae45b8739edceb6d6f9ba205167153353290613fffe0ca9d62759b71ad26b7a72bde72394ce71b9c5e7139c3e70b9c1e7039bfe6fb9bde6f39bbe6eb9b9e6e39b7e6db9b5e6d39b3e6cb9b1e6c39afe6bb9ade6b39abe6ab9a9e6a3fffb7220549c3a6c1b5ced00e7bf35be687976e53f926e3f78d4e2af882e167830e01f7deded778cdd8f73adc476e8daff696d9b7644d86f5f2d7275a0d5df54ed4974fcd34f4aae72b3aeb7b275d8331a3e4eb4d1c1a2ed749b96005fffed28b5db9f1c867a43e71fa41e903a3fe8fba3de8f3a3be8eba39e8e3a37e8dba35e8d3a33e8cba31e8c3a2fe8bba2de8b3a2be8aba29e8a3a27e89ba25e893a23b7aadc9fffe6e78012d77cd739f4e72f9a2e5e3950e49f8fee3578ace20f85ae0c7808df7f7b6de37764dcef712dba76c0da5f66ed91761cd7cf5cad687578d53f526d3f74d4d2afa42ceb2d9f9c3e02d67b935d333063b9b9bfffb5e6055b5e3979e7cf2e6e9179f0e677a92ea47a90ea3fa8eea37a8cea2fa8aea27a88ea1fa86ea17a84ea0fa82ea07a80e9ffa7ee9f7a7ce9efa7ae9e7a78e9dfa76e9d60cb9d72d9efffed4ce91f35ee7d79cce68f97ae547928e3ff8d6e2b7884e16f832e0277e0dedf78edd9773cdc4f6eadb07698d9bf646d8775f4d72f5a2d5e7550d49f4fed3574acea4f3b1b5d66e3814d9c64cd8ca51853fff671e056cc4e6e9cd8ed7acc3f360cd7f3b0d007400cfff3fecff73fccfef3facfe73f8cfdf3f6cfd73f4cfcf3f2cfc73f0cfbf3eecfb73eccfaf3eacfa73e8cf9f3e6cf973e468fe0a99d83fffb7bb3b2ce3f366ccf7314cbaf2c2ca67270c91f21ec7d71ccc68f17ac547128c3ff0d6c2b7084c16f032c026fe0bedef8ebd96f3cbc4eeeabb06e98b9bee46b877a95d00ad7b9baa057672133732986159ce3fffced73659d873b7b683361d013403d0af42ad0a7428d09f426d097424d08f422d087420d07f41ed07741cd06f41ad067418d05f416d057414d04f412d047410d03f40ed037fff9cee710d01adc7ced338bcd8b339cc432e7cafb295c9b3243c86b1f1c72319fc5db14dc4930fbc34b0a9c203057c0bb005bf72fb3be2af61bce2f0fbb9aebdba52e6bb90ae19ea5f42fb7c275f8339a3d4eb0d1b1a2bfffd01f433d0c3a1ee877a1cd0b3a1ae867a18e85fa16e857a14e84fa12e847a10e83fa0ee837a0ce82fa0ae827a08e81fa06e817a04e80fa02e807a00e7ff9fee7f79fce7ef9faffff338d017a96cecfa44ce2b9f2e7279a0e5df94ee4978fce34f8aae207858e0bf806df777b4de2f762dce7710db9f6beda5766cd90f61ad7c75c8d67f576d537524d3ef4d2d2a7a1bd0badef9d7a0cd68f13ab3468689fffedcab72e739ebafa46eba7ae8eb9fae6eb97ae4eb8fae2eb87ae0eb7fadeeb77adceb6fadaeb67ad8eb5fad6eb57ad4eb4fad2eb47ad0eb3faceeb37acceb2facaeb27ac8eb1ffff9ceada2ea52d4ee92fa22e7e79d0e69f97ee55792ce40f8dae2c7888e17f836e0377e4deef792dda7740dc5f6eedb1769cd9cf64ad8875f8d73f5a6d5f7554d4af502d3674b0ebab40ab7b67638349a414ec0d1f1a3ad52ffff3b8cf82df1cf7b3ddcf733dbcf6b3d9cf633d7cf5b3d5cf533d3cf4b3d1cf433cfcf3b3cdcf333cbcf2b3c9cf233c7cf1b3c5cf133c3cf0b3c1cf033bfcefb3bdcef33bbfffedccd0b7408b5473b6ce37364ccef312cba72c0ca5f26ec91721cc7cf1cac687178c53f126c3f70d4c2af082c167030c01efdebed6f8cbd8ef3abc46ee8bafee96b9b6e44b86fa98cf7edf29d920cf69093b1348068ffffe058820207f81fa07d81f207b81ea07981e207781da07581d207381ca07181c206f81ba06d81b206b81aa06981a2067819a0658192063818a061818205f817a05d817205b816a0d082a3fff8166030801dfde7ed5f8c7d8df3a7c45ee87afde9679b5e44786ddf27725da075ddd4e7495cfc734dcaa7205c5870bdc066f75bb46e2db626ce5b106b9dabe6a55a6cea67431b69271382099f14d80ccf18fbfff834f485d027483d20b481d20347fd1fb47dd1f347bd1eb479d1e3477d1db475d1d3473d1cb471d1c346fd1bb46dd1b346bd1ab469d1a3467d19b465d193463d18b461d18345ffffe0aad0cb40bcf8b3b9ce43367ccfb315cbb32c3ca6b271c92321fc7db1cdc69317bc54b129c4030d7c2bb085c173033c02afe1bee2f8fbd9af3dbc52eebbb0ae99b9c2e47b87ba9dd21adf69d960d4690d3b23484690ec62df5b7d3fffec53b13ec4bb11ec43b0fec3bb0dec33b0bec2bb09ec23b07ec1bb05ec13b03ec0bb01ec03affebfbafdebf3afbebebaf9ebe3af7ebdbaf5ebd3af3ebcbaf1ebc3fffebb2da1ea6ad4fe923a1fe7db9cde69397be54b929e4038d7e2bb885e173833e02b7e1dee378fdd9b73ddc536ebdb0b699d9c3647d87b5f5d7335a3d5eb551d4a34ffd35b4adec57484b7ce7628345a404ebcd1e1a37a749b03fffe9c7a70e9bfa6ee9b7a6ce9afa6ae9a7a68e99fa66e997a64e98fa62e987a60e97fa5ee977a5ce96fa5ae967a58e95fa56e957a54e94fa52e947a50e93fa4ee937a4cec5baed9c47a9bffffa49e8839f7e73b9a5e5f3953e4ab901e3638afe21b85de0d380bdf8b7b9de43767dcfb715dbb36c3da6b671d92361fd7db5cdd69357bd54b529d4034d7d2bba72cf86d509afe02e667530c31ec5eaffff45dd17345bd16b459d163457d15b455d153453d14b451d14344fd13b44dd13344bd12b449d123447d11b445d113443d10b441d10343fd0fb43dd0f343bd0eb439d0e3437d0db487ffff435d0333e3ceeb391cda333fcc5b2edcb1329bc9cb249c8831f7c73b1a5c5f3153c4ab101c3630afc21b05dc0d300bbf8afb9be42f67bcfaf15bbb2ec3ba6ae71b922e1febbf45eb73673c82ada1a4e24cf8199fac6ffffac4eb0fac2eb07ac0eaffabeeaf7abceaefabaeae7ab8eadfab6ead7ab4eacfab2eac7ab0eabfaaeeab7aaceaafaaaeaa7aa8ea9faa6ea97aa4ea8faa2ea87aa0ea7fa9eec5faeeffffa9ce9cfa4ae8879f8e73f9a6e5f7954e4af902e3678b0e21f85ee0d780cdf8f7bade47768dcff716dbb76c4da6f672d927620d7df5ced69757cd54f52ad4074d8d2bfac5d0d2da39c4a08167c135f333863d
open Friedland.Binary.PivotSteps
def mask := geometric 15129 15470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n120 := eval% (catRows 15129 (row 9 41 41 P) 120 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n120eq : catRows 15129 (row 9 41 41 P) 120 0 = block0n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block120n121 := eval% (catRows 15129 (row 9 41 41 P) 121 120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120n121eq : catRows 15129 (row 9 41 41 P) 121 120 = block120n121 := by decide +kernel
def block0n241 := block0n120 + (block120n121 <<< 1815480)
theorem block0n241eq : catRows 15129 (row 9 41 41 P) 241 0 = block0n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 0 block0n120 block120n121 block0n120eq block120n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block241n121 := eval% (catRows 15129 (row 9 41 41 P) 121 241)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block241n121eq : catRows 15129 (row 9 41 41 P) 121 241 = block241n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block362n121 := eval% (catRows 15129 (row 9 41 41 P) 121 362)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block362n121eq : catRows 15129 (row 9 41 41 P) 121 362 = block362n121 := by decide +kernel
def block241n242 := block241n121 + (block362n121 <<< 1830609)
theorem block241n242eq : catRows 15129 (row 9 41 41 P) 242 241 = block241n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 241 block241n121 block362n121 block241n121eq block362n121eq
def block0n483 := block0n241 + (block241n242 <<< 3646089)
theorem block0n483eq : catRows 15129 (row 9 41 41 P) 483 0 = block0n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 0 block0n241 block241n242 block0n241eq block241n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block483n120 := eval% (catRows 15129 (row 9 41 41 P) 120 483)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block483n120eq : catRows 15129 (row 9 41 41 P) 120 483 = block483n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block603n121 := eval% (catRows 15129 (row 9 41 41 P) 121 603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block603n121eq : catRows 15129 (row 9 41 41 P) 121 603 = block603n121 := by decide +kernel
def block483n241 := block483n120 + (block603n121 <<< 1815480)
theorem block483n241eq : catRows 15129 (row 9 41 41 P) 241 483 = block483n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 483 block483n120 block603n121 block483n120eq block603n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block724n121 := eval% (catRows 15129 (row 9 41 41 P) 121 724)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block724n121eq : catRows 15129 (row 9 41 41 P) 121 724 = block724n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block845n121 := eval% (catRows 15129 (row 9 41 41 P) 121 845)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block845n121eq : catRows 15129 (row 9 41 41 P) 121 845 = block845n121 := by decide +kernel
def block724n242 := block724n121 + (block845n121 <<< 1830609)
theorem block724n242eq : catRows 15129 (row 9 41 41 P) 242 724 = block724n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 724 block724n121 block845n121 block724n121eq block845n121eq
def block483n483 := block483n241 + (block724n242 <<< 3646089)
theorem block483n483eq : catRows 15129 (row 9 41 41 P) 483 483 = block483n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 483 block483n241 block724n242 block483n241eq block724n242eq
def block0n966 := block0n483 + (block483n483 <<< 7307307)
theorem block0n966eq : catRows 15129 (row 9 41 41 P) 966 0 = block0n966 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 483 0 block0n483 block483n483 block0n483eq block483n483eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block966n120 := eval% (catRows 15129 (row 9 41 41 P) 120 966)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block966n120eq : catRows 15129 (row 9 41 41 P) 120 966 = block966n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1086n121 := eval% (catRows 15129 (row 9 41 41 P) 121 1086)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1086n121eq : catRows 15129 (row 9 41 41 P) 121 1086 = block1086n121 := by decide +kernel
def block966n241 := block966n120 + (block1086n121 <<< 1815480)
theorem block966n241eq : catRows 15129 (row 9 41 41 P) 241 966 = block966n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 966 block966n120 block1086n121 block966n120eq block1086n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1207n121 := eval% (catRows 15129 (row 9 41 41 P) 121 1207)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1207n121eq : catRows 15129 (row 9 41 41 P) 121 1207 = block1207n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1328n121 := eval% (catRows 15129 (row 9 41 41 P) 121 1328)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1328n121eq : catRows 15129 (row 9 41 41 P) 121 1328 = block1328n121 := by decide +kernel
def block1207n242 := block1207n121 + (block1328n121 <<< 1830609)
theorem block1207n242eq : catRows 15129 (row 9 41 41 P) 242 1207 = block1207n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 1207 block1207n121 block1328n121 block1207n121eq block1328n121eq
def block966n483 := block966n241 + (block1207n242 <<< 3646089)
theorem block966n483eq : catRows 15129 (row 9 41 41 P) 483 966 = block966n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 966 block966n241 block1207n242 block966n241eq block1207n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1449n121 := eval% (catRows 15129 (row 9 41 41 P) 121 1449)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1449n121eq : catRows 15129 (row 9 41 41 P) 121 1449 = block1449n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1570n121 := eval% (catRows 15129 (row 9 41 41 P) 121 1570)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1570n121eq : catRows 15129 (row 9 41 41 P) 121 1570 = block1570n121 := by decide +kernel
def block1449n242 := block1449n121 + (block1570n121 <<< 1830609)
theorem block1449n242eq : catRows 15129 (row 9 41 41 P) 242 1449 = block1449n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 1449 block1449n121 block1570n121 block1449n121eq block1570n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1691n121 := eval% (catRows 15129 (row 9 41 41 P) 121 1691)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1691n121eq : catRows 15129 (row 9 41 41 P) 121 1691 = block1691n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1812n121 := eval% (catRows 15129 (row 9 41 41 P) 121 1812)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1812n121eq : catRows 15129 (row 9 41 41 P) 121 1812 = block1812n121 := by decide +kernel
def block1691n242 := block1691n121 + (block1812n121 <<< 1830609)
theorem block1691n242eq : catRows 15129 (row 9 41 41 P) 242 1691 = block1691n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 1691 block1691n121 block1812n121 block1691n121eq block1812n121eq
def block1449n484 := block1449n242 + (block1691n242 <<< 3661218)
theorem block1449n484eq : catRows 15129 (row 9 41 41 P) 484 1449 = block1449n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 1449 block1449n242 block1691n242 block1449n242eq block1691n242eq
def block966n967 := block966n483 + (block1449n484 <<< 7307307)
theorem block966n967eq : catRows 15129 (row 9 41 41 P) 967 966 = block966n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 966 block966n483 block1449n484 block966n483eq block1449n484eq
def block0n1933 := block0n966 + (block966n967 <<< 14614614)
theorem block0n1933eq : catRows 15129 (row 9 41 41 P) 1933 0 = block0n1933 :=
  PivotSteps.join 15129 (row 9 41 41 P) 966 967 0 block0n966 block966n967 block0n966eq block966n967eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1933n120 := eval% (catRows 15129 (row 9 41 41 P) 120 1933)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1933n120eq : catRows 15129 (row 9 41 41 P) 120 1933 = block1933n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2053n121 := eval% (catRows 15129 (row 9 41 41 P) 121 2053)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2053n121eq : catRows 15129 (row 9 41 41 P) 121 2053 = block2053n121 := by decide +kernel
def block1933n241 := block1933n120 + (block2053n121 <<< 1815480)
theorem block1933n241eq : catRows 15129 (row 9 41 41 P) 241 1933 = block1933n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 1933 block1933n120 block2053n121 block1933n120eq block2053n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2174n121 := eval% (catRows 15129 (row 9 41 41 P) 121 2174)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2174n121eq : catRows 15129 (row 9 41 41 P) 121 2174 = block2174n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2295n121 := eval% (catRows 15129 (row 9 41 41 P) 121 2295)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2295n121eq : catRows 15129 (row 9 41 41 P) 121 2295 = block2295n121 := by decide +kernel
def block2174n242 := block2174n121 + (block2295n121 <<< 1830609)
theorem block2174n242eq : catRows 15129 (row 9 41 41 P) 242 2174 = block2174n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 2174 block2174n121 block2295n121 block2174n121eq block2295n121eq
def block1933n483 := block1933n241 + (block2174n242 <<< 3646089)
theorem block1933n483eq : catRows 15129 (row 9 41 41 P) 483 1933 = block1933n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 1933 block1933n241 block2174n242 block1933n241eq block2174n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2416n121 := eval% (catRows 15129 (row 9 41 41 P) 121 2416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2416n121eq : catRows 15129 (row 9 41 41 P) 121 2416 = block2416n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2537n121 := eval% (catRows 15129 (row 9 41 41 P) 121 2537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2537n121eq : catRows 15129 (row 9 41 41 P) 121 2537 = block2537n121 := by decide +kernel
def block2416n242 := block2416n121 + (block2537n121 <<< 1830609)
theorem block2416n242eq : catRows 15129 (row 9 41 41 P) 242 2416 = block2416n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 2416 block2416n121 block2537n121 block2416n121eq block2537n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2658n121 := eval% (catRows 15129 (row 9 41 41 P) 121 2658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2658n121eq : catRows 15129 (row 9 41 41 P) 121 2658 = block2658n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2779n121 := eval% (catRows 15129 (row 9 41 41 P) 121 2779)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2779n121eq : catRows 15129 (row 9 41 41 P) 121 2779 = block2779n121 := by decide +kernel
def block2658n242 := block2658n121 + (block2779n121 <<< 1830609)
theorem block2658n242eq : catRows 15129 (row 9 41 41 P) 242 2658 = block2658n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 2658 block2658n121 block2779n121 block2658n121eq block2779n121eq
def block2416n484 := block2416n242 + (block2658n242 <<< 3661218)
theorem block2416n484eq : catRows 15129 (row 9 41 41 P) 484 2416 = block2416n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 2416 block2416n242 block2658n242 block2416n242eq block2658n242eq
def block1933n967 := block1933n483 + (block2416n484 <<< 7307307)
theorem block1933n967eq : catRows 15129 (row 9 41 41 P) 967 1933 = block1933n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 1933 block1933n483 block2416n484 block1933n483eq block2416n484eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2900n120 := eval% (catRows 15129 (row 9 41 41 P) 120 2900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2900n120eq : catRows 15129 (row 9 41 41 P) 120 2900 = block2900n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3020n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3020)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3020n121eq : catRows 15129 (row 9 41 41 P) 121 3020 = block3020n121 := by decide +kernel
def block2900n241 := block2900n120 + (block3020n121 <<< 1815480)
theorem block2900n241eq : catRows 15129 (row 9 41 41 P) 241 2900 = block2900n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 2900 block2900n120 block3020n121 block2900n120eq block3020n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3141n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3141)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3141n121eq : catRows 15129 (row 9 41 41 P) 121 3141 = block3141n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3262n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3262)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3262n121eq : catRows 15129 (row 9 41 41 P) 121 3262 = block3262n121 := by decide +kernel
def block3141n242 := block3141n121 + (block3262n121 <<< 1830609)
theorem block3141n242eq : catRows 15129 (row 9 41 41 P) 242 3141 = block3141n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 3141 block3141n121 block3262n121 block3141n121eq block3262n121eq
def block2900n483 := block2900n241 + (block3141n242 <<< 3646089)
theorem block2900n483eq : catRows 15129 (row 9 41 41 P) 483 2900 = block2900n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 2900 block2900n241 block3141n242 block2900n241eq block3141n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3383n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3383)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3383n121eq : catRows 15129 (row 9 41 41 P) 121 3383 = block3383n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3504n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3504)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3504n121eq : catRows 15129 (row 9 41 41 P) 121 3504 = block3504n121 := by decide +kernel
def block3383n242 := block3383n121 + (block3504n121 <<< 1830609)
theorem block3383n242eq : catRows 15129 (row 9 41 41 P) 242 3383 = block3383n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 3383 block3383n121 block3504n121 block3383n121eq block3504n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3625n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3625)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3625n121eq : catRows 15129 (row 9 41 41 P) 121 3625 = block3625n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3746n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3746)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3746n121eq : catRows 15129 (row 9 41 41 P) 121 3746 = block3746n121 := by decide +kernel
def block3625n242 := block3625n121 + (block3746n121 <<< 1830609)
theorem block3625n242eq : catRows 15129 (row 9 41 41 P) 242 3625 = block3625n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 3625 block3625n121 block3746n121 block3625n121eq block3746n121eq
def block3383n484 := block3383n242 + (block3625n242 <<< 3661218)
theorem block3383n484eq : catRows 15129 (row 9 41 41 P) 484 3383 = block3383n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 3383 block3383n242 block3625n242 block3383n242eq block3625n242eq
def block2900n967 := block2900n483 + (block3383n484 <<< 7307307)
theorem block2900n967eq : catRows 15129 (row 9 41 41 P) 967 2900 = block2900n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 2900 block2900n483 block3383n484 block2900n483eq block3383n484eq
def block1933n1934 := block1933n967 + (block2900n967 <<< 14629743)
theorem block1933n1934eq : catRows 15129 (row 9 41 41 P) 1934 1933 = block1933n1934 :=
  PivotSteps.join 15129 (row 9 41 41 P) 967 967 1933 block1933n967 block2900n967 block1933n967eq block2900n967eq
def block0n3867 := block0n1933 + (block1933n1934 <<< 29244357)
theorem block0n3867eq : catRows 15129 (row 9 41 41 P) 3867 0 = block0n3867 :=
  PivotSteps.join 15129 (row 9 41 41 P) 1933 1934 0 block0n1933 block1933n1934 block0n1933eq block1933n1934eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3867n120 := eval% (catRows 15129 (row 9 41 41 P) 120 3867)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3867n120eq : catRows 15129 (row 9 41 41 P) 120 3867 = block3867n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3987n121 := eval% (catRows 15129 (row 9 41 41 P) 121 3987)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3987n121eq : catRows 15129 (row 9 41 41 P) 121 3987 = block3987n121 := by decide +kernel
def block3867n241 := block3867n120 + (block3987n121 <<< 1815480)
theorem block3867n241eq : catRows 15129 (row 9 41 41 P) 241 3867 = block3867n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 3867 block3867n120 block3987n121 block3867n120eq block3987n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4108n121 := eval% (catRows 15129 (row 9 41 41 P) 121 4108)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4108n121eq : catRows 15129 (row 9 41 41 P) 121 4108 = block4108n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4229n121 := eval% (catRows 15129 (row 9 41 41 P) 121 4229)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4229n121eq : catRows 15129 (row 9 41 41 P) 121 4229 = block4229n121 := by decide +kernel
def block4108n242 := block4108n121 + (block4229n121 <<< 1830609)
theorem block4108n242eq : catRows 15129 (row 9 41 41 P) 242 4108 = block4108n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 4108 block4108n121 block4229n121 block4108n121eq block4229n121eq
def block3867n483 := block3867n241 + (block4108n242 <<< 3646089)
theorem block3867n483eq : catRows 15129 (row 9 41 41 P) 483 3867 = block3867n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 3867 block3867n241 block4108n242 block3867n241eq block4108n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4350n121 := eval% (catRows 15129 (row 9 41 41 P) 121 4350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4350n121eq : catRows 15129 (row 9 41 41 P) 121 4350 = block4350n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4471n121 := eval% (catRows 15129 (row 9 41 41 P) 121 4471)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4471n121eq : catRows 15129 (row 9 41 41 P) 121 4471 = block4471n121 := by decide +kernel
def block4350n242 := block4350n121 + (block4471n121 <<< 1830609)
theorem block4350n242eq : catRows 15129 (row 9 41 41 P) 242 4350 = block4350n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 4350 block4350n121 block4471n121 block4350n121eq block4471n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4592n121 := eval% (catRows 15129 (row 9 41 41 P) 121 4592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4592n121eq : catRows 15129 (row 9 41 41 P) 121 4592 = block4592n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4713n121 := eval% (catRows 15129 (row 9 41 41 P) 121 4713)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4713n121eq : catRows 15129 (row 9 41 41 P) 121 4713 = block4713n121 := by decide +kernel
def block4592n242 := block4592n121 + (block4713n121 <<< 1830609)
theorem block4592n242eq : catRows 15129 (row 9 41 41 P) 242 4592 = block4592n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 4592 block4592n121 block4713n121 block4592n121eq block4713n121eq
def block4350n484 := block4350n242 + (block4592n242 <<< 3661218)
theorem block4350n484eq : catRows 15129 (row 9 41 41 P) 484 4350 = block4350n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 4350 block4350n242 block4592n242 block4350n242eq block4592n242eq
def block3867n967 := block3867n483 + (block4350n484 <<< 7307307)
theorem block3867n967eq : catRows 15129 (row 9 41 41 P) 967 3867 = block3867n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 3867 block3867n483 block4350n484 block3867n483eq block4350n484eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4834n120 := eval% (catRows 15129 (row 9 41 41 P) 120 4834)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4834n120eq : catRows 15129 (row 9 41 41 P) 120 4834 = block4834n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4954n121 := eval% (catRows 15129 (row 9 41 41 P) 121 4954)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4954n121eq : catRows 15129 (row 9 41 41 P) 121 4954 = block4954n121 := by decide +kernel
def block4834n241 := block4834n120 + (block4954n121 <<< 1815480)
theorem block4834n241eq : catRows 15129 (row 9 41 41 P) 241 4834 = block4834n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 4834 block4834n120 block4954n121 block4834n120eq block4954n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5075n121 := eval% (catRows 15129 (row 9 41 41 P) 121 5075)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5075n121eq : catRows 15129 (row 9 41 41 P) 121 5075 = block5075n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5196n121 := eval% (catRows 15129 (row 9 41 41 P) 121 5196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5196n121eq : catRows 15129 (row 9 41 41 P) 121 5196 = block5196n121 := by decide +kernel
def block5075n242 := block5075n121 + (block5196n121 <<< 1830609)
theorem block5075n242eq : catRows 15129 (row 9 41 41 P) 242 5075 = block5075n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 5075 block5075n121 block5196n121 block5075n121eq block5196n121eq
def block4834n483 := block4834n241 + (block5075n242 <<< 3646089)
theorem block4834n483eq : catRows 15129 (row 9 41 41 P) 483 4834 = block4834n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 4834 block4834n241 block5075n242 block4834n241eq block5075n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5317n121 := eval% (catRows 15129 (row 9 41 41 P) 121 5317)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5317n121eq : catRows 15129 (row 9 41 41 P) 121 5317 = block5317n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5438n121 := eval% (catRows 15129 (row 9 41 41 P) 121 5438)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5438n121eq : catRows 15129 (row 9 41 41 P) 121 5438 = block5438n121 := by decide +kernel
def block5317n242 := block5317n121 + (block5438n121 <<< 1830609)
theorem block5317n242eq : catRows 15129 (row 9 41 41 P) 242 5317 = block5317n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 5317 block5317n121 block5438n121 block5317n121eq block5438n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5559n121 := eval% (catRows 15129 (row 9 41 41 P) 121 5559)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5559n121eq : catRows 15129 (row 9 41 41 P) 121 5559 = block5559n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5680n121 := eval% (catRows 15129 (row 9 41 41 P) 121 5680)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5680n121eq : catRows 15129 (row 9 41 41 P) 121 5680 = block5680n121 := by decide +kernel
def block5559n242 := block5559n121 + (block5680n121 <<< 1830609)
theorem block5559n242eq : catRows 15129 (row 9 41 41 P) 242 5559 = block5559n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 5559 block5559n121 block5680n121 block5559n121eq block5680n121eq
def block5317n484 := block5317n242 + (block5559n242 <<< 3661218)
theorem block5317n484eq : catRows 15129 (row 9 41 41 P) 484 5317 = block5317n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 5317 block5317n242 block5559n242 block5317n242eq block5559n242eq
def block4834n967 := block4834n483 + (block5317n484 <<< 7307307)
theorem block4834n967eq : catRows 15129 (row 9 41 41 P) 967 4834 = block4834n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 4834 block4834n483 block5317n484 block4834n483eq block5317n484eq
def block3867n1934 := block3867n967 + (block4834n967 <<< 14629743)
theorem block3867n1934eq : catRows 15129 (row 9 41 41 P) 1934 3867 = block3867n1934 :=
  PivotSteps.join 15129 (row 9 41 41 P) 967 967 3867 block3867n967 block4834n967 block3867n967eq block4834n967eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5801n120 := eval% (catRows 15129 (row 9 41 41 P) 120 5801)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5801n120eq : catRows 15129 (row 9 41 41 P) 120 5801 = block5801n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5921n121 := eval% (catRows 15129 (row 9 41 41 P) 121 5921)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5921n121eq : catRows 15129 (row 9 41 41 P) 121 5921 = block5921n121 := by decide +kernel
def block5801n241 := block5801n120 + (block5921n121 <<< 1815480)
theorem block5801n241eq : catRows 15129 (row 9 41 41 P) 241 5801 = block5801n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 5801 block5801n120 block5921n121 block5801n120eq block5921n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6042n121 := eval% (catRows 15129 (row 9 41 41 P) 121 6042)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6042n121eq : catRows 15129 (row 9 41 41 P) 121 6042 = block6042n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6163n121 := eval% (catRows 15129 (row 9 41 41 P) 121 6163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6163n121eq : catRows 15129 (row 9 41 41 P) 121 6163 = block6163n121 := by decide +kernel
def block6042n242 := block6042n121 + (block6163n121 <<< 1830609)
theorem block6042n242eq : catRows 15129 (row 9 41 41 P) 242 6042 = block6042n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 6042 block6042n121 block6163n121 block6042n121eq block6163n121eq
def block5801n483 := block5801n241 + (block6042n242 <<< 3646089)
theorem block5801n483eq : catRows 15129 (row 9 41 41 P) 483 5801 = block5801n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 5801 block5801n241 block6042n242 block5801n241eq block6042n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6284n121 := eval% (catRows 15129 (row 9 41 41 P) 121 6284)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6284n121eq : catRows 15129 (row 9 41 41 P) 121 6284 = block6284n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6405n121 := eval% (catRows 15129 (row 9 41 41 P) 121 6405)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6405n121eq : catRows 15129 (row 9 41 41 P) 121 6405 = block6405n121 := by decide +kernel
def block6284n242 := block6284n121 + (block6405n121 <<< 1830609)
theorem block6284n242eq : catRows 15129 (row 9 41 41 P) 242 6284 = block6284n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 6284 block6284n121 block6405n121 block6284n121eq block6405n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6526n121 := eval% (catRows 15129 (row 9 41 41 P) 121 6526)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6526n121eq : catRows 15129 (row 9 41 41 P) 121 6526 = block6526n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6647n121 := eval% (catRows 15129 (row 9 41 41 P) 121 6647)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6647n121eq : catRows 15129 (row 9 41 41 P) 121 6647 = block6647n121 := by decide +kernel
def block6526n242 := block6526n121 + (block6647n121 <<< 1830609)
theorem block6526n242eq : catRows 15129 (row 9 41 41 P) 242 6526 = block6526n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 6526 block6526n121 block6647n121 block6526n121eq block6647n121eq
def block6284n484 := block6284n242 + (block6526n242 <<< 3661218)
theorem block6284n484eq : catRows 15129 (row 9 41 41 P) 484 6284 = block6284n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 6284 block6284n242 block6526n242 block6284n242eq block6526n242eq
def block5801n967 := block5801n483 + (block6284n484 <<< 7307307)
theorem block5801n967eq : catRows 15129 (row 9 41 41 P) 967 5801 = block5801n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 5801 block5801n483 block6284n484 block5801n483eq block6284n484eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6768n120 := eval% (catRows 15129 (row 9 41 41 P) 120 6768)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6768n120eq : catRows 15129 (row 9 41 41 P) 120 6768 = block6768n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6888n121 := eval% (catRows 15129 (row 9 41 41 P) 121 6888)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6888n121eq : catRows 15129 (row 9 41 41 P) 121 6888 = block6888n121 := by decide +kernel
def block6768n241 := block6768n120 + (block6888n121 <<< 1815480)
theorem block6768n241eq : catRows 15129 (row 9 41 41 P) 241 6768 = block6768n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 6768 block6768n120 block6888n121 block6768n120eq block6888n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7009n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7009)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7009n121eq : catRows 15129 (row 9 41 41 P) 121 7009 = block7009n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7130n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7130)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7130n121eq : catRows 15129 (row 9 41 41 P) 121 7130 = block7130n121 := by decide +kernel
def block7009n242 := block7009n121 + (block7130n121 <<< 1830609)
theorem block7009n242eq : catRows 15129 (row 9 41 41 P) 242 7009 = block7009n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 7009 block7009n121 block7130n121 block7009n121eq block7130n121eq
def block6768n483 := block6768n241 + (block7009n242 <<< 3646089)
theorem block6768n483eq : catRows 15129 (row 9 41 41 P) 483 6768 = block6768n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 6768 block6768n241 block7009n242 block6768n241eq block7009n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7251n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7251)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7251n121eq : catRows 15129 (row 9 41 41 P) 121 7251 = block7251n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7372n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7372)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7372n121eq : catRows 15129 (row 9 41 41 P) 121 7372 = block7372n121 := by decide +kernel
def block7251n242 := block7251n121 + (block7372n121 <<< 1830609)
theorem block7251n242eq : catRows 15129 (row 9 41 41 P) 242 7251 = block7251n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 7251 block7251n121 block7372n121 block7251n121eq block7372n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7493n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7493n121eq : catRows 15129 (row 9 41 41 P) 121 7493 = block7493n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7614n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7614)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7614n121eq : catRows 15129 (row 9 41 41 P) 121 7614 = block7614n121 := by decide +kernel
def block7493n242 := block7493n121 + (block7614n121 <<< 1830609)
theorem block7493n242eq : catRows 15129 (row 9 41 41 P) 242 7493 = block7493n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 7493 block7493n121 block7614n121 block7493n121eq block7614n121eq
def block7251n484 := block7251n242 + (block7493n242 <<< 3661218)
theorem block7251n484eq : catRows 15129 (row 9 41 41 P) 484 7251 = block7251n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 7251 block7251n242 block7493n242 block7251n242eq block7493n242eq
def block6768n967 := block6768n483 + (block7251n484 <<< 7307307)
theorem block6768n967eq : catRows 15129 (row 9 41 41 P) 967 6768 = block6768n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 6768 block6768n483 block7251n484 block6768n483eq block7251n484eq
def block5801n1934 := block5801n967 + (block6768n967 <<< 14629743)
theorem block5801n1934eq : catRows 15129 (row 9 41 41 P) 1934 5801 = block5801n1934 :=
  PivotSteps.join 15129 (row 9 41 41 P) 967 967 5801 block5801n967 block6768n967 block5801n967eq block6768n967eq
def block3867n3868 := block3867n1934 + (block5801n1934 <<< 29259486)
theorem block3867n3868eq : catRows 15129 (row 9 41 41 P) 3868 3867 = block3867n3868 :=
  PivotSteps.join 15129 (row 9 41 41 P) 1934 1934 3867 block3867n1934 block5801n1934 block3867n1934eq block5801n1934eq
def block0n7735 := block0n3867 + (block3867n3868 <<< 58503843)
theorem block0n7735eq : catRows 15129 (row 9 41 41 P) 7735 0 = block0n7735 :=
  PivotSteps.join 15129 (row 9 41 41 P) 3867 3868 0 block0n3867 block3867n3868 block0n3867eq block3867n3868eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7735n120 := eval% (catRows 15129 (row 9 41 41 P) 120 7735)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7735n120eq : catRows 15129 (row 9 41 41 P) 120 7735 = block7735n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7855n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7855)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7855n121eq : catRows 15129 (row 9 41 41 P) 121 7855 = block7855n121 := by decide +kernel
def block7735n241 := block7735n120 + (block7855n121 <<< 1815480)
theorem block7735n241eq : catRows 15129 (row 9 41 41 P) 241 7735 = block7735n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 7735 block7735n120 block7855n121 block7735n120eq block7855n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7976n121 := eval% (catRows 15129 (row 9 41 41 P) 121 7976)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7976n121eq : catRows 15129 (row 9 41 41 P) 121 7976 = block7976n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8097n121 := eval% (catRows 15129 (row 9 41 41 P) 121 8097)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8097n121eq : catRows 15129 (row 9 41 41 P) 121 8097 = block8097n121 := by decide +kernel
def block7976n242 := block7976n121 + (block8097n121 <<< 1830609)
theorem block7976n242eq : catRows 15129 (row 9 41 41 P) 242 7976 = block7976n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 7976 block7976n121 block8097n121 block7976n121eq block8097n121eq
def block7735n483 := block7735n241 + (block7976n242 <<< 3646089)
theorem block7735n483eq : catRows 15129 (row 9 41 41 P) 483 7735 = block7735n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 7735 block7735n241 block7976n242 block7735n241eq block7976n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8218n120 := eval% (catRows 15129 (row 9 41 41 P) 120 8218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8218n120eq : catRows 15129 (row 9 41 41 P) 120 8218 = block8218n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8338n121 := eval% (catRows 15129 (row 9 41 41 P) 121 8338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8338n121eq : catRows 15129 (row 9 41 41 P) 121 8338 = block8338n121 := by decide +kernel
def block8218n241 := block8218n120 + (block8338n121 <<< 1815480)
theorem block8218n241eq : catRows 15129 (row 9 41 41 P) 241 8218 = block8218n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 8218 block8218n120 block8338n121 block8218n120eq block8338n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8459n121 := eval% (catRows 15129 (row 9 41 41 P) 121 8459)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8459n121eq : catRows 15129 (row 9 41 41 P) 121 8459 = block8459n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8580n121 := eval% (catRows 15129 (row 9 41 41 P) 121 8580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8580n121eq : catRows 15129 (row 9 41 41 P) 121 8580 = block8580n121 := by decide +kernel
def block8459n242 := block8459n121 + (block8580n121 <<< 1830609)
theorem block8459n242eq : catRows 15129 (row 9 41 41 P) 242 8459 = block8459n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 8459 block8459n121 block8580n121 block8459n121eq block8580n121eq
def block8218n483 := block8218n241 + (block8459n242 <<< 3646089)
theorem block8218n483eq : catRows 15129 (row 9 41 41 P) 483 8218 = block8218n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 8218 block8218n241 block8459n242 block8218n241eq block8459n242eq
def block7735n966 := block7735n483 + (block8218n483 <<< 7307307)
theorem block7735n966eq : catRows 15129 (row 9 41 41 P) 966 7735 = block7735n966 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 483 7735 block7735n483 block8218n483 block7735n483eq block8218n483eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8701n120 := eval% (catRows 15129 (row 9 41 41 P) 120 8701)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8701n120eq : catRows 15129 (row 9 41 41 P) 120 8701 = block8701n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8821n121 := eval% (catRows 15129 (row 9 41 41 P) 121 8821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8821n121eq : catRows 15129 (row 9 41 41 P) 121 8821 = block8821n121 := by decide +kernel
def block8701n241 := block8701n120 + (block8821n121 <<< 1815480)
theorem block8701n241eq : catRows 15129 (row 9 41 41 P) 241 8701 = block8701n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 8701 block8701n120 block8821n121 block8701n120eq block8821n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8942n121 := eval% (catRows 15129 (row 9 41 41 P) 121 8942)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8942n121eq : catRows 15129 (row 9 41 41 P) 121 8942 = block8942n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9063n121 := eval% (catRows 15129 (row 9 41 41 P) 121 9063)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9063n121eq : catRows 15129 (row 9 41 41 P) 121 9063 = block9063n121 := by decide +kernel
def block8942n242 := block8942n121 + (block9063n121 <<< 1830609)
theorem block8942n242eq : catRows 15129 (row 9 41 41 P) 242 8942 = block8942n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 8942 block8942n121 block9063n121 block8942n121eq block9063n121eq
def block8701n483 := block8701n241 + (block8942n242 <<< 3646089)
theorem block8701n483eq : catRows 15129 (row 9 41 41 P) 483 8701 = block8701n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 8701 block8701n241 block8942n242 block8701n241eq block8942n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9184n121 := eval% (catRows 15129 (row 9 41 41 P) 121 9184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9184n121eq : catRows 15129 (row 9 41 41 P) 121 9184 = block9184n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9305n121 := eval% (catRows 15129 (row 9 41 41 P) 121 9305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9305n121eq : catRows 15129 (row 9 41 41 P) 121 9305 = block9305n121 := by decide +kernel
def block9184n242 := block9184n121 + (block9305n121 <<< 1830609)
theorem block9184n242eq : catRows 15129 (row 9 41 41 P) 242 9184 = block9184n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 9184 block9184n121 block9305n121 block9184n121eq block9305n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9426n121 := eval% (catRows 15129 (row 9 41 41 P) 121 9426)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9426n121eq : catRows 15129 (row 9 41 41 P) 121 9426 = block9426n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9547n121 := eval% (catRows 15129 (row 9 41 41 P) 121 9547)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9547n121eq : catRows 15129 (row 9 41 41 P) 121 9547 = block9547n121 := by decide +kernel
def block9426n242 := block9426n121 + (block9547n121 <<< 1830609)
theorem block9426n242eq : catRows 15129 (row 9 41 41 P) 242 9426 = block9426n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 9426 block9426n121 block9547n121 block9426n121eq block9547n121eq
def block9184n484 := block9184n242 + (block9426n242 <<< 3661218)
theorem block9184n484eq : catRows 15129 (row 9 41 41 P) 484 9184 = block9184n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 9184 block9184n242 block9426n242 block9184n242eq block9426n242eq
def block8701n967 := block8701n483 + (block9184n484 <<< 7307307)
theorem block8701n967eq : catRows 15129 (row 9 41 41 P) 967 8701 = block8701n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 8701 block8701n483 block9184n484 block8701n483eq block9184n484eq
def block7735n1933 := block7735n966 + (block8701n967 <<< 14614614)
theorem block7735n1933eq : catRows 15129 (row 9 41 41 P) 1933 7735 = block7735n1933 :=
  PivotSteps.join 15129 (row 9 41 41 P) 966 967 7735 block7735n966 block8701n967 block7735n966eq block8701n967eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9668n120 := eval% (catRows 15129 (row 9 41 41 P) 120 9668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9668n120eq : catRows 15129 (row 9 41 41 P) 120 9668 = block9668n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9788n121 := eval% (catRows 15129 (row 9 41 41 P) 121 9788)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9788n121eq : catRows 15129 (row 9 41 41 P) 121 9788 = block9788n121 := by decide +kernel
def block9668n241 := block9668n120 + (block9788n121 <<< 1815480)
theorem block9668n241eq : catRows 15129 (row 9 41 41 P) 241 9668 = block9668n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 9668 block9668n120 block9788n121 block9668n120eq block9788n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9909n121 := eval% (catRows 15129 (row 9 41 41 P) 121 9909)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9909n121eq : catRows 15129 (row 9 41 41 P) 121 9909 = block9909n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10030n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10030)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10030n121eq : catRows 15129 (row 9 41 41 P) 121 10030 = block10030n121 := by decide +kernel
def block9909n242 := block9909n121 + (block10030n121 <<< 1830609)
theorem block9909n242eq : catRows 15129 (row 9 41 41 P) 242 9909 = block9909n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 9909 block9909n121 block10030n121 block9909n121eq block10030n121eq
def block9668n483 := block9668n241 + (block9909n242 <<< 3646089)
theorem block9668n483eq : catRows 15129 (row 9 41 41 P) 483 9668 = block9668n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 9668 block9668n241 block9909n242 block9668n241eq block9909n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10151n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10151)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10151n121eq : catRows 15129 (row 9 41 41 P) 121 10151 = block10151n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10272n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10272)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10272n121eq : catRows 15129 (row 9 41 41 P) 121 10272 = block10272n121 := by decide +kernel
def block10151n242 := block10151n121 + (block10272n121 <<< 1830609)
theorem block10151n242eq : catRows 15129 (row 9 41 41 P) 242 10151 = block10151n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 10151 block10151n121 block10272n121 block10151n121eq block10272n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10393n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10393)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10393n121eq : catRows 15129 (row 9 41 41 P) 121 10393 = block10393n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10514n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10514)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10514n121eq : catRows 15129 (row 9 41 41 P) 121 10514 = block10514n121 := by decide +kernel
def block10393n242 := block10393n121 + (block10514n121 <<< 1830609)
theorem block10393n242eq : catRows 15129 (row 9 41 41 P) 242 10393 = block10393n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 10393 block10393n121 block10514n121 block10393n121eq block10514n121eq
def block10151n484 := block10151n242 + (block10393n242 <<< 3661218)
theorem block10151n484eq : catRows 15129 (row 9 41 41 P) 484 10151 = block10151n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 10151 block10151n242 block10393n242 block10151n242eq block10393n242eq
def block9668n967 := block9668n483 + (block10151n484 <<< 7307307)
theorem block9668n967eq : catRows 15129 (row 9 41 41 P) 967 9668 = block9668n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 9668 block9668n483 block10151n484 block9668n483eq block10151n484eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10635n120 := eval% (catRows 15129 (row 9 41 41 P) 120 10635)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10635n120eq : catRows 15129 (row 9 41 41 P) 120 10635 = block10635n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10755n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10755n121eq : catRows 15129 (row 9 41 41 P) 121 10755 = block10755n121 := by decide +kernel
def block10635n241 := block10635n120 + (block10755n121 <<< 1815480)
theorem block10635n241eq : catRows 15129 (row 9 41 41 P) 241 10635 = block10635n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 10635 block10635n120 block10755n121 block10635n120eq block10755n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10876n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10876)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10876n121eq : catRows 15129 (row 9 41 41 P) 121 10876 = block10876n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10997n121 := eval% (catRows 15129 (row 9 41 41 P) 121 10997)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10997n121eq : catRows 15129 (row 9 41 41 P) 121 10997 = block10997n121 := by decide +kernel
def block10876n242 := block10876n121 + (block10997n121 <<< 1830609)
theorem block10876n242eq : catRows 15129 (row 9 41 41 P) 242 10876 = block10876n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 10876 block10876n121 block10997n121 block10876n121eq block10997n121eq
def block10635n483 := block10635n241 + (block10876n242 <<< 3646089)
theorem block10635n483eq : catRows 15129 (row 9 41 41 P) 483 10635 = block10635n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 10635 block10635n241 block10876n242 block10635n241eq block10876n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11118n121 := eval% (catRows 15129 (row 9 41 41 P) 121 11118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11118n121eq : catRows 15129 (row 9 41 41 P) 121 11118 = block11118n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11239n121 := eval% (catRows 15129 (row 9 41 41 P) 121 11239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11239n121eq : catRows 15129 (row 9 41 41 P) 121 11239 = block11239n121 := by decide +kernel
def block11118n242 := block11118n121 + (block11239n121 <<< 1830609)
theorem block11118n242eq : catRows 15129 (row 9 41 41 P) 242 11118 = block11118n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 11118 block11118n121 block11239n121 block11118n121eq block11239n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11360n121 := eval% (catRows 15129 (row 9 41 41 P) 121 11360)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11360n121eq : catRows 15129 (row 9 41 41 P) 121 11360 = block11360n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11481n121 := eval% (catRows 15129 (row 9 41 41 P) 121 11481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11481n121eq : catRows 15129 (row 9 41 41 P) 121 11481 = block11481n121 := by decide +kernel
def block11360n242 := block11360n121 + (block11481n121 <<< 1830609)
theorem block11360n242eq : catRows 15129 (row 9 41 41 P) 242 11360 = block11360n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 11360 block11360n121 block11481n121 block11360n121eq block11481n121eq
def block11118n484 := block11118n242 + (block11360n242 <<< 3661218)
theorem block11118n484eq : catRows 15129 (row 9 41 41 P) 484 11118 = block11118n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 11118 block11118n242 block11360n242 block11118n242eq block11360n242eq
def block10635n967 := block10635n483 + (block11118n484 <<< 7307307)
theorem block10635n967eq : catRows 15129 (row 9 41 41 P) 967 10635 = block10635n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 10635 block10635n483 block11118n484 block10635n483eq block11118n484eq
def block9668n1934 := block9668n967 + (block10635n967 <<< 14629743)
theorem block9668n1934eq : catRows 15129 (row 9 41 41 P) 1934 9668 = block9668n1934 :=
  PivotSteps.join 15129 (row 9 41 41 P) 967 967 9668 block9668n967 block10635n967 block9668n967eq block10635n967eq
def block7735n3867 := block7735n1933 + (block9668n1934 <<< 29244357)
theorem block7735n3867eq : catRows 15129 (row 9 41 41 P) 3867 7735 = block7735n3867 :=
  PivotSteps.join 15129 (row 9 41 41 P) 1933 1934 7735 block7735n1933 block9668n1934 block7735n1933eq block9668n1934eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11602n120 := eval% (catRows 15129 (row 9 41 41 P) 120 11602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11602n120eq : catRows 15129 (row 9 41 41 P) 120 11602 = block11602n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11722n121 := eval% (catRows 15129 (row 9 41 41 P) 121 11722)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11722n121eq : catRows 15129 (row 9 41 41 P) 121 11722 = block11722n121 := by decide +kernel
def block11602n241 := block11602n120 + (block11722n121 <<< 1815480)
theorem block11602n241eq : catRows 15129 (row 9 41 41 P) 241 11602 = block11602n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 11602 block11602n120 block11722n121 block11602n120eq block11722n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11843n121 := eval% (catRows 15129 (row 9 41 41 P) 121 11843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11843n121eq : catRows 15129 (row 9 41 41 P) 121 11843 = block11843n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11964n121 := eval% (catRows 15129 (row 9 41 41 P) 121 11964)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11964n121eq : catRows 15129 (row 9 41 41 P) 121 11964 = block11964n121 := by decide +kernel
def block11843n242 := block11843n121 + (block11964n121 <<< 1830609)
theorem block11843n242eq : catRows 15129 (row 9 41 41 P) 242 11843 = block11843n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 11843 block11843n121 block11964n121 block11843n121eq block11964n121eq
def block11602n483 := block11602n241 + (block11843n242 <<< 3646089)
theorem block11602n483eq : catRows 15129 (row 9 41 41 P) 483 11602 = block11602n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 11602 block11602n241 block11843n242 block11602n241eq block11843n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12085n121 := eval% (catRows 15129 (row 9 41 41 P) 121 12085)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12085n121eq : catRows 15129 (row 9 41 41 P) 121 12085 = block12085n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12206n121 := eval% (catRows 15129 (row 9 41 41 P) 121 12206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12206n121eq : catRows 15129 (row 9 41 41 P) 121 12206 = block12206n121 := by decide +kernel
def block12085n242 := block12085n121 + (block12206n121 <<< 1830609)
theorem block12085n242eq : catRows 15129 (row 9 41 41 P) 242 12085 = block12085n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 12085 block12085n121 block12206n121 block12085n121eq block12206n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12327n121 := eval% (catRows 15129 (row 9 41 41 P) 121 12327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12327n121eq : catRows 15129 (row 9 41 41 P) 121 12327 = block12327n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12448n121 := eval% (catRows 15129 (row 9 41 41 P) 121 12448)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12448n121eq : catRows 15129 (row 9 41 41 P) 121 12448 = block12448n121 := by decide +kernel
def block12327n242 := block12327n121 + (block12448n121 <<< 1830609)
theorem block12327n242eq : catRows 15129 (row 9 41 41 P) 242 12327 = block12327n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 12327 block12327n121 block12448n121 block12327n121eq block12448n121eq
def block12085n484 := block12085n242 + (block12327n242 <<< 3661218)
theorem block12085n484eq : catRows 15129 (row 9 41 41 P) 484 12085 = block12085n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 12085 block12085n242 block12327n242 block12085n242eq block12327n242eq
def block11602n967 := block11602n483 + (block12085n484 <<< 7307307)
theorem block11602n967eq : catRows 15129 (row 9 41 41 P) 967 11602 = block11602n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 11602 block11602n483 block12085n484 block11602n483eq block12085n484eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12569n120 := eval% (catRows 15129 (row 9 41 41 P) 120 12569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12569n120eq : catRows 15129 (row 9 41 41 P) 120 12569 = block12569n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12689n121 := eval% (catRows 15129 (row 9 41 41 P) 121 12689)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12689n121eq : catRows 15129 (row 9 41 41 P) 121 12689 = block12689n121 := by decide +kernel
def block12569n241 := block12569n120 + (block12689n121 <<< 1815480)
theorem block12569n241eq : catRows 15129 (row 9 41 41 P) 241 12569 = block12569n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 12569 block12569n120 block12689n121 block12569n120eq block12689n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12810n121 := eval% (catRows 15129 (row 9 41 41 P) 121 12810)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12810n121eq : catRows 15129 (row 9 41 41 P) 121 12810 = block12810n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12931n121 := eval% (catRows 15129 (row 9 41 41 P) 121 12931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12931n121eq : catRows 15129 (row 9 41 41 P) 121 12931 = block12931n121 := by decide +kernel
def block12810n242 := block12810n121 + (block12931n121 <<< 1830609)
theorem block12810n242eq : catRows 15129 (row 9 41 41 P) 242 12810 = block12810n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 12810 block12810n121 block12931n121 block12810n121eq block12931n121eq
def block12569n483 := block12569n241 + (block12810n242 <<< 3646089)
theorem block12569n483eq : catRows 15129 (row 9 41 41 P) 483 12569 = block12569n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 12569 block12569n241 block12810n242 block12569n241eq block12810n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13052n121 := eval% (catRows 15129 (row 9 41 41 P) 121 13052)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13052n121eq : catRows 15129 (row 9 41 41 P) 121 13052 = block13052n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13173n121 := eval% (catRows 15129 (row 9 41 41 P) 121 13173)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13173n121eq : catRows 15129 (row 9 41 41 P) 121 13173 = block13173n121 := by decide +kernel
def block13052n242 := block13052n121 + (block13173n121 <<< 1830609)
theorem block13052n242eq : catRows 15129 (row 9 41 41 P) 242 13052 = block13052n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 13052 block13052n121 block13173n121 block13052n121eq block13173n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13294n121 := eval% (catRows 15129 (row 9 41 41 P) 121 13294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13294n121eq : catRows 15129 (row 9 41 41 P) 121 13294 = block13294n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13415n121 := eval% (catRows 15129 (row 9 41 41 P) 121 13415)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13415n121eq : catRows 15129 (row 9 41 41 P) 121 13415 = block13415n121 := by decide +kernel
def block13294n242 := block13294n121 + (block13415n121 <<< 1830609)
theorem block13294n242eq : catRows 15129 (row 9 41 41 P) 242 13294 = block13294n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 13294 block13294n121 block13415n121 block13294n121eq block13415n121eq
def block13052n484 := block13052n242 + (block13294n242 <<< 3661218)
theorem block13052n484eq : catRows 15129 (row 9 41 41 P) 484 13052 = block13052n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 13052 block13052n242 block13294n242 block13052n242eq block13294n242eq
def block12569n967 := block12569n483 + (block13052n484 <<< 7307307)
theorem block12569n967eq : catRows 15129 (row 9 41 41 P) 967 12569 = block12569n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 12569 block12569n483 block13052n484 block12569n483eq block13052n484eq
def block11602n1934 := block11602n967 + (block12569n967 <<< 14629743)
theorem block11602n1934eq : catRows 15129 (row 9 41 41 P) 1934 11602 = block11602n1934 :=
  PivotSteps.join 15129 (row 9 41 41 P) 967 967 11602 block11602n967 block12569n967 block11602n967eq block12569n967eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13536n120 := eval% (catRows 15129 (row 9 41 41 P) 120 13536)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13536n120eq : catRows 15129 (row 9 41 41 P) 120 13536 = block13536n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13656n121 := eval% (catRows 15129 (row 9 41 41 P) 121 13656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13656n121eq : catRows 15129 (row 9 41 41 P) 121 13656 = block13656n121 := by decide +kernel
def block13536n241 := block13536n120 + (block13656n121 <<< 1815480)
theorem block13536n241eq : catRows 15129 (row 9 41 41 P) 241 13536 = block13536n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 13536 block13536n120 block13656n121 block13536n120eq block13656n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13777n121 := eval% (catRows 15129 (row 9 41 41 P) 121 13777)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13777n121eq : catRows 15129 (row 9 41 41 P) 121 13777 = block13777n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13898n121 := eval% (catRows 15129 (row 9 41 41 P) 121 13898)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13898n121eq : catRows 15129 (row 9 41 41 P) 121 13898 = block13898n121 := by decide +kernel
def block13777n242 := block13777n121 + (block13898n121 <<< 1830609)
theorem block13777n242eq : catRows 15129 (row 9 41 41 P) 242 13777 = block13777n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 13777 block13777n121 block13898n121 block13777n121eq block13898n121eq
def block13536n483 := block13536n241 + (block13777n242 <<< 3646089)
theorem block13536n483eq : catRows 15129 (row 9 41 41 P) 483 13536 = block13536n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 13536 block13536n241 block13777n242 block13536n241eq block13777n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14019n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14019)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14019n121eq : catRows 15129 (row 9 41 41 P) 121 14019 = block14019n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14140n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14140)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14140n121eq : catRows 15129 (row 9 41 41 P) 121 14140 = block14140n121 := by decide +kernel
def block14019n242 := block14019n121 + (block14140n121 <<< 1830609)
theorem block14019n242eq : catRows 15129 (row 9 41 41 P) 242 14019 = block14019n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 14019 block14019n121 block14140n121 block14019n121eq block14140n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14261n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14261)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14261n121eq : catRows 15129 (row 9 41 41 P) 121 14261 = block14261n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14382n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14382)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14382n121eq : catRows 15129 (row 9 41 41 P) 121 14382 = block14382n121 := by decide +kernel
def block14261n242 := block14261n121 + (block14382n121 <<< 1830609)
theorem block14261n242eq : catRows 15129 (row 9 41 41 P) 242 14261 = block14261n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 14261 block14261n121 block14382n121 block14261n121eq block14382n121eq
def block14019n484 := block14019n242 + (block14261n242 <<< 3661218)
theorem block14019n484eq : catRows 15129 (row 9 41 41 P) 484 14019 = block14019n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 14019 block14019n242 block14261n242 block14019n242eq block14261n242eq
def block13536n967 := block13536n483 + (block14019n484 <<< 7307307)
theorem block13536n967eq : catRows 15129 (row 9 41 41 P) 967 13536 = block13536n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 13536 block13536n483 block14019n484 block13536n483eq block14019n484eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14503n120 := eval% (catRows 15129 (row 9 41 41 P) 120 14503)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14503n120eq : catRows 15129 (row 9 41 41 P) 120 14503 = block14503n120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14623n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14623)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14623n121eq : catRows 15129 (row 9 41 41 P) 121 14623 = block14623n121 := by decide +kernel
def block14503n241 := block14503n120 + (block14623n121 <<< 1815480)
theorem block14503n241eq : catRows 15129 (row 9 41 41 P) 241 14503 = block14503n241 :=
  PivotSteps.join 15129 (row 9 41 41 P) 120 121 14503 block14503n120 block14623n121 block14503n120eq block14623n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14744n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14744n121eq : catRows 15129 (row 9 41 41 P) 121 14744 = block14744n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14865n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14865)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14865n121eq : catRows 15129 (row 9 41 41 P) 121 14865 = block14865n121 := by decide +kernel
def block14744n242 := block14744n121 + (block14865n121 <<< 1830609)
theorem block14744n242eq : catRows 15129 (row 9 41 41 P) 242 14744 = block14744n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 14744 block14744n121 block14865n121 block14744n121eq block14865n121eq
def block14503n483 := block14503n241 + (block14744n242 <<< 3646089)
theorem block14503n483eq : catRows 15129 (row 9 41 41 P) 483 14503 = block14503n483 :=
  PivotSteps.join 15129 (row 9 41 41 P) 241 242 14503 block14503n241 block14744n242 block14503n241eq block14744n242eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14986n121 := eval% (catRows 15129 (row 9 41 41 P) 121 14986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14986n121eq : catRows 15129 (row 9 41 41 P) 121 14986 = block14986n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15107n121 := eval% (catRows 15129 (row 9 41 41 P) 121 15107)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15107n121eq : catRows 15129 (row 9 41 41 P) 121 15107 = block15107n121 := by decide +kernel
def block14986n242 := block14986n121 + (block15107n121 <<< 1830609)
theorem block14986n242eq : catRows 15129 (row 9 41 41 P) 242 14986 = block14986n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 14986 block14986n121 block15107n121 block14986n121eq block15107n121eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15228n121 := eval% (catRows 15129 (row 9 41 41 P) 121 15228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15228n121eq : catRows 15129 (row 9 41 41 P) 121 15228 = block15228n121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block15349n121 := eval% (catRows 15129 (row 9 41 41 P) 121 15349)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15349n121eq : catRows 15129 (row 9 41 41 P) 121 15349 = block15349n121 := by decide +kernel
def block15228n242 := block15228n121 + (block15349n121 <<< 1830609)
theorem block15228n242eq : catRows 15129 (row 9 41 41 P) 242 15228 = block15228n242 :=
  PivotSteps.join 15129 (row 9 41 41 P) 121 121 15228 block15228n121 block15349n121 block15228n121eq block15349n121eq
def block14986n484 := block14986n242 + (block15228n242 <<< 3661218)
theorem block14986n484eq : catRows 15129 (row 9 41 41 P) 484 14986 = block14986n484 :=
  PivotSteps.join 15129 (row 9 41 41 P) 242 242 14986 block14986n242 block15228n242 block14986n242eq block15228n242eq
def block14503n967 := block14503n483 + (block14986n484 <<< 7307307)
theorem block14503n967eq : catRows 15129 (row 9 41 41 P) 967 14503 = block14503n967 :=
  PivotSteps.join 15129 (row 9 41 41 P) 483 484 14503 block14503n483 block14986n484 block14503n483eq block14986n484eq
def block13536n1934 := block13536n967 + (block14503n967 <<< 14629743)
theorem block13536n1934eq : catRows 15129 (row 9 41 41 P) 1934 13536 = block13536n1934 :=
  PivotSteps.join 15129 (row 9 41 41 P) 967 967 13536 block13536n967 block14503n967 block13536n967eq block14503n967eq
def block11602n3868 := block11602n1934 + (block13536n1934 <<< 29259486)
theorem block11602n3868eq : catRows 15129 (row 9 41 41 P) 3868 11602 = block11602n3868 :=
  PivotSteps.join 15129 (row 9 41 41 P) 1934 1934 11602 block11602n1934 block13536n1934 block11602n1934eq block13536n1934eq
def block7735n7735 := block7735n3867 + (block11602n3868 <<< 58503843)
theorem block7735n7735eq : catRows 15129 (row 9 41 41 P) 7735 7735 = block7735n7735 :=
  PivotSteps.join 15129 (row 9 41 41 P) 3867 3868 7735 block7735n3867 block11602n3868 block7735n3867eq block11602n3868eq
def block0n15470 := block0n7735 + (block7735n7735 <<< 117022815)
theorem block0n15470eq : catRows 15129 (row 9 41 41 P) 15470 0 = block0n15470 :=
  PivotSteps.join 15129 (row 9 41 41 P) 7735 7735 0 block0n7735 block7735n7735 block0n7735eq block7735n7735eq
def initialWord := block0n15470
theorem initialEq : catRows 15129 (row 9 41 41 P) 15470 0 = initialWord := block0n15470eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 15129 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 15129 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 15129 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 15129 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 15129 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 15129 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 15129 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 15129 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 15129 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 15129 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 15129 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 15129 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 15129 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 15129 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 15129 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 15129 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 15129 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 15129 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 15129 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 15129 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 15129 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 15129 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 15129 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 15129 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 15129 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 15129 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 15129 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 15129 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 15129 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 15129 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 15129 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 15129 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 15129 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 15129 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 15129 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 15129 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 15129 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 15129 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 15129 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 15129 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 15129 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 15129 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 15129 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 15129 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 15129 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 15129 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 15129 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 15129 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 15129 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 15129 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 15129 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 15129 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 15129 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 15129 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 15129 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 15129 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 15129 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 15129 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 15129 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 15129 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 15129 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 15129 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 15129 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 15129 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 15129 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 15129 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 15129 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 15129 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 15129 mask 11 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 15129 mask 11 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 15129 mask 11 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 15129 mask 11 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 15129 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 15129 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 15129 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 15129 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 15129 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 15129 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 15129 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 15129 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 15129 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 15129 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 15129 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 15129 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 15129 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 15129 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 15129 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 15129 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 15129 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 15129 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 15129 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 15129 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 15129 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 15129 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 15129 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 15129 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 15129 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 15129 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 15129 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 15129 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 15129 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 15129 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 15129 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 15129 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 15129 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 15129 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 15129 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 15129 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 15129 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 15129 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 15129 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 15129 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 15129 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 15129 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 15129 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 15129 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 15129 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 15129 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 15129 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 15129 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 15129 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 15129 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 15129 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 15129 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 15129 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 15129 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 15129 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 15129 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 15129 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 15129 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 15129 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 15129 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 15129 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 15129 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 15129 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 15129 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 15129 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 15129 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 15129 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 15129 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 15129 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 15129 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 15129 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 15129 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 15129 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 15129 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 15129 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 15129 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 15129 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 15129 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 15129 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 15129 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 15129 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 15129 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 15129 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 15129 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 15129 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 15129 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 15129 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 15129 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 15129 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 15129 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 15129 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 15129 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 15129 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 15129 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 15129 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 15129 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 15129 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 15129 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 15129 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 15129 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 15129 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 15129 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 15129 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 15129 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 15129 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 15129 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 15129 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 15129 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 15129 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 15129 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 15129 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 15129 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 15129 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 15129 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 15129 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 15129 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 15129 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 15129 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 15129 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 15129 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 15129 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 15129 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 15129 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 15129 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 15129 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 15129 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 15129 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 15129 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 15129 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 15129 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 15129 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 15129 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 15129 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 15129 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 15129 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 15129 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 15129 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 15129 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 15129 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 15129 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 15129 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 15129 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 15129 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 15129 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 15129 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 15129 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 15129 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 15129 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 15129 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 15129 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 15129 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 15129 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 15129 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 15129 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 15129 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 15129 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 15129 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 15129 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 15129 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 15129 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 15129 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 15129 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 15129 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 15129 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 15129 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 15129 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 15129 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 15129 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 15129 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 15129 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 15129 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 15129 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 15129 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 15129 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 15129 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 15129 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 15129 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 15129 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 15129 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 15129 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 15129 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 15129 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 15129 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 15129 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 15129 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 15129 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 15129 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 15129 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 15129 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 15129 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 15129 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 15129 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 15129 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 15129 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 15129 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 15129 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 15129 mask 11 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 15129 mask 11 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 15129 mask 11 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 15129 mask 11 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 15129 mask 11 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 15129 mask 11 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 15129 mask 11 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 15129 mask 11 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 15129 mask 11 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 15129 mask 11 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 15129 mask 11 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 15129 mask 11 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 15129 mask 11 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 15129 mask 11 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 15129 mask 11 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 15129 mask 11 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 15129 mask 11 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 15129 mask 11 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 15129 mask 11 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 15129 mask 11 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 15129 mask 11 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 15129 mask 11 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 15129 mask 11 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 15129 mask 11 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 15129 mask 11 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 15129 mask 11 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 15129 mask 11 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 15129 mask 11 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 15129 mask 11 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 15129 mask 11 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 15129 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 15129 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 15129 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 15129 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 15129 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 15129 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 15129 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 15129 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 15129 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 15129 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 15129 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 15129 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 15129 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 15129 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 15129 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 15129 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 15129 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 15129 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 15129 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 15129 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 15129 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 15129 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 15129 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 15129 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 15129 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 15129 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 15129 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 15129 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 15129 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 15129 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 15129 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 15129 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 15129 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 15129 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 15129 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 15129 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 15129 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 15129 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 15129 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 15129 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 15129 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 15129 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 15129 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 15129 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 15129 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 15129 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 15129 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 15129 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 15129 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 15129 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 15129 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 15129 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 15129 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 15129 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 15129 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 15129 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 15129 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 15129 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 15129 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 15129 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 15129 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 15129 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 15129 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 15129 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 15129 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 15129 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 15129 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 15129 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 15129 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 15129 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 15129 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 15129 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 15129 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 15129 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 15129 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 15129 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 15129 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 15129 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 15129 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 15129 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 15129 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 15129 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 15129 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 15129 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 15129 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 15129 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 15129 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 15129 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 15129 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 15129 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 15129 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 15129 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 15129 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 15129 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 15129 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 15129 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 15129 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 15129 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 15129 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 15129 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 15129 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 15129 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 15129 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 15129 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 15129 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 15129 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 15129 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 15129 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 15129 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 15129 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 15129 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 15129 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 15129 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 15129 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 15129 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 15129 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 15129 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 15129 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 15129 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 15129 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 15129 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 15129 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 15129 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 15129 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 15129 mask 12 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 15129 mask 12 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 15129 mask 12 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 15129 mask 12 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 15129 mask 12 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 15129 mask 12 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 15129 mask 12 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 15129 mask 12 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 15129 mask 12 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 15129 mask 12 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 15129 mask 12 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 15129 mask 12 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 15129 mask 12 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 15129 mask 12 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 15129 mask 12 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 15129 mask 12 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 15129 mask 12 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 15129 mask 12 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 15129 mask 12 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 15129 mask 12 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 15129 mask 12 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 15129 mask 12 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 15129 mask 12 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 15129 mask 12 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 15129 mask 12 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 15129 mask 12 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 15129 mask 12 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 15129 mask 12 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 15129 mask 12 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 15129 mask 12 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 15129 mask 12 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 15129 mask 12 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 15129 mask 12 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 15129 mask 12 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 15129 mask 12 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 15129 mask 12 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 15129 mask 12 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 15129 mask 12 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 15129 mask 12 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 15129 mask 12 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 15129 mask 12 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 15129 mask 12 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 15129 mask 12 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 15129 mask 12 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 15129 mask 12 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 15129 mask 12 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 15129 mask 12 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 15129 mask 12 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 15129 mask 12 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 15129 mask 12 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 15129 mask 12 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 15129 mask 12 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 15129 mask 12 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 15129 mask 12 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 15129 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 15129 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 15129 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 15129 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 15129 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 15129 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 15129 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 15129 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 15129 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 15129 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 15129 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 15129 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 15129 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 15129 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 15129 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 15129 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 15129 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 15129 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 15129 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 15129 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 15129 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 15129 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 15129 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 15129 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 15129 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 15129 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 15129 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 15129 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 15129 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 15129 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 15129 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 15129 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 15129 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 15129 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 15129 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 15129 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 15129 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 15129 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 15129 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 15129 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 15129 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 15129 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 15129 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 15129 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 15129 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 15129 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 15129 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 15129 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 15129 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 15129 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 15129 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 15129 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 15129 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 15129 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 15129 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 15129 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 15129 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 15129 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 15129 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 15129 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 15129 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 15129 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 15129 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 15129 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 15129 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 15129 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 15129 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 15129 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 15129 mask 13 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 15129 mask 13 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 15129 mask 13 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 15129 mask 13 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 15129 mask 13 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 15129 mask 13 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 15129 mask 13 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 15129 mask 13 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 15129 mask 13 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 15129 mask 13 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 15129 mask 13 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 15129 mask 13 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 15129 mask 13 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 15129 mask 13 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 15129 mask 13 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 15129 mask 13 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 15129 mask 13 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 15129 mask 13 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 15129 mask 13 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 15129 mask 13 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 15129 mask 13 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 15129 mask 13 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 15129 mask 13 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 15129 mask 13 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 15129 mask 13 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 15129 mask 13 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 15129 mask 13 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 15129 mask 13 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 15129 mask 13 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 15129 mask 13 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 15129 mask 13 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 15129 mask 13 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 15129 mask 13 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 15129 mask 13 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 15129 mask 13 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 15129 mask 13 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 15129 mask 13 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 15129 mask 13 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 15129 mask 13 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 15129 mask 13 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 15129 mask 13 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 15129 mask 13 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 15129 mask 13 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 15129 mask 13 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 15129 mask 13 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 15129 mask 13 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 15129 mask 13 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 15129 mask 13 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 15129 mask 13 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 15129 mask 13 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 15129 mask 13 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 15129 mask 13 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 15129 mask 13 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 15129 mask 13 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 15129 mask 13 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 15129 mask 13 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 15129 mask 13 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 15129 mask 13 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 15129 mask 13 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 15129 mask 13 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 15129 mask 13 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 15129 mask 13 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 15129 mask 13 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 15129 mask 13 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 15129 mask 13 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 15129 mask 13 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 15129 mask 13 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 15129 mask 13 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 15129 mask 13 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 15129 mask 13 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 15129 mask 13 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 15129 mask 13 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 15129 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 15129 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 15129 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 15129 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 15129 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 15129 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 15129 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 15129 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 15129 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 15129 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 15129 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 15129 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 15129 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 15129 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 15129 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 15129 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 15129 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 15129 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 15129 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 15129 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 15129 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 15129 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 15129 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 15129 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 15129 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 15129 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 15129 mask 14 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 15129 mask 14 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 15129 mask 14 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 15129 mask 14 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 15129 mask 14 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 15129 mask 14 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 15129 mask 14 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 15129 mask 14 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 15129 mask 14 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 15129 mask 14 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 15129 mask 14 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 15129 mask 14 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 15129 mask 14 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 15129 mask 14 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 15129 mask 14 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 15129 mask 14 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 15129 mask 14 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 15129 mask 14 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 15129 mask 14 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 15129 mask 14 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 15129 mask 14 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 15129 mask 14 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 15129 mask 14 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 15129 mask 14 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 15129 mask 14 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 15129 mask 14 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 15129 mask 14 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 15129 mask 14 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 15129 mask 14 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 15129 mask 14 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 15129 mask 14 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 15129 mask 14 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 15129 mask 14 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 15129 mask 14 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 15129 mask 14 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 15129 mask 14 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 15129 mask 14 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 15129 mask 14 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 15129 mask 14 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 15129 mask 14 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 15129 mask 14 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 15129 mask 14 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 15129 mask 14 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 15129 mask 14 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 15129 mask 14 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 15129 mask 14 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 15129 mask 14 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 15129 mask 14 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 15129 mask 14 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 15129 mask 14 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 15129 mask 14 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 15129 mask 14 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 15129 mask 14 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 15129 mask 14 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 15129 mask 14 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 15129 mask 14 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 15129 mask 14 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 15129 mask 14 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 15129 mask 14 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 15129 mask 14 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 15129 mask 14 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 15129 mask 14 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 15129 mask 14 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 15129 mask 14 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 15129 mask 14 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 15129 mask 14 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 15129 mask 14 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 15129 mask 14 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 15129 mask 14 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 15129 mask 14 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 15129 mask 14 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 15129 mask 14 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 15129 mask 14 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 15129 mask 14 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 15129 mask 14 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 15129 mask 14 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 15129 mask 14 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 15129 mask 14 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 15129 mask 14 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 15129 mask 14 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 15129 mask 14 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 15129 mask 14 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 15129 mask 14 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 15129 mask 14 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 15129 mask 14 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 15129 mask 14 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 15129 mask 14 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 15129 mask 14 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 15129 mask 15 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 15129 mask 15 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 15129 mask 15 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 15129 mask 15 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 15129 mask 15 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 15129 mask 15 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 15129 mask 15 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 15129 mask 15 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 15129 mask 15 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 15129 mask 15 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 15129 mask 15 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 15129 mask 15 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 15129 mask 15 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 15129 mask 15 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 15129 mask 15 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 15129 mask 15 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 15129 mask 15 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 15129 mask 15 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 15129 mask 15 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 15129 mask 15 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 15129 mask 15 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 15129 mask 15 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 15129 mask 15 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 15129 mask 15 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 15129 mask 15 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 15129 mask 15 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 15129 mask 15 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 15129 mask 15 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 15129 mask 15 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 15129 mask 15 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 15129 mask 15 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 15129 mask 15 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 15129 mask 15 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 15129 mask 15 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 15129 mask 15 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 15129 mask 15 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 15129 mask 15 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 15129 mask 15 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 15129 mask 15 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 15129 mask 15 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 15129 mask 15 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 15129 mask 15 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 15129 mask 15 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 15129 mask 15 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 15129 mask 15 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 15129 mask 15 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 15129 mask 15 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 15129 mask 15 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 15129 mask 15 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 15129 mask 15 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 15129 mask 15 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 15129 mask 15 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 15129 mask 15 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 15129 mask 15 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 15129 mask 15 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 15129 mask 15 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 15129 mask 15 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 15129 mask 15 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 15129 mask 15 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 15129 mask 15 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 15129 mask 15 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 15129 mask 15 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 15129 mask 15 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 15129 mask 15 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 15129 mask 15 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 15129 mask 15 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 15129 mask 15 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 15129 mask 15 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 15129 mask 15 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 15129 mask 15 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 15129 mask 15 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 15129 mask 15 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 15129 mask 15 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 15129 mask 15 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 15129 mask 15 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 15129 mask 15 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 15129 mask 15 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 15129 mask 15 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 15129 mask 15 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 15129 mask 15 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 15129 mask 15 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 15129 mask 15 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 15129 mask 15 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 15129 mask 15 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 15129 mask 15 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 15129 mask 15 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 15129 mask 15 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 15129 mask 15 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 15129 mask 15 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 15129 mask 15 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 15129 mask 15 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 15129 mask 15 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 15129 mask 16 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 15129 mask 16 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 15129 mask 16 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 15129 mask 16 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 15129 mask 16 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 15129 mask 16 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 15129 mask 16 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 15129 mask 16 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 15129 mask 16 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 15129 mask 16 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 15129 mask 16 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 15129 mask 16 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 15129 mask 16 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 15129 mask 16 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 15129 mask 16 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 15129 mask 16 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 15129 mask 16 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 15129 mask 16 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 15129 mask 16 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 15129 mask 16 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 15129 mask 16 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 15129 mask 16 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 15129 mask 16 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 15129 mask 16 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 15129 mask 16 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 15129 mask 16 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 15129 mask 16 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 15129 mask 16 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 15129 mask 16 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 15129 mask 16 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 15129 mask 16 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 15129 mask 16 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 15129 mask 16 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 15129 mask 16 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 15129 mask 16 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 15129 mask 16 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 15129 mask 16 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 15129 mask 16 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 15129 mask 16 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 15129 mask 16 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 15129 mask 16 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 15129 mask 16 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 15129 mask 16 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 15129 mask 16 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 15129 mask 16 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 15129 mask 16 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 15129 mask 16 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 15129 mask 16 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 15129 mask 16 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 15129 mask 16 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 15129 mask 16 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 15129 mask 16 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 15129 mask 16 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 15129 mask 16 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 15129 mask 16 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 15129 mask 16 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 15129 mask 16 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 15129 mask 16 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 15129 mask 16 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 15129 mask 16 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 15129 mask 16 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 15129 mask 16 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 15129 mask 16 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 15129 mask 16 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 15129 mask 16 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 15129 mask 16 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 15129 mask 16 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 15129 mask 16 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 15129 mask 16 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 15129 mask 16 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 15129 mask 16 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 15129 mask 16 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 15129 mask 16 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 15129 mask 16 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 15129 mask 16 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 15129 mask 16 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 15129 mask 16 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 15129 mask 16 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 15129 mask 17 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 15129 mask 17 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 15129 mask 17 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 15129 mask 17 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 15129 mask 17 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 15129 mask 17 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 15129 mask 17 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 15129 mask 17 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 15129 mask 17 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 15129 mask 17 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 15129 mask 17 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 15129 mask 17 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 15129 mask 17 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 15129 mask 17 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 15129 mask 17 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 15129 mask 17 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 15129 mask 17 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 15129 mask 17 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 15129 mask 17 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 15129 mask 17 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 15129 mask 17 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 15129 mask 17 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 15129 mask 17 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 15129 mask 17 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 15129 mask 17 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 15129 mask 17 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 15129 mask 17 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 15129 mask 17 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 15129 mask 17 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 15129 mask 17 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 15129 mask 17 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 15129 mask 17 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 15129 mask 17 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 15129 mask 17 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 15129 mask 17 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 15129 mask 17 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 15129 mask 17 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 15129 mask 17 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 15129 mask 17 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 15129 mask 17 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 15129 mask 17 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 15129 mask 17 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 15129 mask 17 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 15129 mask 17 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 15129 mask 17 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 15129 mask 17 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 15129 mask 17 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 15129 mask 17 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 15129 mask 17 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 15129 mask 17 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 15129 mask 17 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 15129 mask 17 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 15129 mask 17 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 15129 mask 17 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 15129 mask 17 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 15129 mask 17 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 15129 mask 17 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 15129 mask 17 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 15129 mask 17 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 15129 mask 17 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 15129 mask 17 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 15129 mask 17 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 15129 mask 17 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 15129 mask 17 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 15129 mask 18 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 15129 mask 18 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 15129 mask 18 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 15129 mask 18 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 15129 mask 18 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 15129 mask 18 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 15129 mask 18 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 15129 mask 18 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 15129 mask 18 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 15129 mask 18 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 15129 mask 18 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 15129 mask 18 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 15129 mask 18 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 15129 mask 18 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 15129 mask 18 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 15129 mask 18 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 15129 mask 18 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 15129 mask 18 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 15129 mask 18 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 15129 mask 18 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 15129 mask 18 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 15129 mask 18 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 15129 mask 18 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 15129 mask 18 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 15129 mask 18 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 15129 mask 18 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 15129 mask 18 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 15129 mask 18 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 15129 mask 18 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 15129 mask 18 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 15129 mask 18 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 15129 mask 18 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 15129 mask 18 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 15129 mask 18 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 15129 mask 18 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 15129 mask 18 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 15129 mask 18 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 15129 mask 18 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 15129 mask 18 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 15129 mask 18 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 15129 mask 18 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 15129 mask 18 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 15129 mask 18 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 15129 mask 18 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 15129 mask 18 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 15129 mask 18 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 15129 mask 18 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 15129 mask 18 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 15129 mask 18 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 15129 mask 18 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 15129 mask 18 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 15129 mask 18 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 15129 mask 18 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 15129 mask 18 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 15129 mask 19 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 15129 mask 19 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 15129 mask 19 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 15129 mask 19 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 15129 mask 19 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 15129 mask 19 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 15129 mask 19 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 15129 mask 19 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 15129 mask 19 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 15129 mask 19 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 15129 mask 19 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 15129 mask 19 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 15129 mask 19 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 15129 mask 19 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 15129 mask 19 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 15129 mask 19 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 15129 mask 19 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 15129 mask 19 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 15129 mask 19 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 15129 mask 19 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 15129 mask 19 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 15129 mask 19 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 15129 mask 19 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 15129 mask 19 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 15129 mask 19 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 15129 mask 19 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 15129 mask 19 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 15129 mask 19 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 15129 mask 19 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 15129 mask 19 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 15129 mask 19 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 15129 mask 19 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 15129 mask 19 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 15129 mask 19 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 15129 mask 19 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 15129 mask 19 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 15129 mask 19 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 15129 mask 19 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 15129 mask 19 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 15129 mask 19 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 15129 mask 19 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 15129 mask 19 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 15129 mask 19 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 15129 mask 19 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 15129 mask 19 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 15129 mask 19 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 15129 mask 20 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 15129 mask 20 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 15129 mask 20 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 15129 mask 20 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 15129 mask 20 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 15129 mask 20 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 15129 mask 20 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 15129 mask 20 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 15129 mask 20 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 15129 mask 20 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 15129 mask 20 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 15129 mask 20 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 15129 mask 20 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 15129 mask 20 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 15129 mask 20 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 15129 mask 20 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 15129 mask 20 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 15129 mask 20 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 15129 mask 20 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 15129 mask 20 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 15129 mask 20 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 15129 mask 20 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 15129 mask 20 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 15129 mask 20 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 15129 mask 20 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 15129 mask 20 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 15129 mask 20 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 15129 mask 20 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 15129 mask 20 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 15129 mask 20 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 15129 mask 20 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 15129 mask 20 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 15129 mask 20 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 15129 mask 20 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 15129 mask 20 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 15129 mask 20 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 15129 mask 20 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 15129 mask 20 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 15129 mask 20 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 15129 mask 20 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 15129 mask 21 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 15129 mask 21 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 15129 mask 21 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 15129 mask 21 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 15129 mask 21 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 15129 mask 21 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 15129 mask 21 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 15129 mask 21 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 15129 mask 21 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 15129 mask 21 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 15129 mask 21 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 15129 mask 21 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 15129 mask 21 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 15129 mask 21 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 15129 mask 21 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 15129 mask 21 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 15129 mask 21 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 15129 mask 21 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 15129 mask 21 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 15129 mask 21 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 15129 mask 21 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 15129 mask 21 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 15129 mask 21 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 15129 mask 21 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 15129 mask 21 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 15129 mask 21 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 15129 mask 21 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 15129 mask 21 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 15129 mask 21 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 15129 mask 21 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 15129 mask 21 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 15129 mask 21 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 15129 mask 21 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 15129 mask 21 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 15129 mask 22 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 15129 mask 22 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 15129 mask 22 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 15129 mask 22 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 15129 mask 22 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 15129 mask 22 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 15129 mask 22 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 15129 mask 22 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 15129 mask 22 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 15129 mask 22 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 15129 mask 22 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 15129 mask 22 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 15129 mask 22 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 15129 mask 22 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 15129 mask 22 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 15129 mask 22 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 15129 mask 22 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 15129 mask 22 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 15129 mask 22 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 15129 mask 22 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 15129 mask 22 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 15129 mask 22 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 15129 mask 22 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 15129 mask 22 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 15129 mask 22 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 15129 mask 22 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 15129 mask 22 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 15129 mask 22 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 15129 mask 22 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 15129 mask 22 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 15129 mask 23 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 15129 mask 23 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 15129 mask 23 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 15129 mask 23 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 15129 mask 23 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 15129 mask 23 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 15129 mask 23 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 15129 mask 23 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 15129 mask 23 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 15129 mask 23 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 15129 mask 23 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 15129 mask 23 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 15129 mask 23 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 15129 mask 23 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 15129 mask 23 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 15129 mask 23 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 15129 mask 23 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 15129 mask 23 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 15129 mask 23 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 15129 mask 23 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 15129 mask 23 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 15129 mask 23 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 15129 mask 23 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 15129 mask 23 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 15129 mask 23 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 15129 mask 23 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 15129 mask 24 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 15129 mask 24 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 15129 mask 24 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 15129 mask 24 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 15129 mask 24 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 15129 mask 24 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 15129 mask 24 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 15129 mask 24 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 15129 mask 24 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 15129 mask 24 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 15129 mask 24 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 15129 mask 24 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 15129 mask 24 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 15129 mask 24 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 15129 mask 24 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 15129 mask 24 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 15129 mask 24 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 15129 mask 24 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 15129 mask 24 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 15129 mask 24 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 15129 mask 24 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 15129 mask 24 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 15129 mask 24 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 15129 mask 24 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 15129 mask 25 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 15129 mask 25 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 15129 mask 25 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 15129 mask 25 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 15129 mask 25 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 15129 mask 25 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 15129 mask 25 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 15129 mask 25 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 15129 mask 25 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 15129 mask 25 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 15129 mask 25 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 15129 mask 25 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 15129 mask 25 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 15129 mask 25 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 15129 mask 25 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 15129 mask 25 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 15129 mask 25 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 15129 mask 25 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 15129 mask 25 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 15129 mask 25 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 15129 mask 26 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 15129 mask 26 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 15129 mask 26 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 15129 mask 26 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 15129 mask 26 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 15129 mask 26 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 15129 mask 26 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 15129 mask 26 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 15129 mask 26 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 15129 mask 26 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 15129 mask 26 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 15129 mask 26 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 15129 mask 26 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 15129 mask 26 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 15129 mask 26 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 15129 mask 26 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 15129 mask 26 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 15129 mask 26 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 15129 mask 27 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 15129 mask 27 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 15129 mask 27 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 15129 mask 27 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 15129 mask 27 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 15129 mask 27 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 15129 mask 27 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 15129 mask 27 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 15129 mask 27 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 15129 mask 27 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 15129 mask 27 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 15129 mask 27 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 15129 mask 27 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 15129 mask 27 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 15129 mask 27 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 15129 mask 27 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 15129 mask 28 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 15129 mask 28 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 15129 mask 28 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 15129 mask 28 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 15129 mask 28 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 15129 mask 28 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 15129 mask 28 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 15129 mask 28 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 15129 mask 28 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 15129 mask 28 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 15129 mask 28 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 15129 mask 28 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 15129 mask 28 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 15129 mask 28 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 15129 mask 29 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 15129 mask 29 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 15129 mask 29 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 15129 mask 29 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 15129 mask 29 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 15129 mask 29 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 15129 mask 29 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 15129 mask 29 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 15129 mask 29 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 15129 mask 29 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 15129 mask 29 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 15129 mask 29 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z650 : State := eval% ((advance 15129 mask 29 z649).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step649 : advance 15129 mask 29 z649 = some z650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z651 : State := eval% ((advance 15129 mask 30 z650).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step650 : advance 15129 mask 30 z650 = some z651 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z652 : State := eval% ((advance 15129 mask 30 z651).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step651 : advance 15129 mask 30 z651 = some z652 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z653 : State := eval% ((advance 15129 mask 30 z652).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step652 : advance 15129 mask 30 z652 = some z653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z654 : State := eval% ((advance 15129 mask 30 z653).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step653 : advance 15129 mask 30 z653 = some z654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z655 : State := eval% ((advance 15129 mask 30 z654).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step654 : advance 15129 mask 30 z654 = some z655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z656 : State := eval% ((advance 15129 mask 30 z655).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step655 : advance 15129 mask 30 z655 = some z656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 : State := eval% ((advance 15129 mask 31 z656).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step656 : advance 15129 mask 31 z656 = some z657 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z658 : State := eval% ((advance 15129 mask 31 z657).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step657 : advance 15129 mask 31 z657 = some z658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z659 : State := eval% ((advance 15129 mask 31 z658).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step658 : advance 15129 mask 31 z658 = some z659 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z660 : State := eval% ((advance 15129 mask 31 z659).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step659 : advance 15129 mask 31 z659 = some z660 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z661 : State := eval% ((advance 15129 mask 31 z660).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step660 : advance 15129 mask 31 z660 = some z661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z662 : State := eval% ((advance 15129 mask 32 z661).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step661 : advance 15129 mask 32 z661 = some z662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 : State := eval% ((advance 15129 mask 32 z662).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step662 : advance 15129 mask 32 z662 = some z663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z664 : State := eval% ((advance 15129 mask 32 z663).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step663 : advance 15129 mask 32 z663 = some z664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z665 : State := eval% ((advance 15129 mask 32 z664).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step664 : advance 15129 mask 32 z664 = some z665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z666 : State := eval% ((advance 15129 mask 32 z665).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step665 : advance 15129 mask 32 z665 = some z666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z667 : State := eval% ((advance 15129 mask 33 z666).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step666 : advance 15129 mask 33 z666 = some z667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z668 : State := eval% ((advance 15129 mask 33 z667).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step667 : advance 15129 mask 33 z667 = some z668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z669 : State := eval% ((advance 15129 mask 33 z668).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step668 : advance 15129 mask 33 z668 = some z669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 : State := eval% ((advance 15129 mask 33 z669).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step669 : advance 15129 mask 33 z669 = some z670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z671 : State := eval% ((advance 15129 mask 33 z670).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step670 : advance 15129 mask 33 z670 = some z671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z672 : State := eval% ((advance 15129 mask 34 z671).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step671 : advance 15129 mask 34 z671 = some z672 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z673 : State := eval% ((advance 15129 mask 34 z672).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step672 : advance 15129 mask 34 z672 = some z673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z674 : State := eval% ((advance 15129 mask 34 z673).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step673 : advance 15129 mask 34 z673 = some z674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z675 : State := eval% ((advance 15129 mask 34 z674).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step674 : advance 15129 mask 34 z674 = some z675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z676 : State := eval% ((advance 15129 mask 35 z675).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step675 : advance 15129 mask 35 z675 = some z676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z677 : State := eval% ((advance 15129 mask 35 z676).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step676 : advance 15129 mask 35 z676 = some z677 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z678 : State := eval% ((advance 15129 mask 35 z677).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step677 : advance 15129 mask 35 z677 = some z678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z679 : State := eval% ((advance 15129 mask 35 z678).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step678 : advance 15129 mask 35 z678 = some z679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z680 : State := eval% ((advance 15129 mask 36 z679).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step679 : advance 15129 mask 36 z679 = some z680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z681 : State := eval% ((advance 15129 mask 36 z680).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step680 : advance 15129 mask 36 z680 = some z681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 : State := eval% ((advance 15129 mask 36 z681).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step681 : advance 15129 mask 36 z681 = some z682 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z683 : State := eval% ((advance 15129 mask 37 z682).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step682 : advance 15129 mask 37 z682 = some z683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z684 : State := eval% ((advance 15129 mask 37 z683).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step683 : advance 15129 mask 37 z683 = some z684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z685 : State := eval% ((advance 15129 mask 37 z684).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step684 : advance 15129 mask 37 z684 = some z685 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z686 : State := eval% ((advance 15129 mask 38 z685).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step685 : advance 15129 mask 38 z685 = some z686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z687 : State := eval% ((advance 15129 mask 38 z686).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step686 : advance 15129 mask 38 z686 = some z687 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z688 : State := eval% ((advance 15129 mask 38 z687).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step687 : advance 15129 mask 38 z687 = some z688 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z689 : State := eval% ((advance 15129 mask 39 z688).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step688 : advance 15129 mask 39 z688 = some z689 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z690 : State := eval% ((advance 15129 mask 39 z689).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step689 : advance 15129 mask 39 z689 = some z690 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z691 : State := eval% ((advance 15129 mask 39 z690).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step690 : advance 15129 mask 39 z690 = some z691 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z692 : State := eval% ((advance 15129 mask 40 z691).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step691 : advance 15129 mask 40 z691 = some z692 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z693 : State := eval% ((advance 15129 mask 40 z692).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step692 : advance 15129 mask 40 z692 = some z693 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z694 : State := eval% ((advance 15129 mask 40 z693).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step693 : advance 15129 mask 40 z693 = some z694 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z695 : State := eval% ((advance 15129 mask 41 z694).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step694 : advance 15129 mask 41 z694 = some z695 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z696 : State := eval% ((advance 15129 mask 41 z695).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step695 : advance 15129 mask 41 z695 = some z696 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z697 : State := eval% ((advance 15129 mask 42 z696).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step696 : advance 15129 mask 42 z696 = some z697 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z698 : State := eval% ((advance 15129 mask 42 z697).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step697 : advance 15129 mask 42 z697 = some z698 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z699 : State := eval% ((advance 15129 mask 43 z698).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step698 : advance 15129 mask 43 z698 = some z699 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z700 : State := eval% ((advance 15129 mask 43 z699).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step699 : advance 15129 mask 43 z699 = some z700 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z701 : State := eval% ((advance 15129 mask 44 z700).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step700 : advance 15129 mask 44 z700 = some z701 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z702 : State := eval% ((advance 15129 mask 44 z701).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step701 : advance 15129 mask 44 z701 = some z702 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z703 : State := eval% ((advance 15129 mask 45 z702).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step702 : advance 15129 mask 45 z702 = some z703 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z704 : State := eval% ((advance 15129 mask 45 z703).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step703 : advance 15129 mask 45 z703 = some z704 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z705 : State := eval% ((advance 15129 mask 46 z704).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step704 : advance 15129 mask 46 z704 = some z705 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z706 : State := eval% ((advance 15129 mask 46 z705).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step705 : advance 15129 mask 46 z705 = some z706 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z707 : State := eval% ((advance 15129 mask 47 z706).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step706 : advance 15129 mask 47 z706 = some z707 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z708 : State := eval% ((advance 15129 mask 48 z707).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step707 : advance 15129 mask 48 z707 = some z708 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z709 : State := eval% ((advance 15129 mask 48 z708).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step708 : advance 15129 mask 48 z708 = some z709 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z710 : State := eval% ((advance 15129 mask 49 z709).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step709 : advance 15129 mask 49 z709 = some z710 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z711 : State := eval% ((advance 15129 mask 50 z710).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step710 : advance 15129 mask 50 z710 = some z711 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z712 : State := eval% ((advance 15129 mask 50 z711).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step711 : advance 15129 mask 50 z711 = some z712 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z713 : State := eval% ((advance 15129 mask 51 z712).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step712 : advance 15129 mask 51 z712 = some z713 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z714 : State := eval% ((advance 15129 mask 52 z713).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step713 : advance 15129 mask 52 z713 = some z714 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z715 : State := eval% ((advance 15129 mask 53 z714).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step714 : advance 15129 mask 53 z714 = some z715 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z716 : State := eval% ((advance 15129 mask 54 z715).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step715 : advance 15129 mask 54 z715 = some z716 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z717 : State := eval% ((advance 15129 mask 55 z716).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step716 : advance 15129 mask 55 z716 = some z717 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z718 : State := eval% ((advance 15129 mask 56 z717).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step717 : advance 15129 mask 56 z717 = some z718 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z719 : State := eval% ((advance 15129 mask 57 z718).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step718 : advance 15129 mask 57 z718 = some z719 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z720 : State := eval% ((advance 15129 mask 58 z719).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step719 : advance 15129 mask 58 z719 = some z720 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z721 : State := eval% ((advance 15129 mask 59 z720).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step720 : advance 15129 mask 59 z720 = some z721 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z722 : State := eval% ((advance 15129 mask 61 z721).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step721 : advance 15129 mask 61 z721 = some z722 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z723 : State := eval% ((advance 15129 mask 62 z722).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step722 : advance 15129 mask 62 z722 = some z723 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z724 : State := eval% ((advance 15129 mask 64 z723).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step723 : advance 15129 mask 64 z723 = some z724 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z725 : State := eval% ((advance 15129 mask 65 z724).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step724 : advance 15129 mask 65 z724 = some z725 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z726 : State := eval% ((advance 15129 mask 67 z725).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step725 : advance 15129 mask 67 z725 = some z726 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z727 : State := eval% ((advance 15129 mask 69 z726).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step726 : advance 15129 mask 69 z726 = some z727 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z728 : State := eval% ((advance 15129 mask 71 z727).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step727 : advance 15129 mask 71 z727 = some z728 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z729 : State := eval% ((advance 15129 mask 73 z728).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step728 : advance 15129 mask 73 z728 = some z729 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z730 : State := eval% ((advance 15129 mask 76 z729).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step729 : advance 15129 mask 76 z729 = some z730 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z731 : State := eval% ((advance 15129 mask 78 z730).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step730 : advance 15129 mask 78 z730 = some z731 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z732 : State := eval% ((advance 15129 mask 81 z731).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step731 : advance 15129 mask 81 z731 = some z732 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z733 : State := eval% ((advance 15129 mask 85 z732).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step732 : advance 15129 mask 85 z732 = some z733 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z734 : State := eval% ((advance 15129 mask 89 z733).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step733 : advance 15129 mask 89 z733 = some z734 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z735 : State := eval% ((advance 15129 mask 93 z734).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step734 : advance 15129 mask 93 z734 = some z735 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z736 : State := eval% ((advance 15129 mask 98 z735).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step735 : advance 15129 mask 98 z735 = some z736 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z737 : State := eval% ((advance 15129 mask 104 z736).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step736 : advance 15129 mask 104 z736 = some z737 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z738 : State := eval% ((advance 15129 mask 112 z737).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step737 : advance 15129 mask 112 z737 = some z738 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z739 : State := eval% ((advance 15129 mask 121 z738).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step738 : advance 15129 mask 121 z738 = some z739 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z740 : State := eval% ((advance 15129 mask 133 z739).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step739 : advance 15129 mask 133 z739 = some z740 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z741 : State := eval% ((advance 15129 mask 148 z740).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step740 : advance 15129 mask 148 z740 = some z741 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z742 : State := eval% ((advance 15129 mask 171 z741).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step741 : advance 15129 mask 171 z741 = some z742 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z743 : State := eval% ((advance 15129 mask 208 z742).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step742 : advance 15129 mask 208 z742 = some z743 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z744 : State := eval% ((advance 15129 mask 282 z743).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step743 : advance 15129 mask 282 z743 = some z744 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z745 : State := eval% ((advance 15129 mask 307 z744).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step744 : advance 15129 mask 307 z744 = some z745 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 15129 mask 1 z745 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 41 41 170 P 15469 ops=true :=
  PivotSteps.verify_of_pass 9 41 41 170 P 15469 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 15129 mask 10 15459 z0 z1 step0 (PivotSteps.append 15129 mask 10 15449 z1 z2 step1 (PivotSteps.append 15129 mask 10 15439 z2 z3 step2 (PivotSteps.append 15129 mask 10 15429 z3 z4 step3 (PivotSteps.append 15129 mask 10 15419 z4 z5 step4 (PivotSteps.append 15129 mask 10 15409 z5 z6 step5 (PivotSteps.append 15129 mask 10 15399 z6 z7 step6 (PivotSteps.append 15129 mask 10 15389 z7 z8 step7 (PivotSteps.append 15129 mask 10 15379 z8 z9 step8 (PivotSteps.append 15129 mask 10 15369 z9 z10 step9 (PivotSteps.append 15129 mask 10 15359 z10 z11 step10 (PivotSteps.append 15129 mask 10 15349 z11 z12 step11 (PivotSteps.append 15129 mask 10 15339 z12 z13 step12 (PivotSteps.append 15129 mask 10 15329 z13 z14 step13 (PivotSteps.append 15129 mask 10 15319 z14 z15 step14 (PivotSteps.append 15129 mask 10 15309 z15 z16 step15 (PivotSteps.append 15129 mask 10 15299 z16 z17 step16 (PivotSteps.append 15129 mask 10 15289 z17 z18 step17 (PivotSteps.append 15129 mask 10 15279 z18 z19 step18 (PivotSteps.append 15129 mask 10 15269 z19 z20 step19 (PivotSteps.append 15129 mask 10 15259 z20 z21 step20 (PivotSteps.append 15129 mask 10 15249 z21 z22 step21 (PivotSteps.append 15129 mask 10 15239 z22 z23 step22 (PivotSteps.append 15129 mask 10 15229 z23 z24 step23 (PivotSteps.append 15129 mask 10 15219 z24 z25 step24 (PivotSteps.append 15129 mask 10 15209 z25 z26 step25 (PivotSteps.append 15129 mask 10 15199 z26 z27 step26 (PivotSteps.append 15129 mask 10 15189 z27 z28 step27 (PivotSteps.append 15129 mask 10 15179 z28 z29 step28 (PivotSteps.append 15129 mask 10 15169 z29 z30 step29 (PivotSteps.append 15129 mask 10 15159 z30 z31 step30 (PivotSteps.append 15129 mask 10 15149 z31 z32 step31 (PivotSteps.append 15129 mask 10 15139 z32 z33 step32 (PivotSteps.append 15129 mask 10 15129 z33 z34 step33 (PivotSteps.append 15129 mask 11 15118 z34 z35 step34 (PivotSteps.append 15129 mask 11 15107 z35 z36 step35 (PivotSteps.append 15129 mask 11 15096 z36 z37 step36 (PivotSteps.append 15129 mask 11 15085 z37 z38 step37 (PivotSteps.append 15129 mask 11 15074 z38 z39 step38 (PivotSteps.append 15129 mask 11 15063 z39 z40 step39 (PivotSteps.append 15129 mask 11 15052 z40 z41 step40 (PivotSteps.append 15129 mask 11 15041 z41 z42 step41 (PivotSteps.append 15129 mask 11 15030 z42 z43 step42 (PivotSteps.append 15129 mask 11 15019 z43 z44 step43 (PivotSteps.append 15129 mask 11 15008 z44 z45 step44 (PivotSteps.append 15129 mask 11 14997 z45 z46 step45 (PivotSteps.append 15129 mask 11 14986 z46 z47 step46 (PivotSteps.append 15129 mask 11 14975 z47 z48 step47 (PivotSteps.append 15129 mask 11 14964 z48 z49 step48 (PivotSteps.append 15129 mask 11 14953 z49 z50 step49 (PivotSteps.append 15129 mask 11 14942 z50 z51 step50 (PivotSteps.append 15129 mask 11 14931 z51 z52 step51 (PivotSteps.append 15129 mask 11 14920 z52 z53 step52 (PivotSteps.append 15129 mask 11 14909 z53 z54 step53 (PivotSteps.append 15129 mask 11 14898 z54 z55 step54 (PivotSteps.append 15129 mask 11 14887 z55 z56 step55 (PivotSteps.append 15129 mask 11 14876 z56 z57 step56 (PivotSteps.append 15129 mask 11 14865 z57 z58 step57 (PivotSteps.append 15129 mask 11 14854 z58 z59 step58 (PivotSteps.append 15129 mask 11 14843 z59 z60 step59 (PivotSteps.append 15129 mask 11 14832 z60 z61 step60 (PivotSteps.append 15129 mask 11 14821 z61 z62 step61 (PivotSteps.append 15129 mask 11 14810 z62 z63 step62 (PivotSteps.append 15129 mask 11 14799 z63 z64 step63 (PivotSteps.append 15129 mask 11 14788 z64 z65 step64 (PivotSteps.append 15129 mask 11 14777 z65 z66 step65 (PivotSteps.append 15129 mask 11 14766 z66 z67 step66 (PivotSteps.append 15129 mask 11 14755 z67 z68 step67 (PivotSteps.append 15129 mask 11 14744 z68 z69 step68 (PivotSteps.append 15129 mask 11 14733 z69 z70 step69 (PivotSteps.append 15129 mask 11 14722 z70 z71 step70 (PivotSteps.append 15129 mask 11 14711 z71 z72 step71 (PivotSteps.append 15129 mask 11 14700 z72 z73 step72 (PivotSteps.append 15129 mask 11 14689 z73 z74 step73 (PivotSteps.append 15129 mask 11 14678 z74 z75 step74 (PivotSteps.append 15129 mask 11 14667 z75 z76 step75 (PivotSteps.append 15129 mask 11 14656 z76 z77 step76 (PivotSteps.append 15129 mask 11 14645 z77 z78 step77 (PivotSteps.append 15129 mask 11 14634 z78 z79 step78 (PivotSteps.append 15129 mask 11 14623 z79 z80 step79 (PivotSteps.append 15129 mask 11 14612 z80 z81 step80 (PivotSteps.append 15129 mask 11 14601 z81 z82 step81 (PivotSteps.append 15129 mask 11 14590 z82 z83 step82 (PivotSteps.append 15129 mask 11 14579 z83 z84 step83 (PivotSteps.append 15129 mask 11 14568 z84 z85 step84 (PivotSteps.append 15129 mask 11 14557 z85 z86 step85 (PivotSteps.append 15129 mask 11 14546 z86 z87 step86 (PivotSteps.append 15129 mask 11 14535 z87 z88 step87 (PivotSteps.append 15129 mask 11 14524 z88 z89 step88 (PivotSteps.append 15129 mask 11 14513 z89 z90 step89 (PivotSteps.append 15129 mask 11 14502 z90 z91 step90 (PivotSteps.append 15129 mask 11 14491 z91 z92 step91 (PivotSteps.append 15129 mask 11 14480 z92 z93 step92 (PivotSteps.append 15129 mask 11 14469 z93 z94 step93 (PivotSteps.append 15129 mask 11 14458 z94 z95 step94 (PivotSteps.append 15129 mask 11 14447 z95 z96 step95 (PivotSteps.append 15129 mask 11 14436 z96 z97 step96 (PivotSteps.append 15129 mask 11 14425 z97 z98 step97 (PivotSteps.append 15129 mask 11 14414 z98 z99 step98 (PivotSteps.append 15129 mask 11 14403 z99 z100 step99 (PivotSteps.append 15129 mask 11 14392 z100 z101 step100 (PivotSteps.append 15129 mask 11 14381 z101 z102 step101 (PivotSteps.append 15129 mask 11 14370 z102 z103 step102 (PivotSteps.append 15129 mask 11 14359 z103 z104 step103 (PivotSteps.append 15129 mask 11 14348 z104 z105 step104 (PivotSteps.append 15129 mask 11 14337 z105 z106 step105 (PivotSteps.append 15129 mask 11 14326 z106 z107 step106 (PivotSteps.append 15129 mask 11 14315 z107 z108 step107 (PivotSteps.append 15129 mask 11 14304 z108 z109 step108 (PivotSteps.append 15129 mask 11 14293 z109 z110 step109 (PivotSteps.append 15129 mask 11 14282 z110 z111 step110 (PivotSteps.append 15129 mask 11 14271 z111 z112 step111 (PivotSteps.append 15129 mask 11 14260 z112 z113 step112 (PivotSteps.append 15129 mask 11 14249 z113 z114 step113 (PivotSteps.append 15129 mask 11 14238 z114 z115 step114 (PivotSteps.append 15129 mask 11 14227 z115 z116 step115 (PivotSteps.append 15129 mask 11 14216 z116 z117 step116 (PivotSteps.append 15129 mask 11 14205 z117 z118 step117 (PivotSteps.append 15129 mask 11 14194 z118 z119 step118 (PivotSteps.append 15129 mask 11 14183 z119 z120 step119 (PivotSteps.append 15129 mask 11 14172 z120 z121 step120 (PivotSteps.append 15129 mask 11 14161 z121 z122 step121 (PivotSteps.append 15129 mask 11 14150 z122 z123 step122 (PivotSteps.append 15129 mask 11 14139 z123 z124 step123 (PivotSteps.append 15129 mask 11 14128 z124 z125 step124 (PivotSteps.append 15129 mask 11 14117 z125 z126 step125 (PivotSteps.append 15129 mask 11 14106 z126 z127 step126 (PivotSteps.append 15129 mask 11 14095 z127 z128 step127 (PivotSteps.append 15129 mask 11 14084 z128 z129 step128 (PivotSteps.append 15129 mask 11 14073 z129 z130 step129 (PivotSteps.append 15129 mask 11 14062 z130 z131 step130 (PivotSteps.append 15129 mask 11 14051 z131 z132 step131 (PivotSteps.append 15129 mask 11 14040 z132 z133 step132 (PivotSteps.append 15129 mask 11 14029 z133 z134 step133 (PivotSteps.append 15129 mask 11 14018 z134 z135 step134 (PivotSteps.append 15129 mask 11 14007 z135 z136 step135 (PivotSteps.append 15129 mask 11 13996 z136 z137 step136 (PivotSteps.append 15129 mask 11 13985 z137 z138 step137 (PivotSteps.append 15129 mask 11 13974 z138 z139 step138 (PivotSteps.append 15129 mask 11 13963 z139 z140 step139 (PivotSteps.append 15129 mask 11 13952 z140 z141 step140 (PivotSteps.append 15129 mask 11 13941 z141 z142 step141 (PivotSteps.append 15129 mask 11 13930 z142 z143 step142 (PivotSteps.append 15129 mask 11 13919 z143 z144 step143 (PivotSteps.append 15129 mask 11 13908 z144 z145 step144 (PivotSteps.append 15129 mask 11 13897 z145 z146 step145 (PivotSteps.append 15129 mask 11 13886 z146 z147 step146 (PivotSteps.append 15129 mask 11 13875 z147 z148 step147 (PivotSteps.append 15129 mask 11 13864 z148 z149 step148 (PivotSteps.append 15129 mask 12 13852 z149 z150 step149 (PivotSteps.append 15129 mask 12 13840 z150 z151 step150 (PivotSteps.append 15129 mask 12 13828 z151 z152 step151 (PivotSteps.append 15129 mask 12 13816 z152 z153 step152 (PivotSteps.append 15129 mask 12 13804 z153 z154 step153 (PivotSteps.append 15129 mask 12 13792 z154 z155 step154 (PivotSteps.append 15129 mask 12 13780 z155 z156 step155 (PivotSteps.append 15129 mask 12 13768 z156 z157 step156 (PivotSteps.append 15129 mask 12 13756 z157 z158 step157 (PivotSteps.append 15129 mask 12 13744 z158 z159 step158 (PivotSteps.append 15129 mask 12 13732 z159 z160 step159 (PivotSteps.append 15129 mask 12 13720 z160 z161 step160 (PivotSteps.append 15129 mask 12 13708 z161 z162 step161 (PivotSteps.append 15129 mask 12 13696 z162 z163 step162 (PivotSteps.append 15129 mask 12 13684 z163 z164 step163 (PivotSteps.append 15129 mask 12 13672 z164 z165 step164 (PivotSteps.append 15129 mask 12 13660 z165 z166 step165 (PivotSteps.append 15129 mask 12 13648 z166 z167 step166 (PivotSteps.append 15129 mask 12 13636 z167 z168 step167 (PivotSteps.append 15129 mask 12 13624 z168 z169 step168 (PivotSteps.append 15129 mask 12 13612 z169 z170 step169 (PivotSteps.append 15129 mask 12 13600 z170 z171 step170 (PivotSteps.append 15129 mask 12 13588 z171 z172 step171 (PivotSteps.append 15129 mask 12 13576 z172 z173 step172 (PivotSteps.append 15129 mask 12 13564 z173 z174 step173 (PivotSteps.append 15129 mask 12 13552 z174 z175 step174 (PivotSteps.append 15129 mask 12 13540 z175 z176 step175 (PivotSteps.append 15129 mask 12 13528 z176 z177 step176 (PivotSteps.append 15129 mask 12 13516 z177 z178 step177 (PivotSteps.append 15129 mask 12 13504 z178 z179 step178 (PivotSteps.append 15129 mask 12 13492 z179 z180 step179 (PivotSteps.append 15129 mask 12 13480 z180 z181 step180 (PivotSteps.append 15129 mask 12 13468 z181 z182 step181 (PivotSteps.append 15129 mask 12 13456 z182 z183 step182 (PivotSteps.append 15129 mask 12 13444 z183 z184 step183 (PivotSteps.append 15129 mask 12 13432 z184 z185 step184 (PivotSteps.append 15129 mask 12 13420 z185 z186 step185 (PivotSteps.append 15129 mask 12 13408 z186 z187 step186 (PivotSteps.append 15129 mask 12 13396 z187 z188 step187 (PivotSteps.append 15129 mask 12 13384 z188 z189 step188 (PivotSteps.append 15129 mask 12 13372 z189 z190 step189 (PivotSteps.append 15129 mask 12 13360 z190 z191 step190 (PivotSteps.append 15129 mask 12 13348 z191 z192 step191 (PivotSteps.append 15129 mask 12 13336 z192 z193 step192 (PivotSteps.append 15129 mask 12 13324 z193 z194 step193 (PivotSteps.append 15129 mask 12 13312 z194 z195 step194 (PivotSteps.append 15129 mask 12 13300 z195 z196 step195 (PivotSteps.append 15129 mask 12 13288 z196 z197 step196 (PivotSteps.append 15129 mask 12 13276 z197 z198 step197 (PivotSteps.append 15129 mask 12 13264 z198 z199 step198 (PivotSteps.append 15129 mask 12 13252 z199 z200 step199 (PivotSteps.append 15129 mask 12 13240 z200 z201 step200 (PivotSteps.append 15129 mask 12 13228 z201 z202 step201 (PivotSteps.append 15129 mask 12 13216 z202 z203 step202 (PivotSteps.append 15129 mask 12 13204 z203 z204 step203 (PivotSteps.append 15129 mask 12 13192 z204 z205 step204 (PivotSteps.append 15129 mask 12 13180 z205 z206 step205 (PivotSteps.append 15129 mask 12 13168 z206 z207 step206 (PivotSteps.append 15129 mask 12 13156 z207 z208 step207 (PivotSteps.append 15129 mask 12 13144 z208 z209 step208 (PivotSteps.append 15129 mask 12 13132 z209 z210 step209 (PivotSteps.append 15129 mask 12 13120 z210 z211 step210 (PivotSteps.append 15129 mask 12 13108 z211 z212 step211 (PivotSteps.append 15129 mask 12 13096 z212 z213 step212 (PivotSteps.append 15129 mask 12 13084 z213 z214 step213 (PivotSteps.append 15129 mask 12 13072 z214 z215 step214 (PivotSteps.append 15129 mask 12 13060 z215 z216 step215 (PivotSteps.append 15129 mask 12 13048 z216 z217 step216 (PivotSteps.append 15129 mask 12 13036 z217 z218 step217 (PivotSteps.append 15129 mask 12 13024 z218 z219 step218 (PivotSteps.append 15129 mask 12 13012 z219 z220 step219 (PivotSteps.append 15129 mask 12 13000 z220 z221 step220 (PivotSteps.append 15129 mask 12 12988 z221 z222 step221 (PivotSteps.append 15129 mask 12 12976 z222 z223 step222 (PivotSteps.append 15129 mask 12 12964 z223 z224 step223 (PivotSteps.append 15129 mask 12 12952 z224 z225 step224 (PivotSteps.append 15129 mask 12 12940 z225 z226 step225 (PivotSteps.append 15129 mask 12 12928 z226 z227 step226 (PivotSteps.append 15129 mask 12 12916 z227 z228 step227 (PivotSteps.append 15129 mask 12 12904 z228 z229 step228 (PivotSteps.append 15129 mask 12 12892 z229 z230 step229 (PivotSteps.append 15129 mask 12 12880 z230 z231 step230 (PivotSteps.append 15129 mask 12 12868 z231 z232 step231 (PivotSteps.append 15129 mask 12 12856 z232 z233 step232 (PivotSteps.append 15129 mask 12 12844 z233 z234 step233 (PivotSteps.append 15129 mask 12 12832 z234 z235 step234 (PivotSteps.append 15129 mask 12 12820 z235 z236 step235 (PivotSteps.append 15129 mask 12 12808 z236 z237 step236 (PivotSteps.append 15129 mask 12 12796 z237 z238 step237 (PivotSteps.append 15129 mask 13 12783 z238 z239 step238 (PivotSteps.append 15129 mask 13 12770 z239 z240 step239 (PivotSteps.append 15129 mask 13 12757 z240 z241 step240 (PivotSteps.append 15129 mask 13 12744 z241 z242 step241 (PivotSteps.append 15129 mask 13 12731 z242 z243 step242 (PivotSteps.append 15129 mask 13 12718 z243 z244 step243 (PivotSteps.append 15129 mask 13 12705 z244 z245 step244 (PivotSteps.append 15129 mask 13 12692 z245 z246 step245 (PivotSteps.append 15129 mask 13 12679 z246 z247 step246 (PivotSteps.append 15129 mask 13 12666 z247 z248 step247 (PivotSteps.append 15129 mask 13 12653 z248 z249 step248 (PivotSteps.append 15129 mask 13 12640 z249 z250 step249 (PivotSteps.append 15129 mask 13 12627 z250 z251 step250 (PivotSteps.append 15129 mask 13 12614 z251 z252 step251 (PivotSteps.append 15129 mask 13 12601 z252 z253 step252 (PivotSteps.append 15129 mask 13 12588 z253 z254 step253 (PivotSteps.append 15129 mask 13 12575 z254 z255 step254 (PivotSteps.append 15129 mask 13 12562 z255 z256 step255 (PivotSteps.append 15129 mask 13 12549 z256 z257 step256 (PivotSteps.append 15129 mask 13 12536 z257 z258 step257 (PivotSteps.append 15129 mask 13 12523 z258 z259 step258 (PivotSteps.append 15129 mask 13 12510 z259 z260 step259 (PivotSteps.append 15129 mask 13 12497 z260 z261 step260 (PivotSteps.append 15129 mask 13 12484 z261 z262 step261 (PivotSteps.append 15129 mask 13 12471 z262 z263 step262 (PivotSteps.append 15129 mask 13 12458 z263 z264 step263 (PivotSteps.append 15129 mask 13 12445 z264 z265 step264 (PivotSteps.append 15129 mask 13 12432 z265 z266 step265 (PivotSteps.append 15129 mask 13 12419 z266 z267 step266 (PivotSteps.append 15129 mask 13 12406 z267 z268 step267 (PivotSteps.append 15129 mask 13 12393 z268 z269 step268 (PivotSteps.append 15129 mask 13 12380 z269 z270 step269 (PivotSteps.append 15129 mask 13 12367 z270 z271 step270 (PivotSteps.append 15129 mask 13 12354 z271 z272 step271 (PivotSteps.append 15129 mask 13 12341 z272 z273 step272 (PivotSteps.append 15129 mask 13 12328 z273 z274 step273 (PivotSteps.append 15129 mask 13 12315 z274 z275 step274 (PivotSteps.append 15129 mask 13 12302 z275 z276 step275 (PivotSteps.append 15129 mask 13 12289 z276 z277 step276 (PivotSteps.append 15129 mask 13 12276 z277 z278 step277 (PivotSteps.append 15129 mask 13 12263 z278 z279 step278 (PivotSteps.append 15129 mask 13 12250 z279 z280 step279 (PivotSteps.append 15129 mask 13 12237 z280 z281 step280 (PivotSteps.append 15129 mask 13 12224 z281 z282 step281 (PivotSteps.append 15129 mask 13 12211 z282 z283 step282 (PivotSteps.append 15129 mask 13 12198 z283 z284 step283 (PivotSteps.append 15129 mask 13 12185 z284 z285 step284 (PivotSteps.append 15129 mask 13 12172 z285 z286 step285 (PivotSteps.append 15129 mask 13 12159 z286 z287 step286 (PivotSteps.append 15129 mask 13 12146 z287 z288 step287 (PivotSteps.append 15129 mask 13 12133 z288 z289 step288 (PivotSteps.append 15129 mask 13 12120 z289 z290 step289 (PivotSteps.append 15129 mask 13 12107 z290 z291 step290 (PivotSteps.append 15129 mask 13 12094 z291 z292 step291 (PivotSteps.append 15129 mask 13 12081 z292 z293 step292 (PivotSteps.append 15129 mask 13 12068 z293 z294 step293 (PivotSteps.append 15129 mask 13 12055 z294 z295 step294 (PivotSteps.append 15129 mask 13 12042 z295 z296 step295 (PivotSteps.append 15129 mask 13 12029 z296 z297 step296 (PivotSteps.append 15129 mask 13 12016 z297 z298 step297 (PivotSteps.append 15129 mask 13 12003 z298 z299 step298 (PivotSteps.append 15129 mask 13 11990 z299 z300 step299 (PivotSteps.append 15129 mask 13 11977 z300 z301 step300 (PivotSteps.append 15129 mask 13 11964 z301 z302 step301 (PivotSteps.append 15129 mask 13 11951 z302 z303 step302 (PivotSteps.append 15129 mask 13 11938 z303 z304 step303 (PivotSteps.append 15129 mask 13 11925 z304 z305 step304 (PivotSteps.append 15129 mask 13 11912 z305 z306 step305 (PivotSteps.append 15129 mask 13 11899 z306 z307 step306 (PivotSteps.append 15129 mask 13 11886 z307 z308 step307 (PivotSteps.append 15129 mask 14 11872 z308 z309 step308 (PivotSteps.append 15129 mask 14 11858 z309 z310 step309 (PivotSteps.append 15129 mask 14 11844 z310 z311 step310 (PivotSteps.append 15129 mask 14 11830 z311 z312 step311 (PivotSteps.append 15129 mask 14 11816 z312 z313 step312 (PivotSteps.append 15129 mask 14 11802 z313 z314 step313 (PivotSteps.append 15129 mask 14 11788 z314 z315 step314 (PivotSteps.append 15129 mask 14 11774 z315 z316 step315 (PivotSteps.append 15129 mask 14 11760 z316 z317 step316 (PivotSteps.append 15129 mask 14 11746 z317 z318 step317 (PivotSteps.append 15129 mask 14 11732 z318 z319 step318 (PivotSteps.append 15129 mask 14 11718 z319 z320 step319 (PivotSteps.append 15129 mask 14 11704 z320 z321 step320 (PivotSteps.append 15129 mask 14 11690 z321 z322 step321 (PivotSteps.append 15129 mask 14 11676 z322 z323 step322 (PivotSteps.append 15129 mask 14 11662 z323 z324 step323 (PivotSteps.append 15129 mask 14 11648 z324 z325 step324 (PivotSteps.append 15129 mask 14 11634 z325 z326 step325 (PivotSteps.append 15129 mask 14 11620 z326 z327 step326 (PivotSteps.append 15129 mask 14 11606 z327 z328 step327 (PivotSteps.append 15129 mask 14 11592 z328 z329 step328 (PivotSteps.append 15129 mask 14 11578 z329 z330 step329 (PivotSteps.append 15129 mask 14 11564 z330 z331 step330 (PivotSteps.append 15129 mask 14 11550 z331 z332 step331 (PivotSteps.append 15129 mask 14 11536 z332 z333 step332 (PivotSteps.append 15129 mask 14 11522 z333 z334 step333 (PivotSteps.append 15129 mask 14 11508 z334 z335 step334 (PivotSteps.append 15129 mask 14 11494 z335 z336 step335 (PivotSteps.append 15129 mask 14 11480 z336 z337 step336 (PivotSteps.append 15129 mask 14 11466 z337 z338 step337 (PivotSteps.append 15129 mask 14 11452 z338 z339 step338 (PivotSteps.append 15129 mask 14 11438 z339 z340 step339 (PivotSteps.append 15129 mask 14 11424 z340 z341 step340 (PivotSteps.append 15129 mask 14 11410 z341 z342 step341 (PivotSteps.append 15129 mask 14 11396 z342 z343 step342 (PivotSteps.append 15129 mask 14 11382 z343 z344 step343 (PivotSteps.append 15129 mask 14 11368 z344 z345 step344 (PivotSteps.append 15129 mask 14 11354 z345 z346 step345 (PivotSteps.append 15129 mask 14 11340 z346 z347 step346 (PivotSteps.append 15129 mask 14 11326 z347 z348 step347 (PivotSteps.append 15129 mask 14 11312 z348 z349 step348 (PivotSteps.append 15129 mask 14 11298 z349 z350 step349 (PivotSteps.append 15129 mask 14 11284 z350 z351 step350 (PivotSteps.append 15129 mask 14 11270 z351 z352 step351 (PivotSteps.append 15129 mask 14 11256 z352 z353 step352 (PivotSteps.append 15129 mask 14 11242 z353 z354 step353 (PivotSteps.append 15129 mask 14 11228 z354 z355 step354 (PivotSteps.append 15129 mask 14 11214 z355 z356 step355 (PivotSteps.append 15129 mask 14 11200 z356 z357 step356 (PivotSteps.append 15129 mask 14 11186 z357 z358 step357 (PivotSteps.append 15129 mask 14 11172 z358 z359 step358 (PivotSteps.append 15129 mask 14 11158 z359 z360 step359 (PivotSteps.append 15129 mask 14 11144 z360 z361 step360 (PivotSteps.append 15129 mask 14 11130 z361 z362 step361 (PivotSteps.append 15129 mask 14 11116 z362 z363 step362 (PivotSteps.append 15129 mask 14 11102 z363 z364 step363 (PivotSteps.append 15129 mask 14 11088 z364 z365 step364 (PivotSteps.append 15129 mask 15 11073 z365 z366 step365 (PivotSteps.append 15129 mask 15 11058 z366 z367 step366 (PivotSteps.append 15129 mask 15 11043 z367 z368 step367 (PivotSteps.append 15129 mask 15 11028 z368 z369 step368 (PivotSteps.append 15129 mask 15 11013 z369 z370 step369 (PivotSteps.append 15129 mask 15 10998 z370 z371 step370 (PivotSteps.append 15129 mask 15 10983 z371 z372 step371 (PivotSteps.append 15129 mask 15 10968 z372 z373 step372 (PivotSteps.append 15129 mask 15 10953 z373 z374 step373 (PivotSteps.append 15129 mask 15 10938 z374 z375 step374 (PivotSteps.append 15129 mask 15 10923 z375 z376 step375 (PivotSteps.append 15129 mask 15 10908 z376 z377 step376 (PivotSteps.append 15129 mask 15 10893 z377 z378 step377 (PivotSteps.append 15129 mask 15 10878 z378 z379 step378 (PivotSteps.append 15129 mask 15 10863 z379 z380 step379 (PivotSteps.append 15129 mask 15 10848 z380 z381 step380 (PivotSteps.append 15129 mask 15 10833 z381 z382 step381 (PivotSteps.append 15129 mask 15 10818 z382 z383 step382 (PivotSteps.append 15129 mask 15 10803 z383 z384 step383 (PivotSteps.append 15129 mask 15 10788 z384 z385 step384 (PivotSteps.append 15129 mask 15 10773 z385 z386 step385 (PivotSteps.append 15129 mask 15 10758 z386 z387 step386 (PivotSteps.append 15129 mask 15 10743 z387 z388 step387 (PivotSteps.append 15129 mask 15 10728 z388 z389 step388 (PivotSteps.append 15129 mask 15 10713 z389 z390 step389 (PivotSteps.append 15129 mask 15 10698 z390 z391 step390 (PivotSteps.append 15129 mask 15 10683 z391 z392 step391 (PivotSteps.append 15129 mask 15 10668 z392 z393 step392 (PivotSteps.append 15129 mask 15 10653 z393 z394 step393 (PivotSteps.append 15129 mask 15 10638 z394 z395 step394 (PivotSteps.append 15129 mask 15 10623 z395 z396 step395 (PivotSteps.append 15129 mask 15 10608 z396 z397 step396 (PivotSteps.append 15129 mask 15 10593 z397 z398 step397 (PivotSteps.append 15129 mask 15 10578 z398 z399 step398 (PivotSteps.append 15129 mask 15 10563 z399 z400 step399 (PivotSteps.append 15129 mask 15 10548 z400 z401 step400 (PivotSteps.append 15129 mask 15 10533 z401 z402 step401 (PivotSteps.append 15129 mask 15 10518 z402 z403 step402 (PivotSteps.append 15129 mask 15 10503 z403 z404 step403 (PivotSteps.append 15129 mask 15 10488 z404 z405 step404 (PivotSteps.append 15129 mask 15 10473 z405 z406 step405 (PivotSteps.append 15129 mask 15 10458 z406 z407 step406 (PivotSteps.append 15129 mask 15 10443 z407 z408 step407 (PivotSteps.append 15129 mask 15 10428 z408 z409 step408 (PivotSteps.append 15129 mask 15 10413 z409 z410 step409 (PivotSteps.append 15129 mask 15 10398 z410 z411 step410 (PivotSteps.append 15129 mask 16 10382 z411 z412 step411 (PivotSteps.append 15129 mask 16 10366 z412 z413 step412 (PivotSteps.append 15129 mask 16 10350 z413 z414 step413 (PivotSteps.append 15129 mask 16 10334 z414 z415 step414 (PivotSteps.append 15129 mask 16 10318 z415 z416 step415 (PivotSteps.append 15129 mask 16 10302 z416 z417 step416 (PivotSteps.append 15129 mask 16 10286 z417 z418 step417 (PivotSteps.append 15129 mask 16 10270 z418 z419 step418 (PivotSteps.append 15129 mask 16 10254 z419 z420 step419 (PivotSteps.append 15129 mask 16 10238 z420 z421 step420 (PivotSteps.append 15129 mask 16 10222 z421 z422 step421 (PivotSteps.append 15129 mask 16 10206 z422 z423 step422 (PivotSteps.append 15129 mask 16 10190 z423 z424 step423 (PivotSteps.append 15129 mask 16 10174 z424 z425 step424 (PivotSteps.append 15129 mask 16 10158 z425 z426 step425 (PivotSteps.append 15129 mask 16 10142 z426 z427 step426 (PivotSteps.append 15129 mask 16 10126 z427 z428 step427 (PivotSteps.append 15129 mask 16 10110 z428 z429 step428 (PivotSteps.append 15129 mask 16 10094 z429 z430 step429 (PivotSteps.append 15129 mask 16 10078 z430 z431 step430 (PivotSteps.append 15129 mask 16 10062 z431 z432 step431 (PivotSteps.append 15129 mask 16 10046 z432 z433 step432 (PivotSteps.append 15129 mask 16 10030 z433 z434 step433 (PivotSteps.append 15129 mask 16 10014 z434 z435 step434 (PivotSteps.append 15129 mask 16 9998 z435 z436 step435 (PivotSteps.append 15129 mask 16 9982 z436 z437 step436 (PivotSteps.append 15129 mask 16 9966 z437 z438 step437 (PivotSteps.append 15129 mask 16 9950 z438 z439 step438 (PivotSteps.append 15129 mask 16 9934 z439 z440 step439 (PivotSteps.append 15129 mask 16 9918 z440 z441 step440 (PivotSteps.append 15129 mask 16 9902 z441 z442 step441 (PivotSteps.append 15129 mask 16 9886 z442 z443 step442 (PivotSteps.append 15129 mask 16 9870 z443 z444 step443 (PivotSteps.append 15129 mask 16 9854 z444 z445 step444 (PivotSteps.append 15129 mask 16 9838 z445 z446 step445 (PivotSteps.append 15129 mask 16 9822 z446 z447 step446 (PivotSteps.append 15129 mask 16 9806 z447 z448 step447 (PivotSteps.append 15129 mask 16 9790 z448 z449 step448 (PivotSteps.append 15129 mask 16 9774 z449 z450 step449 (PivotSteps.append 15129 mask 17 9757 z450 z451 step450 (PivotSteps.append 15129 mask 17 9740 z451 z452 step451 (PivotSteps.append 15129 mask 17 9723 z452 z453 step452 (PivotSteps.append 15129 mask 17 9706 z453 z454 step453 (PivotSteps.append 15129 mask 17 9689 z454 z455 step454 (PivotSteps.append 15129 mask 17 9672 z455 z456 step455 (PivotSteps.append 15129 mask 17 9655 z456 z457 step456 (PivotSteps.append 15129 mask 17 9638 z457 z458 step457 (PivotSteps.append 15129 mask 17 9621 z458 z459 step458 (PivotSteps.append 15129 mask 17 9604 z459 z460 step459 (PivotSteps.append 15129 mask 17 9587 z460 z461 step460 (PivotSteps.append 15129 mask 17 9570 z461 z462 step461 (PivotSteps.append 15129 mask 17 9553 z462 z463 step462 (PivotSteps.append 15129 mask 17 9536 z463 z464 step463 (PivotSteps.append 15129 mask 17 9519 z464 z465 step464 (PivotSteps.append 15129 mask 17 9502 z465 z466 step465 (PivotSteps.append 15129 mask 17 9485 z466 z467 step466 (PivotSteps.append 15129 mask 17 9468 z467 z468 step467 (PivotSteps.append 15129 mask 17 9451 z468 z469 step468 (PivotSteps.append 15129 mask 17 9434 z469 z470 step469 (PivotSteps.append 15129 mask 17 9417 z470 z471 step470 (PivotSteps.append 15129 mask 17 9400 z471 z472 step471 (PivotSteps.append 15129 mask 17 9383 z472 z473 step472 (PivotSteps.append 15129 mask 17 9366 z473 z474 step473 (PivotSteps.append 15129 mask 17 9349 z474 z475 step474 (PivotSteps.append 15129 mask 17 9332 z475 z476 step475 (PivotSteps.append 15129 mask 17 9315 z476 z477 step476 (PivotSteps.append 15129 mask 17 9298 z477 z478 step477 (PivotSteps.append 15129 mask 17 9281 z478 z479 step478 (PivotSteps.append 15129 mask 17 9264 z479 z480 step479 (PivotSteps.append 15129 mask 17 9247 z480 z481 step480 (PivotSteps.append 15129 mask 17 9230 z481 z482 step481 (PivotSteps.append 15129 mask 18 9212 z482 z483 step482 (PivotSteps.append 15129 mask 18 9194 z483 z484 step483 (PivotSteps.append 15129 mask 18 9176 z484 z485 step484 (PivotSteps.append 15129 mask 18 9158 z485 z486 step485 (PivotSteps.append 15129 mask 18 9140 z486 z487 step486 (PivotSteps.append 15129 mask 18 9122 z487 z488 step487 (PivotSteps.append 15129 mask 18 9104 z488 z489 step488 (PivotSteps.append 15129 mask 18 9086 z489 z490 step489 (PivotSteps.append 15129 mask 18 9068 z490 z491 step490 (PivotSteps.append 15129 mask 18 9050 z491 z492 step491 (PivotSteps.append 15129 mask 18 9032 z492 z493 step492 (PivotSteps.append 15129 mask 18 9014 z493 z494 step493 (PivotSteps.append 15129 mask 18 8996 z494 z495 step494 (PivotSteps.append 15129 mask 18 8978 z495 z496 step495 (PivotSteps.append 15129 mask 18 8960 z496 z497 step496 (PivotSteps.append 15129 mask 18 8942 z497 z498 step497 (PivotSteps.append 15129 mask 18 8924 z498 z499 step498 (PivotSteps.append 15129 mask 18 8906 z499 z500 step499 (PivotSteps.append 15129 mask 18 8888 z500 z501 step500 (PivotSteps.append 15129 mask 18 8870 z501 z502 step501 (PivotSteps.append 15129 mask 18 8852 z502 z503 step502 (PivotSteps.append 15129 mask 18 8834 z503 z504 step503 (PivotSteps.append 15129 mask 18 8816 z504 z505 step504 (PivotSteps.append 15129 mask 18 8798 z505 z506 step505 (PivotSteps.append 15129 mask 18 8780 z506 z507 step506 (PivotSteps.append 15129 mask 18 8762 z507 z508 step507 (PivotSteps.append 15129 mask 18 8744 z508 z509 step508 (PivotSteps.append 15129 mask 19 8725 z509 z510 step509 (PivotSteps.append 15129 mask 19 8706 z510 z511 step510 (PivotSteps.append 15129 mask 19 8687 z511 z512 step511 (PivotSteps.append 15129 mask 19 8668 z512 z513 step512 (PivotSteps.append 15129 mask 19 8649 z513 z514 step513 (PivotSteps.append 15129 mask 19 8630 z514 z515 step514 (PivotSteps.append 15129 mask 19 8611 z515 z516 step515 (PivotSteps.append 15129 mask 19 8592 z516 z517 step516 (PivotSteps.append 15129 mask 19 8573 z517 z518 step517 (PivotSteps.append 15129 mask 19 8554 z518 z519 step518 (PivotSteps.append 15129 mask 19 8535 z519 z520 step519 (PivotSteps.append 15129 mask 19 8516 z520 z521 step520 (PivotSteps.append 15129 mask 19 8497 z521 z522 step521 (PivotSteps.append 15129 mask 19 8478 z522 z523 step522 (PivotSteps.append 15129 mask 19 8459 z523 z524 step523 (PivotSteps.append 15129 mask 19 8440 z524 z525 step524 (PivotSteps.append 15129 mask 19 8421 z525 z526 step525 (PivotSteps.append 15129 mask 19 8402 z526 z527 step526 (PivotSteps.append 15129 mask 19 8383 z527 z528 step527 (PivotSteps.append 15129 mask 19 8364 z528 z529 step528 (PivotSteps.append 15129 mask 19 8345 z529 z530 step529 (PivotSteps.append 15129 mask 19 8326 z530 z531 step530 (PivotSteps.append 15129 mask 19 8307 z531 z532 step531 (PivotSteps.append 15129 mask 20 8287 z532 z533 step532 (PivotSteps.append 15129 mask 20 8267 z533 z534 step533 (PivotSteps.append 15129 mask 20 8247 z534 z535 step534 (PivotSteps.append 15129 mask 20 8227 z535 z536 step535 (PivotSteps.append 15129 mask 20 8207 z536 z537 step536 (PivotSteps.append 15129 mask 20 8187 z537 z538 step537 (PivotSteps.append 15129 mask 20 8167 z538 z539 step538 (PivotSteps.append 15129 mask 20 8147 z539 z540 step539 (PivotSteps.append 15129 mask 20 8127 z540 z541 step540 (PivotSteps.append 15129 mask 20 8107 z541 z542 step541 (PivotSteps.append 15129 mask 20 8087 z542 z543 step542 (PivotSteps.append 15129 mask 20 8067 z543 z544 step543 (PivotSteps.append 15129 mask 20 8047 z544 z545 step544 (PivotSteps.append 15129 mask 20 8027 z545 z546 step545 (PivotSteps.append 15129 mask 20 8007 z546 z547 step546 (PivotSteps.append 15129 mask 20 7987 z547 z548 step547 (PivotSteps.append 15129 mask 20 7967 z548 z549 step548 (PivotSteps.append 15129 mask 20 7947 z549 z550 step549 (PivotSteps.append 15129 mask 20 7927 z550 z551 step550 (PivotSteps.append 15129 mask 20 7907 z551 z552 step551 (PivotSteps.append 15129 mask 21 7886 z552 z553 step552 (PivotSteps.append 15129 mask 21 7865 z553 z554 step553 (PivotSteps.append 15129 mask 21 7844 z554 z555 step554 (PivotSteps.append 15129 mask 21 7823 z555 z556 step555 (PivotSteps.append 15129 mask 21 7802 z556 z557 step556 (PivotSteps.append 15129 mask 21 7781 z557 z558 step557 (PivotSteps.append 15129 mask 21 7760 z558 z559 step558 (PivotSteps.append 15129 mask 21 7739 z559 z560 step559 (PivotSteps.append 15129 mask 21 7718 z560 z561 step560 (PivotSteps.append 15129 mask 21 7697 z561 z562 step561 (PivotSteps.append 15129 mask 21 7676 z562 z563 step562 (PivotSteps.append 15129 mask 21 7655 z563 z564 step563 (PivotSteps.append 15129 mask 21 7634 z564 z565 step564 (PivotSteps.append 15129 mask 21 7613 z565 z566 step565 (PivotSteps.append 15129 mask 21 7592 z566 z567 step566 (PivotSteps.append 15129 mask 21 7571 z567 z568 step567 (PivotSteps.append 15129 mask 21 7550 z568 z569 step568 (PivotSteps.append 15129 mask 22 7528 z569 z570 step569 (PivotSteps.append 15129 mask 22 7506 z570 z571 step570 (PivotSteps.append 15129 mask 22 7484 z571 z572 step571 (PivotSteps.append 15129 mask 22 7462 z572 z573 step572 (PivotSteps.append 15129 mask 22 7440 z573 z574 step573 (PivotSteps.append 15129 mask 22 7418 z574 z575 step574 (PivotSteps.append 15129 mask 22 7396 z575 z576 step575 (PivotSteps.append 15129 mask 22 7374 z576 z577 step576 (PivotSteps.append 15129 mask 22 7352 z577 z578 step577 (PivotSteps.append 15129 mask 22 7330 z578 z579 step578 (PivotSteps.append 15129 mask 22 7308 z579 z580 step579 (PivotSteps.append 15129 mask 22 7286 z580 z581 step580 (PivotSteps.append 15129 mask 22 7264 z581 z582 step581 (PivotSteps.append 15129 mask 22 7242 z582 z583 step582 (PivotSteps.append 15129 mask 22 7220 z583 z584 step583 (PivotSteps.append 15129 mask 23 7197 z584 z585 step584 (PivotSteps.append 15129 mask 23 7174 z585 z586 step585 (PivotSteps.append 15129 mask 23 7151 z586 z587 step586 (PivotSteps.append 15129 mask 23 7128 z587 z588 step587 (PivotSteps.append 15129 mask 23 7105 z588 z589 step588 (PivotSteps.append 15129 mask 23 7082 z589 z590 step589 (PivotSteps.append 15129 mask 23 7059 z590 z591 step590 (PivotSteps.append 15129 mask 23 7036 z591 z592 step591 (PivotSteps.append 15129 mask 23 7013 z592 z593 step592 (PivotSteps.append 15129 mask 23 6990 z593 z594 step593 (PivotSteps.append 15129 mask 23 6967 z594 z595 step594 (PivotSteps.append 15129 mask 23 6944 z595 z596 step595 (PivotSteps.append 15129 mask 23 6921 z596 z597 step596 (PivotSteps.append 15129 mask 24 6897 z597 z598 step597 (PivotSteps.append 15129 mask 24 6873 z598 z599 step598 (PivotSteps.append 15129 mask 24 6849 z599 z600 step599 (PivotSteps.append 15129 mask 24 6825 z600 z601 step600 (PivotSteps.append 15129 mask 24 6801 z601 z602 step601 (PivotSteps.append 15129 mask 24 6777 z602 z603 step602 (PivotSteps.append 15129 mask 24 6753 z603 z604 step603 (PivotSteps.append 15129 mask 24 6729 z604 z605 step604 (PivotSteps.append 15129 mask 24 6705 z605 z606 step605 (PivotSteps.append 15129 mask 24 6681 z606 z607 step606 (PivotSteps.append 15129 mask 24 6657 z607 z608 step607 (PivotSteps.append 15129 mask 24 6633 z608 z609 step608 (PivotSteps.append 15129 mask 25 6608 z609 z610 step609 (PivotSteps.append 15129 mask 25 6583 z610 z611 step610 (PivotSteps.append 15129 mask 25 6558 z611 z612 step611 (PivotSteps.append 15129 mask 25 6533 z612 z613 step612 (PivotSteps.append 15129 mask 25 6508 z613 z614 step613 (PivotSteps.append 15129 mask 25 6483 z614 z615 step614 (PivotSteps.append 15129 mask 25 6458 z615 z616 step615 (PivotSteps.append 15129 mask 25 6433 z616 z617 step616 (PivotSteps.append 15129 mask 25 6408 z617 z618 step617 (PivotSteps.append 15129 mask 25 6383 z618 z619 step618 (PivotSteps.append 15129 mask 26 6357 z619 z620 step619 (PivotSteps.append 15129 mask 26 6331 z620 z621 step620 (PivotSteps.append 15129 mask 26 6305 z621 z622 step621 (PivotSteps.append 15129 mask 26 6279 z622 z623 step622 (PivotSteps.append 15129 mask 26 6253 z623 z624 step623 (PivotSteps.append 15129 mask 26 6227 z624 z625 step624 (PivotSteps.append 15129 mask 26 6201 z625 z626 step625 (PivotSteps.append 15129 mask 26 6175 z626 z627 step626 (PivotSteps.append 15129 mask 26 6149 z627 z628 step627 (PivotSteps.append 15129 mask 27 6122 z628 z629 step628 (PivotSteps.append 15129 mask 27 6095 z629 z630 step629 (PivotSteps.append 15129 mask 27 6068 z630 z631 step630 (PivotSteps.append 15129 mask 27 6041 z631 z632 step631 (PivotSteps.append 15129 mask 27 6014 z632 z633 step632 (PivotSteps.append 15129 mask 27 5987 z633 z634 step633 (PivotSteps.append 15129 mask 27 5960 z634 z635 step634 (PivotSteps.append 15129 mask 27 5933 z635 z636 step635 (PivotSteps.append 15129 mask 28 5905 z636 z637 step636 (PivotSteps.append 15129 mask 28 5877 z637 z638 step637 (PivotSteps.append 15129 mask 28 5849 z638 z639 step638 (PivotSteps.append 15129 mask 28 5821 z639 z640 step639 (PivotSteps.append 15129 mask 28 5793 z640 z641 step640 (PivotSteps.append 15129 mask 28 5765 z641 z642 step641 (PivotSteps.append 15129 mask 28 5737 z642 z643 step642 (PivotSteps.append 15129 mask 29 5708 z643 z644 step643 (PivotSteps.append 15129 mask 29 5679 z644 z645 step644 (PivotSteps.append 15129 mask 29 5650 z645 z646 step645 (PivotSteps.append 15129 mask 29 5621 z646 z647 step646 (PivotSteps.append 15129 mask 29 5592 z647 z648 step647 (PivotSteps.append 15129 mask 29 5563 z648 z649 step648 (PivotSteps.append 15129 mask 29 5534 z649 z650 step649 (PivotSteps.append 15129 mask 30 5504 z650 z651 step650 (PivotSteps.append 15129 mask 30 5474 z651 z652 step651 (PivotSteps.append 15129 mask 30 5444 z652 z653 step652 (PivotSteps.append 15129 mask 30 5414 z653 z654 step653 (PivotSteps.append 15129 mask 30 5384 z654 z655 step654 (PivotSteps.append 15129 mask 30 5354 z655 z656 step655 (PivotSteps.append 15129 mask 31 5323 z656 z657 step656 (PivotSteps.append 15129 mask 31 5292 z657 z658 step657 (PivotSteps.append 15129 mask 31 5261 z658 z659 step658 (PivotSteps.append 15129 mask 31 5230 z659 z660 step659 (PivotSteps.append 15129 mask 31 5199 z660 z661 step660 (PivotSteps.append 15129 mask 32 5167 z661 z662 step661 (PivotSteps.append 15129 mask 32 5135 z662 z663 step662 (PivotSteps.append 15129 mask 32 5103 z663 z664 step663 (PivotSteps.append 15129 mask 32 5071 z664 z665 step664 (PivotSteps.append 15129 mask 32 5039 z665 z666 step665 (PivotSteps.append 15129 mask 33 5006 z666 z667 step666 (PivotSteps.append 15129 mask 33 4973 z667 z668 step667 (PivotSteps.append 15129 mask 33 4940 z668 z669 step668 (PivotSteps.append 15129 mask 33 4907 z669 z670 step669 (PivotSteps.append 15129 mask 33 4874 z670 z671 step670 (PivotSteps.append 15129 mask 34 4840 z671 z672 step671 (PivotSteps.append 15129 mask 34 4806 z672 z673 step672 (PivotSteps.append 15129 mask 34 4772 z673 z674 step673 (PivotSteps.append 15129 mask 34 4738 z674 z675 step674 (PivotSteps.append 15129 mask 35 4703 z675 z676 step675 (PivotSteps.append 15129 mask 35 4668 z676 z677 step676 (PivotSteps.append 15129 mask 35 4633 z677 z678 step677 (PivotSteps.append 15129 mask 35 4598 z678 z679 step678 (PivotSteps.append 15129 mask 36 4562 z679 z680 step679 (PivotSteps.append 15129 mask 36 4526 z680 z681 step680 (PivotSteps.append 15129 mask 36 4490 z681 z682 step681 (PivotSteps.append 15129 mask 37 4453 z682 z683 step682 (PivotSteps.append 15129 mask 37 4416 z683 z684 step683 (PivotSteps.append 15129 mask 37 4379 z684 z685 step684 (PivotSteps.append 15129 mask 38 4341 z685 z686 step685 (PivotSteps.append 15129 mask 38 4303 z686 z687 step686 (PivotSteps.append 15129 mask 38 4265 z687 z688 step687 (PivotSteps.append 15129 mask 39 4226 z688 z689 step688 (PivotSteps.append 15129 mask 39 4187 z689 z690 step689 (PivotSteps.append 15129 mask 39 4148 z690 z691 step690 (PivotSteps.append 15129 mask 40 4108 z691 z692 step691 (PivotSteps.append 15129 mask 40 4068 z692 z693 step692 (PivotSteps.append 15129 mask 40 4028 z693 z694 step693 (PivotSteps.append 15129 mask 41 3987 z694 z695 step694 (PivotSteps.append 15129 mask 41 3946 z695 z696 step695 (PivotSteps.append 15129 mask 42 3904 z696 z697 step696 (PivotSteps.append 15129 mask 42 3862 z697 z698 step697 (PivotSteps.append 15129 mask 43 3819 z698 z699 step698 (PivotSteps.append 15129 mask 43 3776 z699 z700 step699 (PivotSteps.append 15129 mask 44 3732 z700 z701 step700 (PivotSteps.append 15129 mask 44 3688 z701 z702 step701 (PivotSteps.append 15129 mask 45 3643 z702 z703 step702 (PivotSteps.append 15129 mask 45 3598 z703 z704 step703 (PivotSteps.append 15129 mask 46 3552 z704 z705 step704 (PivotSteps.append 15129 mask 46 3506 z705 z706 step705 (PivotSteps.append 15129 mask 47 3459 z706 z707 step706 (PivotSteps.append 15129 mask 48 3411 z707 z708 step707 (PivotSteps.append 15129 mask 48 3363 z708 z709 step708 (PivotSteps.append 15129 mask 49 3314 z709 z710 step709 (PivotSteps.append 15129 mask 50 3264 z710 z711 step710 (PivotSteps.append 15129 mask 50 3214 z711 z712 step711 (PivotSteps.append 15129 mask 51 3163 z712 z713 step712 (PivotSteps.append 15129 mask 52 3111 z713 z714 step713 (PivotSteps.append 15129 mask 53 3058 z714 z715 step714 (PivotSteps.append 15129 mask 54 3004 z715 z716 step715 (PivotSteps.append 15129 mask 55 2949 z716 z717 step716 (PivotSteps.append 15129 mask 56 2893 z717 z718 step717 (PivotSteps.append 15129 mask 57 2836 z718 z719 step718 (PivotSteps.append 15129 mask 58 2778 z719 z720 step719 (PivotSteps.append 15129 mask 59 2719 z720 z721 step720 (PivotSteps.append 15129 mask 61 2658 z721 z722 step721 (PivotSteps.append 15129 mask 62 2596 z722 z723 step722 (PivotSteps.append 15129 mask 64 2532 z723 z724 step723 (PivotSteps.append 15129 mask 65 2467 z724 z725 step724 (PivotSteps.append 15129 mask 67 2400 z725 z726 step725 (PivotSteps.append 15129 mask 69 2331 z726 z727 step726 (PivotSteps.append 15129 mask 71 2260 z727 z728 step727 (PivotSteps.append 15129 mask 73 2187 z728 z729 step728 (PivotSteps.append 15129 mask 76 2111 z729 z730 step729 (PivotSteps.append 15129 mask 78 2033 z730 z731 step730 (PivotSteps.append 15129 mask 81 1952 z731 z732 step731 (PivotSteps.append 15129 mask 85 1867 z732 z733 step732 (PivotSteps.append 15129 mask 89 1778 z733 z734 step733 (PivotSteps.append 15129 mask 93 1685 z734 z735 step734 (PivotSteps.append 15129 mask 98 1587 z735 z736 step735 (PivotSteps.append 15129 mask 104 1483 z736 z737 step736 (PivotSteps.append 15129 mask 112 1371 z737 z738 step737 (PivotSteps.append 15129 mask 121 1250 z738 z739 step738 (PivotSteps.append 15129 mask 133 1117 z739 z740 step739 (PivotSteps.append 15129 mask 148 969 z740 z741 step740 (PivotSteps.append 15129 mask 171 798 z741 z742 step741 (PivotSteps.append 15129 mask 208 590 z742 z743 step742 (PivotSteps.append 15129 mask 282 308 z743 z744 step743 (PivotSteps.append 15129 mask 307 1 z744 z745 step744 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex15129

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness15129 : BoundedSquare 9 41 :=
  LiftTwo.bounded 9 41 Ex15129.P 15469 Ex15129.ops (by decide) (by decide) Ex15129.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness15129
