import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
namespace Friedland.Binary.Ex12168
def P : Array Point := #[(221361,55382483,63545775),(100990,63737642,59857318),(198694,28147018,42530099),(233373,38902674,57295829),(110251,18469086,41679762),(10613,30236779,8881475),(67874,33061544,48024402),(253091,44308318,20823719),(134028,43029991,26039396),(127384,66857732,50230038),(106152,46991340,27811121),(240710,61534884,55626724),(205469,65931801,43676655),(217541,53239146,5417237),(79512,23982531,102289),(253703,5527958,39901383),(124938,21765072,12905675),(93861,41123179,46881091),(152931,7740991,22441318),(233744,32644718,10742773),(238057,39397917,16066934),(57264,42288473,14971842),(132301,22499621,42775150),(36510,56712197,30073853),(73883,12776109,25410642),(36634,16309845,47670780),(198130,1087770,58748670),(24860,49089411,45216289),(162102,18189050,38127997),(209559,7860750,58689229),(65669,47334105,27810343),(258805,14794857,2116982),(238485,24968537,26995687),(139609,53323561,58498005),(257632,11440839,47098989),(184857,22316124,38082425),(212394,28597177,28066709),(157786,54755002,51820507),(236498,4173666,44439214),(38526,6751657,47580590),(81304,52554194,3139332),(25891,9821952,11118260),(191322,57399730,29887080),(19332,46819885,4287338),(235626,14681646,17396425),(222947,3035607,47077954),(179303,54836016,10582167),(86560,38511498,29955029),(123770,42560872,35404834),(146752,61070141,59387688),(26399,62848775,32699841),(92745,35849419,60937524),(113816,40410978,37675247),(82890,45673564,40532237),(160141,4965848,50699725),(167884,1791592,4642),(239341,8351277,59315858),(53603,42614123,2611219),(253391,12651405,33190882),(144841,40690683,21873726),(125046,55706138,20941875),(116050,38651549,56219568),(226836,8032628,31332608),(136670,26253620,3345847),(68287,6142599,54294149),(16327,24839671,55211800),(211034,55958353,58721352),(240771,65801359,65375904),(143839,7787725,54520244),(240123,2442229,27859401),(3681,40634698,12616554),(24451,1452002,36813377),(188667,13058778,67069965),(220225,64493718,64628371),(104550,65142032,42485868),(186189,12413257,65670839),(216229,48191770,5601379),(205796,8314464,56200211),(175153,32160827,48691129),(163910,14131551,8759167),(300,48798562,66224469),(160406,53737195,988466),(129389,4099338,26965471),(217072,62878936,63723057),(227437,45590219,45534372),(87330,1528913,28016950),(63940,36523021,21218289),(191439,28562797,227688),(85251,41647760,14329398),(184456,6811565,959074),(228189,56096478,48138809),(16511,17442929,50650672),(50088,4697910,158214),(240392,14819602,65783105),(148770,4829939,55212571),(58119,43414451,45349614),(62552,20203898,35456699),(210593,23507831,41074784),(253635,29264072,6562197),(37355,12100930,12781550),(210549,4096489,7979506),(142342,33798474,40826325),(117433,31348647,43571466),(23912,2642661,13322209),(21089,40029426,58629916),(260368,6772710,20294798),(83901,46930781,18789324),(229399,66319339,46207138),(133154,26258102,65667043),(261613,13378541,12228655),(244537,17457248,6723013),(128264,24062239,31917344),(28589,60693165,57306817),(79023,49096732,61926029),(144512,31555673,26621830),(76308,56259144,42120148),(185221,60552612,5458999),(32719,61638288,1466027),(143509,38236520,18435734),(87229,11369893,61329524),(213508,46821658,30398852),(241763,45140145,53675318),(141633,13650929,53173141),(53269,64863999,7769824),(252665,51495876,57804885),(209566,3895733,17212671),(158122,52925291,8953702),(143454,45379134,43860139),(154041,10617202,34954694),(75408,56735485,54846278),(116652,10868554,43673324),(24021,22972206,43281236),(156314,35532414,23290334),(209174,16823343,7724858),(100900,7866021,58509792),(83112,40049993,10364303),(150904,61835342,18683767),(63467,29683193,57125733),(76109,44668051,1246503),(48201,11731938,2838545),(49648,886090,2728867),(215343,31650246,13806692),(48951,45719973,45700920),(8644,27508286,17426118),(160635,60404558,37470620),(257242,38192510,21120048),(172140,58707150,63518712),(68173,34131577,24621826),(124920,61573130,62977562),(18111,20900788,38082119),(23547,43549190,61059079),(177924,23968044,57004806),(198602,26081340,2818877),(34138,56214490,56798253),(229841,44131877,50273587),(39204,16839807,64505236),(242059,10295357,47065112),(10130,37621244,40775111),(220846,46360331,43980591),(21037,834588,33184372),(235451,30732787,47805513),(183324,49766215,43227736),(241981,5306553,60579853),(217412,22542979,30780445),(141716,49594533,42959149),(179176,3066640,29221926),(102576,36528664,24994647),(219642,18849751,58479385),(184886,9048799,36099790),(137514,16114879,11964727),(72256,51148139,13948182),(136785,63963428,25204675),(212764,32334869,39401326),(61736,23637458,19531062),(222688,40945511,597074),(56414,19319160,9291689),(234630,45191342,10134994),(178121,24105585,18211563),(154613,39612865,22374659)]
def ops : ℕ := 0xfffc002fffc0030010005001800700240010028008003400e002c00c003c01300400120044016fffc01400600150070019005c01a007c01e0074021006c020008c026008802400a802500b002800ac02700a402d00c002f00c403200cc03400b803500d803700f803800ec03d00e403a00f003f010bfff010c044010404001180470114049012004a013004b013404e013c050014c051014805401540570158058016bfff016c059017805c017405f01800620190061018c065019806701a006e01a406a01ac06c01b407101bc07001cc07201d407401dc07901d807801e807b01f407e01f007f020808002140810210083fffc087021808a0220089023008b024008d0238094023c091024c0920254096025c09b0260099026809cfffc09d027c0a102900a202780a0028c0a502980a702a40ae02a80a802ac0ac02b40af02d40b002d00b302c40b602c80b802dc0ba02ec0b902f00be02f40bf03000c203040c303140c403200c703180c9fffc0ca03300cb03340ce033c0d003480d1034c0d903500d603540d8036c0d703740dc03800df03780e1036bfff03880e4038c0e503980e803a40ea03ac0e703b40ec03b80ef03c00f103c80f303d00f503e40f603f40fb03dc0fa03e00fc03f80ff0408101040010304101050418107042010a042c10d043c109043010e0454112fffc1100444114044c116046c119045c118046811c047c12004741210478124048c122fffc125049812704a812904a013304ac12c04b412e04c012f04c413404d413204d813704e013a04f013b04fc13904f413e050014205041430510145051c149051814a052014b053414e053014f0547fff0548155054015705501560564158054c15a057415f056c160058415c058c1640594167058816805a816b057bfff05a416605b016d05b816f05c817305c417005d017505dc17805d817a05e417d05f017b060817e05fc180060c18106101870624185061818a062018b063818d064818c063c1960640193fffc1940644197066019d065419a067819c066419b067c1a106881a0068c1a406941a706a01a606a41ad06a81ab06b3fff06bc1b006b81b106d41b206cc1b406dc1b606e01b906e81bc07001bb06f41be07041c206fc1c307141c607241c707101cb07201ca073c1cc07341d007481ce07441d307501d607541d70767fff07601dd07681db077c1de078c1dc07841e007901e207941e807981e707a81e907bc1eb07b01ed07b81f0fffc1f107dc1f207cc1f80a902a607d02a507e42a70aa42a80ab02af0ab42aa0aac2b00ab82b10ad02b20ae42b60acc2b50ae02b70ae82be0af02bd0aec2bf0b042c20b002c40b0c2c60b281f50b142c8fffc2c70b242cb0b302cd0b3c2d10b582ce0b402d40b5c2d20b4c2d50b642db0b742dc0b602de0b682e0fffc2e20b7c2e10b8c2e40b982e70ba42e80bb42e50ba82eb0bc02f20bb82f10bb02f30bd42f40bbc2fa0be02f70bd82f90c002fb0bf02ff0bf83010bf43020c103050c183030c2030d0c281f60c1c309fffc30b0c303120c383130c4030f0c443140c5c31a0c543190c6031b0c5831c0c7c31e0c743200c843220c90323fffc3250c983270ca83290ca032d0cb032b0cb832f0cc43300cc83360ccc3340cd43370ce43380ce833b0cf033d0cfc33e0d003410d083430d103470d143460d243480d2834b0d301fafffc34e0d3434f0d403580d443530d5c3590d483540d543560d7035f0d6c35a0d7435e0da43610d883640d803660d8c367fffc3680dac36a0db436c0dbc36e0d943700dcc3740dc83750dc437a0dd83780ddc37c0de437d0dec37f0e043800df83830e083840e143860e303870e2c3880e2438d0e2838e0e3c1fbfffc3900e443950e4c3960e7039f0e5c3980e483990e7439a0e5039b0e8039e0e8c3a10e9c3a60e943a20ea03a90eb7fff0e903aa0eac3ac0eb83af0ee83b00ec43b20ecc3b50ed03b70ee03bd0ee43bc0ed83bb0ef83c20efc3c10f003c70f103c30f183c80f143c90f343ce0f303ca0f3c3cb0f503d10f401fd0f5bfff0f483d30f5c3d80f543dd0f643da0f703db0f883df0f783e10f903e00f8c3e70fac3e60f943e80fb43e9fffc3ec0fa83f20fb83f00fd83ef0fc43f30fe03f40fe43f50fdc3fa0ffc3fb0ff03fe0ff44011008405100c40410004071024408101840a103440f102c40c104440e10404121050416104c1ff1063fff105441b105c419106841e10904211070429109c41d107c422108042310a0426109442b10a842d10b042e10c042f10c4435fffc43210d043810d843310ec43710f443910f844010e843f10f04411110442110c44611144481124447112c454113044e113c44a114844d1168453114045511644511158205fffc457116c45f116045c117845d118c46011904651184468119c46a118846611a446c11ac46d11b847211bc470fffc47311c447411d447b11dc47811f447611e847911f847c11fc482120448312004841214488122448a1218490121c48b123848c123448f1250492125449112704931264496125c49a12601fc127ffff12744a3128049b152c4a9128449e152054c152454a153854d154054f1548551154c554155455715585581567fff156c55c156855d157855f1584560158c5621590565159856715a056a15a456c15bc56d15b856b15c057115dc57315c857515d857915d057a15f057815f457b161057e160457f1294201fffc58316085801614586161c588162458a163058b163858d163c5901648593164459616505971668595166459c166c59e1677fff166059f16905a116885a716805a5168c5a616a45ac16a05aa16c05ad16b85b116ac5af16cc5b216e05b416d45b616dc5b916f45ba17045bb16f85c316f05bf17005c21290200fffc5c417145c6171c5cc17345c917285cb17205ce17405d2173c5d417445d317585d717645d517605dc17685ddfffc5db17805e117885e317945de17985e4179c5e8177c5ea17a45eb17b45ee17bc5ec17c85f117c05fa17cc5f617f05f417d45f717f45f817e45fe17ec5ff18086041800601181c60312ac207fffc605181860b1824608182860c183460f18386101858612184c6151844614185c618186461a186c61c188061e1887fff187461f18886231890627189462618a462818a862b18c062c18b862f18b463218c463418f063318dc63a18d863518ec63918e063d18fc6401908643191064118f8645191c64a12a0204191bfff1930649192064d192c64e194464f1940652194c65419586571954659197865a196c65f1980658198865c1974664198c6651984666fffc66719a866819ac66c19c066e19c866d19bc67319c467419a467719d867519e067919f067b19e867f19f468019f86831a046821a146841a1c6891a2068a12881fefffc6861a3068e1a2c68f1a4868d1a446901a4c6941a546961a606971a686a11a6469b1a706a31a7869d1a7c6a2fffc6a41a806a51a986a81a9c6a91abc6aa1aac6ae1ab46ac1ac06b71acc6b41ac86b51ae86b61ae06b11ae46bc1afc6bb1af46be1b006c51b046c21b186c31b106c71b206ca1b246cb12a8206fffc6cd1b306cf1b386d01b486d41b446d31b686d51b586d71b606d91b7c6db1b746dc1b886de1b946e01b846e3fffc6e41bac6e61b9c6e91bc46e81bb46ea1bb06f21bb86ef1bc06f41bdc6f31bd86f51be86f81be46fb1bf06fd1bfc7011bf87001c087031c187051c247041c2070a1c2c7071c3070e1298202fffc70d1c4070f1c487111c4c7141c5c7161c5471a1c607191c6c71c1c7471e1c8071f1c907211c887231c9c7251c98729fffc72b1ca072a1cb072e1cbc7301cc47361cb47321ccc73c1ce47341d007351cdc7381cf473b1ce873e1cfc7421d107411d207431d1c7491d187451d3074d1d2874f1fb074e12b0208fffc7501fb47ee1fc07f21fbc7f11fd47f81fcc7f41fdc7f61fe47fb1ff08021fe87fd1ff87ff2000801200c804201bfff201c805202080c202880b202480d2038810204480f20488142060815204c816206881c2064817207481e208081f2090823208881b20a08212094826209c82920a882b20b075112b4209fffc82d20bc83020b883220c483620dc83320d083520e083920e883c20f483b210083e20fc84321048422114844fffc846211c848212484b212884c213c84d21388512154852214085421608532158859216885e217085b215c85f217486121808662188864218c865219c86821a486b21b086e21b475412c020cfffc86f21c086a21c487221d087521e087321d887721f887921e887b21f487f21f088122008832208885221c884fffc8862220889222888b223488c224088f22388912248893225889422608952264897226889b22708a022748a2227889f22848a322988a422948a8229c8a922ac8aa22bc8ad22c075312bc20b22b88b322b08b4fffc8b222d88b122dc8ba22e08b522ec8b922f08bd22f88c222fc8c623048c323008c423148c72323fff23248ca23308cb23388cd23548d3233c8d023448d2235c8d423608dc23648d623808da236c8e223788dd23848e323908e5237c8e723988e923a08eb23a88ec23b48ee23c075712cc20ffffc8fb23c48f223cc8f423d88f523bc8f723e08f923e88fc23f490123f88ff240c90024109022418905241c908242bfff242490d242c910243090f2438911244c91224509152460917246491a246c91c247891d247c91624849262480922248c92524a092724a492c24b492424bc92e24a892b24c075212b820afffc93524c893424d893124cc93724e493b24e093e24e893d24f093f2500942251494125189432520944251c94bfffc94d2528949253c94e2540952253095325549512558954256095a255c95b256495f257495e2570963258096125889662590965259c96b25a097325a496a25b496c25b897025c875512c420dfffc97425d896f25dc97125d4979260897825f897a25ec97f261497c25f49842600981260c986262098a261c98b2627fff263098d263c99026489942638993265899726449982674999267c99c265499b26689a026889a326789a4269c9a526849a926989a826a89ab26b49ac26bc9ae26c09b226c475b12dc213fffc9b426cc9b526d89b926dc9b826e89c226ec9be26f09c026fc9c326f49c1271c9c927189c427149c827289cbfffc9d127309cf27349ce27409d327509d527609d227589d7276c9d927709da27749de277c9e327809e127909e527889e727989e827a49eb27a89ec27b49ee27cc9f127c09f227d075812d021027d7fff27e09f727e49f62a449fb2a40a942a4ca962a48a992a5ca9a2a54a9b2a70aa12a78a9d2a60aa42a7caa3fffcaab2a88aa02a98ab02a94aa72ab0aa82aa4aad2aa8aae2abcab12ac8ab62accab42adcab92ad4ab82ae8abb2af0abe2afcabd2b14ac02b10ac72b04ac62b24ac22b20aca27f075912d4211fffcac32b38acf2b2cad22b30ad12b34ad32b40ad52b50ad72b6cad62b60ada2b64ade2b7cadd2b88adc2b80ae1fffcae72b94ae62b8caeb2b90af32ba0aea2ba4aee2bc0aec2bb4aef2bc4af42be4af22bdcaf52bd8af82bf0afa2bf8afb2c08afd2c00aff2c0cb072c18b042c04b052c28b0b27e875612c820e2c23fff2c34b0e2c24b0c2c48b0f2c40b112c54b142c5cb132c58b182c74b1a2c6cb192c78b252c70b212c88b1ffffcb262c80b232c90b282ca4b272ca8b2c2cb4b2e2cacb332cbcb302cc4b322cd8b342ce0b352ce8b3e2ce4b3c2cdcb412d14b3b2cf4b432cfcb4a2d00b462d08b442d20b4727f875a12d8212fffcb4c2d24b502d2cb4e2d3cb522d4cb512d58b542d54b4d2d70b572d68b592d60b5f2d6cb5e2d74b612d88b63fffcb642d94b662d80b672da0b6a2db0b692dacb702db8b6d2dbcb712dccb752dc8b762ddcb742de4b7a2decb782df0b7e2dfcb802df4b872e04b832e08b852e10b862e20b8a27fc76012f02182e37fff2e24b8b2e30b8e2e44b8f2e48b932e40b952e5cb942e58b982e64b9a2e74b9b2e70b9e2e7cba12e80ba32e8bfff2e90ba52ea0ba92ea8ba62eb0ba72eacbad2ec4bb22eb8bb42ebcbb02eccbb52ee0bb62edcbbb2ee8bbd2ef8bbf2f00bb92f10bc32f04bc22ef0bc52f18bc82f1cbc9280475d12e4215fffcbca2f30bce2f2cbcd2f3cbd02f48bd12f4cbd52f50bd72f58bd82f68bd92f6cbdc2f74be12f78bdf2f80be4fffcbe32f88be52f9cbe82f98be92fb4beb2fa8bec2fc4bef2fb8bf42fccbf62fc0bf72fc8bf52fe8bf92fe0bfb2ff0bfd2ffcbfe300cc013000c023010c053018c0a301cc0827f475e12e8216302cc09fffcc0c3038c0d3040c0f3048c133044c143054c183058c19305cc1a3070c1e3080c1f3074c1b3084c263093fff309cc2230bcc233094c2830a4c2a30b0c2b30b4c3030b8c3130ccc3630c8c3730d4c3d30e8c3830d0c3930f0c3f30ecc3e3108c41310cc453110c40311cc463130c4a280c75f12ec2173120c4d3124c4efffcc4b3144c4f3140c52314cc543154c56315cc583164c5a3170c5b3174c5f3178c60318cc623184c643198c6b319cc65fffcc7131a8c6831b4c6c31a4c6e31bcc7031c8c7331d8c7831dcc7931d0c7531e8c7b31f8c7f3210c8131f4c8631f0c803208c85320cc883224c8a27bc74b129c203322cc873230c8efffcc8d323cc903244c92325cc933260c953258c99326cc9a3250c9c3284c9e3274c9f3280ca63288ca5fffcca3329cd3432a0d3534d8d3a34f8d3734ecd3f34e4d3834f0d3d3500d433508d413510d453518d48351cd4a3534d4b3538d49353cd4c3544d52354cd503550ca9281076112f42193554d56355cd58356ffff3564d5a3570d5d3578d63357cd613580d643594d62359cd693598d6a35acd6835b0d6dfffcd7035b8d7235bcd7135dcd7335ecd7635d4d7435e4d7835e8d7d3614d7f35f0d8035f8d833604d823618d843620d893630d873638d8b3634d8a363cd913640d923650caa280876212f821afffcd933654d983658d9c365cd99367cd9e3680d9a366cd9d3688da13690da5368cdac3698da736a0da936a8dab36b7fff36b8daf36c0db136d0db236d8db336dcdba36f0db936e0dbb3700db536fcdc43708dbe3704dbd370cdc53718dc9371cdc83728dcc372cdd03734dd1373cdce3748cad2824765130421d375bfff374cdd43754dd73760dd9376cddc3768ddd377cde03790de23778de33784de63794de737a0dec37acdeafffcde937b4dee37c8df037d0df137bcdf637ccdf537e0df737e4dfd37e8dfc37f8dfb3804e00380ce043808dff3814e073820e093818e0c3828e0b3834e0e3840e0f3848cb2281476a13182223844e13fffce173854e183858e1a3850e1b3864e1e387ce223870e233884e1d3894e203890e26389ce2838a8e2dfffce2938c4e2c38b8e2f38c0e3238ace3738cce3438d8e3538e0e3b38f8e4038e4e4238f0e3d38e8e473904e3f3914e44390ce483918e4a392ce493930e503934e4f3944cab281876312fc21bfffce4e3948e533958e583950e593968e573954e5b3978e623970e603974e5f3984e633994e663990e6739a0e6a39b0e6939affff39b4e6e39bce7039c8e7139d8e7539cce7939d0e7739e0e7a3a04e7b39f0e7e39f4e7f3a00e823a0ce843a24e863a14e8b3a1ce8a3a20e8f3a30e8d3a38cae281c766130821e3a40e913a4ffff3a48e943a54e963a64e973a60e9b3a70e9a3a80e9d3a78ea13aa4e9f3a88ea33a90ea53aacea73aabfff3aa0eac3a98ead3abceb33ab8eb03ac8eb13ad0eb53ad8ebf3ae0eb93adcebc3af8ec03ae8ebb3b08ebd3b18ec33b14ec13b10ec83b1cecb3b30ec93b28ecd3b3ccb4282876c13202243b3bfff3b40ed13b50ed33b48ed53b58ed73b60ed93b6ceda3b70edd3b7cede3b80ee23b94ee33b84ee43b98ee8fffceeb3ba8eec3bb4ee73bbcef13ba4eee3bc0ef33bc8ef63be8ef93bd0ef73be0efb3bf0efd3bd4efe3bfcf003c08f043c04f033c20f093c18f0a3c14f073c2cf0c3c34cb3283c76b131c223fffcf0e3c3cf113c48f143c40f133c58f153c5cf183c64f1a3c6cf1c3c74f203c7cf213c78f223ca0f263c8cf253c93fff3c9cf293cc0f2a3cacf2d3cbcf2e3cd0f2c3cccf313cc8f353cdcf443ce0f3c3cecf363ce8f3d3ce4f3e3d00f413cfcf433d18f453d08f4b3d24f4a3d1cf4c3d34cb5283876d1324225fffcf513d58f523d3cf4e3d5cf593f78fd93f68fd83d60fdb3f70fdf3f8cfdd3f84fe23f90fe03f94fe83f9cfe63facfe9fffcfea3fb4ff03fb0ff13fbcff33fb8ff43fd4ff23fe0ff73fe8ff93fecff63ffcffc40010013ff8ffd4009004400d0064015007402900e402d00840310093d4ccaf282c767130c21ffffd012404100d403d0154069011404d0174051016406501b407101e4075018407d0204085023409102640a5022fffd028409d02540b502b40bd02a40b102e40c103140cd03540c903440dd03940d903840e903b40f103d40fd03e410104341090454105044411904a4121047412d04d3d68cb6284076e1328226fffd04f41250524159053413105541390504151051415d05a4165058416d05d417105e4181063419105f41890674185069fffd065419906841a906f41ad06d41b107141cd06e41dd07441c107541e107641c907b41e507c41e907d41fd081420107e42090834211086421d08542250933d70cb828447701330228fffd088422d08c4229092423908d423d0904245094425d09542590994269098426d09c427d0a142750a042890a3fffd0a442a509e42950a6429d0a842a90ab42b10ad42d50ae42c10b142bd0b242dd0b342d10b942e10ba42d90bd42ed0bc42f90c043050bf430d0c243150c643210c43d78cba2848772133822a43250c7fffd0cb43290cc43350ce433d0d443410dc43450d2434d0da43550d843590d943750de436d0d7437d0e0fffd0e2438d0e143950ec43910e743990ea43a10eb43b50e943b90f243bd0f043c50f343d50f743d10f843e50f643ed0fa43fd0fc43f50fe4401101440d10444151023d7ccbb285c773133c22b285bfff4421106441d109442910b443110e4435112444110f444d111445111544651174461116446d11c446911e447511f4480a14fffd121448d1254491127449912a44a112244a512d44ad12f44c512c44c112e44c913544d113644dd13a44e513344e114044ed13d44f113f44f91413d6ccb7284c76f132c227fffd1424511147450d149451914a451514b452114c453914f45351504545152455515345511564561157456915dfffd15b456515c457915f45811614589164458d16f459916545a516745a116b45a917045c516c45c916e45b517345d517445e117645dd17945f117a45f918045f51813d74cb92854771133422945fd18345effff461118a461d1894609186462d188461518d463918f46311914649190464d1994651196465519afffd197466119c466d19d467d19e46811a1468d1a446891a546991a746a11a946a91ad46ad1ac46b91b046bd1b146d91b246cd1bb46dd1b446d51b946f51bc46e11bf3da0cc4288077c1360234fffd1c046e91be47051c2470d1c547191c747351ca47211cb47311c947111cf47391d147411d347491d747511d547651d6fffd1da47711dd476d1d8477d1e347791e047851e647951e2479d1e847911e947a91eb47b91f147b51f047bd1f347c91f647dd20047ed1fa47d51fc480d1fe3d80cbc2860774134022cfffd1fd47fd20149f120249f52814a0927e49fd2844a0d2854a012864a212874a2d2894a2928e4a4128c4a3528ffffd2954a452924a4d2944a612964a692974a8929b4a6529c4a7529e4a7d2a04a8d2a54a992a44a9d2a14aa52a84ab52af4aa92ac4ac12ae4aad2b24ac52b54acd2053d84cbd2864775134422d4ad3fff4ae52b74ad92b84aed2bc4ae92bd4afd2be4b012c14b092c54b0d2c44b192c94b1d2c84b2d2cc4b412cafffd2cd4b452ce4b3d2d34b492d44b592d54b652da4b612dc4b5d2dd4b6d2df4b792e44b812e34b952e24b852e74bad2e94b992e84bb52ee4ba92ef4be92f74bb12043d88cbe2868776134822efffd2f04bc52f24bd52f44bcd2f64be12f94bf92fc4c012fb4c052fd4c092ff4c0d3054c113064c213074c393094c3d30bfffd30c4c293104c553114c353124c4d3144c593184c5d31a4c6531b4c7131d4c8131e4c8d3224c853254c7d3264c9132a4c9d3284ca532b4cb132f4cb52063d8ccbf286c777134c22f4cbbfff4cc53344cd53304cd93374cc933b4ce93394ccd3384cf933f4d0533c4cf53404d0d3454d093464d11347fffd3494d313484d393504d2934b4d4534f4d513574d353534d553524d613564d6535c4d6d35d4d6935f4d793614d813624d913654da13664d8d3674da536a4dad2073d90cc0287077813502304db536f4db136e4dcbfff4dc13714dd53734dd13764de53774de137b4df137a4df537f4e013814e113824e0d37efffd3864e153884e253874e2938d4e2d38e4e313904e4d38f4e553924e653944e693914e5d3964e7139d4e6d3984e8539e4e7d3a24e813a44e9d3a54e8d3aa4e992093d94cc1287477913542314ea13a94eb7fff4eb93ab4eb13b04ec93b14ed53af4ed93b74ecd3b44ee93b94ee13bc4eed3bf4ef53be4f053c2fffd3c04f0d3c54f1d3c44f193c94f2d3ca4f353c84f313d04f393cf4f453d34f513d84f493d54f593da4f5d3db4f713dd4f653e04f7d3e14f793e24f953e84f9120a3d98cc2287877a1358232fffd3e34fb13e64f9d3ed4fa93e94fad3ef4fb93f14fc13f34fc93f74fd13fa4fd93f84fed3f54fe53fc4ff9400fffd4024ffd3fd501140350054095015407501940b5039408502940d503d41350314105055412504541450594185065417507141e506941b507541f508142150892083da4cc5288477d13642355093fff508d42550a5426509d42850b542b50a942e50cd42c50c542f50c943450c143550e143750e543650e944250f3fff50ed43e50f543f5101441511d44351114465115449512d44c513d44851294515135450514d44e515145551654525159457516945b5171458517545f517920b3d9ccc3287c77b135c233fffd4605185464518d4655189467519946851a546a51cd46b51b546c51c946f51b947051c547451d547651dd47afffd47951ed47851f147d51f947f52014825211481520d486521d48b52254855235488523948a524548c524948f524d4945265495525d49e525949a528549f526d2143dc0ccc28a0784138023cfffd4a0528d4a452894a552994a752a14a952a94ab52b552154995275481522548d525549152854a552b54b152ffffd52e54a952d54c953854c153154cd53454d953554ed53754fd53a54f954054f153d5509541551554b55215435519544551d54a5541549553554c553d54e52b120d3dc8cce28a8786138823e5557fff554955155515575559558556555a556d55d557155e5581562557d564558d5675585569559556655a157255abfff55ad56e55bd56c55c157155cd57655d157855d557b55dd57955f557e55e958355f157f5601582560558456155885619589562d58c562958d564958e52bd20c3dc4ccd28a4785138423d564158f564ffff56455945655597565959b5661599567559c568159a56895a3569559f569159e56995a756ad5a856abfff56a55ac56bd5b056b55ae56c55b256d55b356d15b856dd5b656e55bc56f95bf56e95bd57015c1570d5c457095c757155c657215c9572d5ca57315ce52b92183dd0cd028b0788139024057415cffffd5d2574d5cd57455d657515d8575d5da57715d957895db57755de578d5df57915e057955e657855e757a15e9fffd5ea57ad5ed57b15f057b95f257e15f157cd5f757d15f657d55f957e95fd57ed5fc58015ff5809601580d60758156085811606582d60c583560e52e12173dccccf28ac787138c23ffffd5fe584160a583d6125851615585d611584d6185859619586961d587961c5885620588961f5895624586d626589ffff58a162958a962c58ad62e58b562f58cd63058d963158d163258d563758ed63a58e163e58e5640590563c58fd6445909643591d6455919649592164a52e52193dd4cd128b47891394241fffd64b593164d594164e593d6515951652594d6555959658596565b596965f598165c597565e5989661598d664fffd6675995669599966a59a166c59ad66d59bd67359d966e59d167059dd67559c967859e567a59f967c59ed6845a0967d5a1568059fd6815a216835a1968752c12153dd8cd228b878a13982425a27fff5a296935a396905a3d68c5a356915a496945a556985a5d6995a696965a6d69d5a716a45a7d6a05a8569efffd6a75a8d6a25ab16a65aa16a95ab56ab5ac16ae5aa96b25ac56b35ad16b65ad56b75ae56ba5ae16bd5aed6be5abd6c05b0d6c15af16c25b156c45b256c652e921b3ddccd328bc78b139c2435b2bfff5b216cd5b2d6c75b316ce5b416d25b456d35b3d6d75b516d55b596da5b6d6dc5b756de5b7d6e15b816e25b616e55b8ffff5b916e65ba16e75ba56eb5ba96ed5bbd6ee5bd56ec5bc96f05bd96f15be16f75be56fb5be96f45bf17015bf96ff5c096fd5c0d7045c1570652f121a3de4cd528c478d13a4245fffd7005c1d7085c2570a5c2d7115c3970f5c497105c4d7155c597175c697145c6171c5c757195c6d71e5c7d720fffd7215c897235c917285c957265ca572a5cb572b5cb172e5cc572f5ccd7385cdd7c55cc17c45f217ca5cd97c65f1d7cc5f257cb5f357cf5f457d05f4973a52ed2163de8cd628c878e13a82465f4d7d4fffd7ce5f557d75f597da5f617d95f797e05f6d7dd5f857dc5f7d7e35f957e45f997eb5fa57e25fa97e75fa17ec5fb57effffd7ee5fc17f15fc97f45fdd7f35fd57f85fe57fa5fd97fc5ff97fd5ffd800600980660058045fed8036025805602d808601d80a603173252c52113db4cc928947811374239fffd80f603580e6041813605181560458176065812606981d6059818606d81c6079820608581f609182260a5825608ffff609982b60a182760a982c60b582f60b983060c583760c983360d983460d583a60ed83960f583860f984060f183f610984161118436115846611d73952f521e3deccd728cc78f13ac247fffd848612984b613184f6135851613985061258526151856614d8586155857616585a616d85c617d85e6175863fffd861618986461818686195866619d86961ad86c61c586e61bd87361c186a61b587261d187561d987761e187a61ed87c61f587961fd87e6209880620d73b52f921c3de0cd428c078c13a024452d58816217fff62118886219887622d889623188d623d88a624d88e6251892624189562458996261897625989f62694bf627189bfffd89e62758a262858a062998a462a18a362a58a762a98a562b58ac62ad8af62b98b062c58b262cd8b562dd8b662e18b462f18be62e973f52c920e3da8cc6288877e136823662e58bdfffd8bb62fd8c0631d8c463058c363098c863158ca63258c663318ce633d8cb63358d063498d1634d8d4635d8d6fffd8d563658da63618db63718dd637d8e063798e363958e463898e663858e763a18eb63a98e963b18ed63c58f263c18f363b98f463bd8f663d5735530121d3e34ce929147a113f42595cf58f863e7fff63e98f763ed8fd63f18ff63f9901640190464219026419903641d905642590a642d90d643d90c643bfff6441742645d911644d91264519156465916646d918646991c647591f647992364819216489926649192564a992764a192964b592b64b992c64bd744530d22e3e28ce6290879e13e8256fffd93064c593264d193364d593664ed93764e193c64e593d64e994064fd94364f994165099446515948651994b6533fff651d94a652594d653d94e654d951654195265519556559957656195a656595b657195e658995d657d961659196365ad96065a996c6595966659d74753052203df0cd828d079013b0248fffd96865bd96d65a597065b997165c997365d197565d997965e197a65ed97c65fd97765f597e66019866605982660ffff661d985661198a6625988663198e662d98d663d9906645992664d995665d9946659998667199b666599a66759a3667d9a766799a266859a06691749534d21f3e2cce7290c79f13ec257fffd9a566a99a666a59a866b19ab66b59b166c19b266b99b366d59b766bd9b866d99b466ed9bd66e99b966f19bffffd9c066f99c167099c367199c5671d9c467219c967319cb67359d067499cf67399d367299d467559db675d9d167699d667659dd67719e1677d9de6789746535922f3e38cea29187a213f825afffd9e367a99e767a19e667b19ee67ad9ef67c59f067a59ed67d99f467cd9f269a5a6867e1a6a69b1a6d69b9a7169c1a6b69bffff69c9a7369eda7469e5a7569d9a7c69dda7a69f9a7d6a0da7869fda826a11a816a15a806a21a866a25a876a29a8b6a35a8c6a41a8e67d574553192223df8cda28d879213b824afffd9f76a45a8f6a49a936a55a946a59a976a69a986a6da996a79aa06a71a9d6a85a9f6a89aa36a91aa76a99aaa6a95aa9fffdaa867e5aad6aadaac6ab9ab06abdab16acdab26ad1ab56ad9ab76ae1ab96b09abb6ae9abe6af1ac06afdac16af5ac46b0dac66b15ac867e974a53512303e30ce829107a013f02586b35aca6b2dac76b39ad26b31ad1fffdad06b25acf6b55ad86b4dad46b5dad66b69ad96b75adb6b79adf6b81ae36b85ae46b9ffff6b89adc6ba1ae96b99ae56badaea6bb9af26bb1aed6bc1af66bcdaef6bd1af86bc5af56be9af76bf5afb6bf9af96bf1b016bfdb00680174d53212243e00cdc28e079413c024cfffdb036c19b046c09b056c21b0c6c1db0a6c25b0b6c35b0e6c3db106c4db126c5db116c51b166c55b1a6c61b1c6c6ffff6c65b1e6c7db1d6c81b236c85b226c99b246c95b296c9db286ca9b2b6cb1b2d6cb9b326cbdb336cc1b316cd1b376ce1b356cd9b3a6cedb3d680574353492323e3cceb291c7a313fc25bfffdb3e6cf1a036ce5b406d05b3f6d09b466d0db446d25b476d15b4d6d2db486d29b4e6d41b4c6d49b4f6d59b51fffda056d51b576d61b536d55b5a6d71b596d6db5e6d75b606d7db636d91b666d85b626d9db686da5b656da9b6b6db5b6e6db1b6f6dc1b726dcdb71680974853552343e40cec29207a4140025c6811b746dd5b786de9b77fffdb796dfdb766df5b7b6df1b846df9b816e19b826e01b876e15b886e0db8b6e31b8d6e45a066e27fff6e29b906e39b936e3db946e55b9e6e49b966e5db986e6db9a6e71b996e75ba06e85ba26e7dba56ea1ba76e8dba96eb1bad6e91ba6682174b531d2233dfccdb28dc79313bc24b6ecdbabfffdbaa6ed9bae6ec1baf6ed1bb26eddbb56ec5bb86ee5bbc6eedbbd6ee9bbe6efdbc26f01bc16f11bc6fffdbc36f31bc56f1dbc96f29bc86f35bce6f4dbcb6f45bd56f3dbd06f49bd46f5dbd66f6dbd86f65bdc6f69bdf6f75be36f81be16f89bde6f99be4681d74e535d2363e48cee29287a6140825e6f954d86fadbe96fa9be76fa1becfffdbef6fb5bee6fc1bf16fcdbf56fe5bf76fe1bf66fe9bf26fedbfd6ff1bf4536bfff6ff9c047001bff7005c087009c037025c057019c077031c0a7039c12703dc0b7055c0d704dc187045c107059c14705dc1a706dc1c7065c1d686d75153712313e50cf029307a814102607087fff7079c237089c20707dc247099c277095c2870a5c2b70b1c2d70a9c3270b9c2f70c5c3370d1c3570ddc30fffdc3e70e5c3670e1c3b70fdc3c7105c3d70e9c42710dc447101c467115c477125c4b7129c487135c4c7139c4f7141c51714dc547159c527155c58682575453652353e44ced29247a5140425d715ffff7169c5b7165c5c7175c5f7179c647181c617199c63719dc687189c697195c6a71adc6c71b5c6e71bdc7071cdc7471e5c7171cbfff71d5c7771d9c7871e9c7b7201c7e71f5c7f7205c82720dc85721dc8a7219c8b723dc8c7239c8d7241c917259c937249c84678173c52611f43d40cac2820764130021cfffdc94726dc95725dca47261c9a7265ca67295ca87275ca77431d127435d0e7441d0f744dd117459d147475d15fffdd177469d1f7461d197479d21746dd227491d267481d287495d277471d2974b1d2b74b5d2f74c1d2a74c5d2e74c9d3374d1d3574e1d3674ddcaa683974f536d2333e4ccef292c7a7140c25ffffdd3a74e5a1c74fdd3b74f1d3e7505d407509d44750dd477515d497519d487529d4c752dd4d7539d4f7541d52fffda207545d537555d547559d597571d5a7561d5d7581d5f756dd5e7585d657589d64758dd6e759dd6a7599d6875a5d6b75b1d6d75bdd7075c9cac682975053752373e54cf129347a9141426175d3fff75ddd7675d5d7375e1d7b75e5d7a75f9d8175f1d7d75fdd837601d827615d877611d867621d8c7629d8f7625d957639d8dfffdd907645d937659d927651d977665d987669d9d7679d9b767dda17671da27691da07699da7768dda976a9da876bddb076adc9c67ed75352cd20f3daccc7288c77f136c2376869dac76b5db376c5db5fffddb976b9db276d1db676eddb776e9dbc7705db876f9dbd7701dc27711dc37729dc5fffddc6771da0f7731dc8772ddc9773ddcd7741dce7745dd27755dd6774ddd47761ddf7771ddb775dde17791dda7779ddd7781de57789de6778dca9687575d537d2383e5ccf3293c7ab141c263fffd70c5d497575d557565d8975e5d7d7615d817635d717645d9574c5d997775dd97675de176b5de576a5ded77cfffd77a5df97685d6573e5c9d70d5bcd6d95afd6a55a2d671595d63d588d60957bd5d556ed5a1561d56d554d53977a1de777addea77b5de977b1cbe68d177d53b12393e90d0029707b8145027077b9df1fffddef77c1df277d1df577e1df977dddf677e9dfd77eddff77f1dfe7801e037805e077809e047825e057821e06fffde0a7831e0b7845e137849e107839e157859e14783de177861e197869e1b7875e1c7899e1e787de207885e257889e2478a5e2878a9cab688577f538523d3e64cf529447ad1424265fffde2378ade2d78c5e2c78c9e2e78c1e2f78cde3678e1e3478e5e3578f9e3778e9e3c7919e3b78f5e427901e3f790ffff7915e487911e49791de4a792de4c7939e4d793de50794de527955e517959e577951e597961e5a797de5c7975e5e7981e62798de6179a5cc06879780537923a3e58cf229387aa1418262fffd76c7999e647995e6879ade6a799de6c79b5e6e79bde7779c1e7179cde7279d1e7679e5e7879e9e7b79f1e7d5e05e8079fbfff7a05e827a0de847a19e7f7a1de857a21e8b7a25e8a7a39e8c7a35e917a49e947a41e977a59e937a55e987a65e9f7a69e9b7a71cad683177053112283e10ce028f079813d02507a81e9e7a77fff7a89ea57a85ea37a99ea47aa1ea77ab5eaf7ac1eae7ab1eb27ac5eb97acdeb67ad5eb47ae1ebafffdebc7addebf7aedec57b05ec77af5ecb7af9ec47b01ec97b09ec67b31ecd7b21ed67b29ece7b3ded07b45ed87b55ed37b5ded27b79ed47b71cbf688d78253b923b3e98d0229787ba1458272fffdcb07b65edb7b69edf7b81ee27b85ee57b99ee37b91ee77ba5ee87badeec7ba9eee7bb5eef7bc5ef27bc1ef47bcdcc5fffdef87bd9efc7bd5efb7bf9efa7bf5eff7c05f007c09f037c11f057c1df087c31f097c19f0a7c35f0e7c41f127c4df157c51fb07c5dcca687d783538123c3e60cf429407ac1420264fffdcc27ec5fb27ecdfb67ed5fb87eddfb97ed1fba7c71fbd7ef9fbb7efdfbc7f01fc27f19fc17f11fc37f15fc8fffdcc17f25fca7f1dfcc7f3dfcd7f41fce7f55fcb7f45fd47f49fd37f71fd67f6dfd77f61fe17f69fd97f75fe57f7dfde7f81fe37f89fe47c69cc4689178453912403e70cf829507b01430268fffdfe77fa1f167f99fe97fadfec7fcdff07fa9fed7fb9ff57fbdff27fe1ff47fd9ffb7fe5ff77fc5ffa7ff1ffffffdffd7c660007ffa0048006003800a005801e0088026006802e00a803200d803a00f80460168042012805601380520188066017808201a7c61cc3688979253c124c3ea0d0429807bc1460274fffdf1d807601c808e01b807e01e8086022809a02480ae029809602880aa02780b202d80ba03080c602f80ca0337c7a034fffe03580da03b80de03880ea03980f603f810203e80f2045810a047810e0418126044811a048812a04b813604e8132051813e0507c6dcc668a1785538923e3e68cf629487ae1428266fffe052814e05481560568162057816605b816a05c817605e817e060818e061819a0628196064819e06c81a606a81a206b81c206d81bbfff81d207281be07181da07381d607a81ee07781e207981fa07c81fe07d8202083820a08182120868222085821e0897c7dc88679174052711f83d50cb0283076813102207aadeaafffdf227be5f267c85f237c91f257ca1f297cc5f307cc9f2e7cbdf2a7cd1f337cd5f367cddf387ce9f3bfffdf3c7ce5f3d7cf9f2b7c2def77b75ec37aa5e8f79d5e5b7905e277835df37765dbf7695d8b75c5d5774f5d23823208a822e08d824208f7d25cc7689578653952413e74cf929547b11434269727ffff7279f277d09f40823a091824e0928252095825e096826a098827209d826e099827a0a0827e0a382860a27325f3f7d05caffffdf4a829e0a4829a0a982960a882ae0ad82ba0ac82be0b082ca0b182de0aa82ce0b482f20b682d60b882e60be82ee0ba7d0dca167f575a52d92123db8cca2898782137823afffdcb27d360c182f60c082fe0c3830a0c883120c683160c7832e0cd832a0c9833a0cc83460d283420d4833e0d37335f488357fff835e0d683660d8836e0dc836a0df837a0dd83860e283820e383960e4839e0e683aa0eb83a20e983b20ed83be0f083ba0f37d41cb1683576953092213df4cd928d479113b4249fffdf4b5315f467d460f283d20f683c60f783f20f583e20fa83ee0fd83fe10083e6101840e106840a10483fa107fffdf4c7d3d4cc7d4a105842210c842610a844610b844e10d845a10e843e11a8442112845e1188466115845211f8476121848e11c846e11e7d4dccc689979053b52483e94d0129747b91454271fffdcc87d8e120848a1268496127849212884a612c84aa12b84be12d84c213384ba13884d213184ca13584da13dfffdcce84ddf5484ea13c84e613b850e13e84fe1408522146850614285321448516147852614a853a14d852e150855214f854a15385561567d55ccb68a579153c524d3ea4d0529847bd1464275fffe151855e1598576158856a15c856e15e857e1618582165858a164859a16385a616785aa16885b216f85ae16d85bbfff85ca17085c617385d217585e617785da17885ea17e85ee17c85f617f8602183860a18a86061868612185862218b861e189863a1927d89cd868a979653c924a3ea8d0629887be1468276fffda0b8635f4e864618c86421938652197863e195866219c865a199867a19a867619f866e1a286921a0869a1a37d91a388687fff869e1a986a21a586aa1ac86ae1ae86ca1ad86be1b186d21b086ce1b586de1b686f21b886e61bd86ea1bb86fe1be870a1c07d5dcae684176d53252253e04cdd28e479513c424d87161c1870e1c6fffe1c787221ca87261cb873e1cc874a1d087361d387561d887521d6876a1ce875e1dc87661dd8787fff876e1de878a1e4877e1e087a61e387b21e587b625887ba256895e2548956259896a25b897a25f897225d89822648986262899a1ef7d99cd968d579753cd2493eacd07298c7bf146c27787c3fff87ca263899e26589a226e89be26a89b226989c226d89e227589c627489ce27689ca27989ee27789ea28087c627c8a07fff879a27f89f627e8a0a2848a1a2878a262888a2a2838a2e28e8a3228d8a4228f8a522968a462978a4a2958a4e2998a621f37d59cb3684976e53292263e08cde28e879613c824efffe29a8a722a08a7629b8a7a2a58a862a28a8e2a68a922a78aa22a98aaa2ab8ab22ad8aba2b08ac62b28ade2affffe2b38ad62b48ada2b88af62bb8af22be8b0a2ba8b022c38b062c68afe2c48b1e2c98b2a2c58b2e2c88b322d08b3e2d18b362ce8b561f67d61cd168e979953d52513eb4d0929947c114742797d97fff493e2d987d62d48b4a2d78b5a2db8b6a2d88b722dd8b7a2df8b8a2e18b8e2e08b962e88b922e68ba62e7fffd24e7d9e2ec87d22ee8baa2f08bae2ef8bd22f58bce2f18bca2f68be22ff8bde2f98bea2fc8bee2fe8bf63008c063028c123038c1620a7da1cdd68d979453f52593ed4d1129b47c914942817dbbfff87e23098c1a3088c2e30c8c3630e8c2a3108c3e3118c4a3138c563148c5a3178c6231a8c763198c7a31bfffdf6a87e631c8c823268c7e3228c963288c8e3248ca63278cb232f8cae32e8caa3318cce3308cb63328cd63348cda33c8ce23378cea2067db1cda68dd79353bd24b3e9cd03297c7bb145c27368b3fff5e223398cfa3408cf633f8d063428d0e3468d163478d1234a8d2234d8d3a34b8d2634c8d3e3508d463535e56352fffda118d5e3588d5a35a8d6635d8d6e3608d7e35c8d8a35e8d523618d923668d8e3678d9636c8dae3698daa36d8dba3708dc62087dc5cd068b578953a12443e80cfc29607b4144026c8dca3757c46368fffe3748dda3778de637c8dce3788df637f8dfa3828e0237a8e063838dee3848e163868e2238bfffe3878e2a38c8e3638e7c3e38f8e463908e4a3948e4e3978e5a3988e663958e6a39c8e6e39f8e763a08e923a28e7a3a18e963a98e9e2097da5cdc68e579d53e52553ec4d0d29a47c5148427dfffdcb472d63a67d663ab8ea23ac8eb63af8eaa3ae8ec63b08ece3b78eca3b68ed23b88ed63b98eea3bb8f063bc736dcde7db7fff8efe3c08f123c28f0e3be8f163c68f263cd8f2a3c78f323c88f2e3ce8f3e3d08f463d38f563d68f4a3d48f623da8f661fd7d6dcb6684d76f532d2273e0ccdf28ec79713cc24f8f763db8f723df8f863de8f823e28f923e38f9e3e88f97fff8faa3e68fa63eb8fb23ed8fba3f48fbe3f68fd63f88fde3f98ff63fa8ffffff8fee3fe90023fc9006402900e40790164069022404902a410903a40c903e412904e4149056417905a411906a1c47c81c7c676173452411ec3d20ca4280075c12e0214fffdf5c906e41890661fa907a41c9076421907e427908a42090a2424908e42690ae42a90b242990be42d90ba4308831f6b90c7fff90ca43390da43490de43590e243b90ea439910a43c910e43d90fa444910244693e644791224fb93e24fd93ea50291161fb7d75cb7685177153352293e14ce128f479913d4251fffe1f7912e4fc94024ff941250391264fe94165079406506942250a942e50d9456509946250c944e51d9452512fffe516881e44a913251a945e51b9472519947a51f9486520948a523949252d9496526949e53094b252e94be53194ce53494d6532913e20f7dbdce068ed79853d12503eb0d0829907c01470278fffe44d94e220b94de53694e644e94ea53b94f253d950653f94fa54695225479502549952a54b953654c953a54ffffe20e91425519542451954a55395525569566555955e558956e566956a5629582561958e564959e56995a256a95ae56d95ba56c914a20d7dc9cdf68f979a53d92523eb8d0a29987c2147827afffdcb8917256595c257195be57395d257595ca57a95f657c95ee57e960258595fe581960a584961e5889626586fffe5839631cb99176595962e58d962a58e963e5969666594966e597966259a967259f967a5a496825a296765a196965a3969e5a9917a2107dc1cf268f57aa54192623ef8d1a29d87d214b828a738bfff68f245396ba5af969a5a896c25b396c65b496ca5b696e25b796d65bc96ee5b996ea5bd97025be970a5c8fffdce5689e5c191965c996fe5cb972a5d097325ce973e5cd97465d297525d5971a5ac964a578957a54494aa510975a5d797665d3918a2127de1ce1690179c53e12543ec0d0c29a07c4148027cfffe45f8846460976a5d897725db97765e2978e5e097925e797965ea979a5e897ae5e997b65ee97b25ef97de5f0fffe464884e46397c65f297ce5f497ea5f697d65fd97f25ff981260698025fe980a601980e6099816607983260b983a60a985a60891862147df1ce969057a154292663f08d1e29e87d614c828efffe60f7e5a60d879e61098466149866617986261a988261b987661c987a623988661f9896626988a62498a6627fffdf7d98aa62b887263098ba63198a263398ca63498da63598de63998e263c98ee63a98f663f98fa6409906642990ea41991264a919a2207e09ce469497ae54312683f10d2029f07d814d0290919ffff99166489936650992e64c994664e993e652995265399566579962656997665c9966a40a90e65b997a665fffe662996a66491aa667999a66999b266e99a266a99be66b99b679c99ca6719eda678a90aa44a96a674a96ea4599c2a5c9e7667391a22227df9cf569397ad54252653f04d1d29e47d514c428d99fe681fffe67799fa67c9a0a6809a0e6869a126879e7a79f9e826889ee27a19f427b7a976a5ea97ea76a9d6a74fffe6859e8a7a39a2a7a49e967a69e9e7a89eaa7ab9eb67af9eee7ba9f4a7b1aa3e7a9a9dea78aa3a7b9a982a469ec2a799f4668c91ae2217e01cf669457af542d2673f0cd1f29ec7d714cc28ffffdca29a3e46c9eca68d9a2668e9eba7bc9ef668b9efa7bf9f027c19f0a7c89f0e7c79f267d49f4e7d59faa7eb73de6909a62469fffe6a09a466999a727ca9f127c59f5a7cb9f327d89f667da9f5e7ec9fb67db9fbe7dc9f867e29f76a91a01669a91de1e87d11ca067f175852d12103db0cc82890780137023868c3fff7dd621891b65c391e269399d64799f7a7df9a767e39f927e59fc27f19f9a7ee9fca7f39fd27f59fda7fb8895f81fffe47a67fa69b91f26969aca47d9fde7f89ff67f99ffa7fc9ffe8079a7a804a022806a002809a03680ca03aa90a07a69f91fa2177dcdccf68ad787538d23f3e6ccf7294c7af142c26791da6a191effff9a926929a8a6a59ae26a89a9e6a69ace6b49a8e6ab9ada6b79ad66bc9ae66bb9aea6bf9afa6c0fffe6bd92026c791fe6c39b426c19b0a6ac9a52679997e64698b261297e25de97125aa9642576957254294a250ea02eaa8a02a6cc92062237e75cf969557b054352693f14d2129f47d914d42919247fffa04280fa046812a04e816a062819a05681fa08e820a086824a08a839a096a7aaa4aaabaa52ac3aaa6adcfffe490a09e828a0a682aa0b682ba09a833a0b2830a0d282fa0c6832a0e283aaaaa83bab12aadaa5aa7ca98aa48a0f6ac7a0f26cd920a2247e61cf469417ac54212643f00d1c29e07d414c028c73526cafffe67a9b166c69b4a6769b3a6cf9b126d69b466d49ba66d39b566d89b6a6e69b9e6e89baa6f59bb670073e26ebfffe7019bb27039bba6dd9b266a99a5667b998664798b661397e65df97165ab9646577957654394a650fa0faac5a1b2704921221d7de5cd568c578d53a52453e84cfd29647b5144426d924a23ca0fe840fffe660a126483a109f99a116843a106847a11a84ba12aac2a132adfaa4eac6ab22ae4ab7aaf6fffdf8388664879c168449156852a136854a13a855a15a853a162857a17a86dabdeaddab36aaeaa66a7fa996a4ba172b45a166706924e2267e5dcf3693d7ab541d2633efcd1b29dc7d314bc28bfffe1ff9bc285aa16e864a17e85da1961fca186871a18286ea19e863a1ca866a1ce868a1be870a1d2879a1d687788ea6f18857fffa1da87aa1ee87ea1fe878a1f6881a202882a21e888a22687ca18a848a0ba8149fea7e09f1a7aca22eaf8a2ea702925e1fe7d69cbb685d773533d22b3e1cce328fc79b13dc253fffe1ea7d163f08fce6db9b7e6dea22a3f2a21a8179b6688ca06a88da23e88ea242892a24e896a252895a24689788f5f84925a707fffe70a92aa70c9b7240da26689ba26289ca26a8a4a2828a1a28e8a2a2968a6a29e8a8a2aa8a9a2b2afaa2ae71a92161eb7d1dca367fd75b52dd2133dbcccb289c783137c23bfffe23f9c6e708a2be74ea2b6494a2c68aea2ca8bba2f28b0aac2ae0a2d2acaac46ae1abf2b10ab9eaf9b392ce5fffe22d9c264989c7271fa2f68bfa2fa8c0a30a8c3a3068c4a316b15a9eea47abeeae3ab26aafaa56d1aa986ce6b4d2b13a31a71d92ae23b7e69cfa694d7b1543926a3f18d2229f87da14d82927dfffff915a227a31e4549b228b3a2d68caa3226d7a3268cda3528cfa32e8d5a35a8d7a3328d8a3bece7b462d328903fff9c35f5fa33a471916a71ea3668daa3c28dca37a8dda36e8dfa3868e0a38a8eeb59e8f1b4dad19a3d6ce8b672b14a48a721926e2287e15ce368fd79b53dd2533ebcd0b299c7c3147c27bfffe8e3a3928e5a3ca8f3a39a8f4a3f68f6a3e28f7a48eafdaaceb44ad1aafeac4ab47ad22b92ae4ed35b4ced69a39ffffa3e68fca3ea908a40a90aa492925a926927a9f6a97abfeb49ab2eb19b66aae5b59aab1b4e6d1fa98ecebb5aab94a4f272092b62297e19ce6690979e53e92563ec8d0e29a87c6148827efffe49a91ba6e088066e19b8e6e2a3ee8e8a3fa8ea9b92909a3a68ffa436901b416926a4a2d02b406d00b3fecfe937e722fffe2009c964999bda70ea4a66aea42e93fa50693da502942b73a93eb682943b5b2a4db4e2d1ba99aceab412b4aa69a72792b221a7dd9cd268b978a53992423e78cfa29587b2143826afffe4959d3e4b0a402750acaeb16a512b01a51ab2aacb2b1bacbab2dacceb30b54ed1eacbed50b53ed4eb536d4cfffe49d92c67239d4e958a99e959ab3aa80a93298aae56a9aac0ab50b73eb18b692ae2b5b6aacb4f2d1cb422ceeb55ab31a51e75192ba23e7e79cfb69517b2543d26b3f1cd2329fc7db14dc2937dd3fff69164af92e27269ca2729a34292ba40e90ea4aa945a432d9ba5ca910b686d52a93adb8b676db6b6d6db4695ffff7e6e72a9c3e752937a92ca4b6488a44692fa55a990a93e948b6faa69b67aa82b5aed51b4ded1db40ece9b6deb98a56a75692d622a7e1dcf069317a854112603ef0d1829d07d014b028892de4b29aaa754fffe6f29d568b6a456930a4baa9ba4cea9ca572d70aa82a9db61ed86b616d84b60ed68b606d809386768fffe49ca43e7349bde95ba5c66ada5c2b32a702b4bad869beb74adb9b67ebc9b5bad54b4ead20b41acecb622b7ba63675792ce21b7dddcd368bd78b539d2433e7ccfb295c7b3143c26b7e7ffffa44a914938272ca45a95ea45e4e3aa0ea68aa06b6aad3e918ad36b66ad96b64ad8eb62ae6ab60ad7eb5efffdf8892d24a09d62937a692973a57e9c1ac5eb96ae6eb35ada2b4eacd2b1aac02ae6ab32ab2aa62a7ea992a4ab68ab78a76272493962417e71cfc69597b4544126c3f20d242a007dc14e0294fffe203927a6efa46646f9cda904a46e91aa9b2ab6a472ab4a44ed8aaad6dbbb746dd3b7b6dd0b7aed82b7a6de889124419d67fffa4c6470a526710a57694ba55eae8a52a960a62ea86b756a52b69ad8cb5cad58b4fad24b42acf0b702b9da5d2735927e2027d79cba6855772533922a3e18ce228f879a13d8252fffe4bb9cb6b9cb05276cb056c16b05eb67b066c18b06edd8b06ad22b072dbab7badd4b7b2e20b7bedd6b876e1c9cbffffab424a39ce2ae9ac12b1eacdab6cad32b7cae66bc6aeb2deab76adc3b6a6d8fb5d6d5bb506d27b436cf3b886c1da63276992f222b7e3dceb691d7a353fd25b3edcd1329bc7cb149c283fffe6f49bce6fc9bee6fa9be66f89c467139cba72b9c567399c2e7379cea73c9cee7319cf675d9d6a76a9d72782fffe76b9d6e7409cc27129bf66e59b2e6af9a5e67d998e64998be61597ee5e1971e5ad964e579957e54594ae511b6f2bafa76e78493922427e85cfd69657b5544526d3f24d252a047dd14e4295fffdf2ca586716a58a4729c52965a59aab7b7dead1a58edf2a592e0cab3edf0b826e08b81ee06b816e04b80ee02939df899dba73fa533fffa63ab7aa5da94da59ebc8a64ae1eada6df1b75edbdb68ed89b5bed55b4eed21b41ecedb82ebaea69671891d21d17cb5c89679574152751f93d54cb128347691314221fffd78c9d8691ea476936a4d6934a5a6932a5aa968a5de979a4e297aa64e975a652995a6a69a7a7d69daa7ce9f25ece785fffe9dca70a9aaa646978a5ae94fa4ee921a41e8eda34e8b9a27e885a1ae851a0de81da00e7e99f3e7b5b83abcaa7d275e92e621f7dedcd768cd78f53ad2473e8ccff296c7b7144c26f9287fffa63e9bfa5b273ea65aad4a71a216abaeb52ac0eb9eaec2bd0af3ebceaf36bccae5ebd1af8ebe2af1ebe09e0e22efffe489a5f2999a6aec1ea7669c3af4ebadae7eb79adaeb51acdeb1cac16aefab56abbaa86a87a9b6a53b87ebe1a7de76292f621e7de9cd668c978e53a92463e88cfe29687b6144826ea53bfff9dbe97ea5ee997a67699ba6b299ca6a2998a6be9ada6c29aea7129b2a7169c9a8469f6a83ea0ea7eea0cfffe771a7e69dfa71e9b1a67e97fa5ba951a4ea920a41a8eca34a8b8a27a884a1aa850a0da81ca00a7e89f3a7b4b82abe4a83678693a22437e89cfe69617b6544926e3f28d262a087de14e8296fffdf8a9db6aeaadf6abaadfab7fae06b80b776b84ae16df4ae0ee11b8fee3eb89ae3cb8eee3ab8e6e38b8dee367e83fffac76743ace2aeeae86c23ad4eb6daf52be7aecee22b83edf5b76edc1b69ed8db5ced59b4fed25b42ecf1b8f6b82a84277092fa22f7e2dce7690d79f53ed2573eccd0f29ac7c7148c27fa626988fffe986a616984a60e982a606980a6d69b7a5f69b9a7229dda72e9caa7329dea8aea2aa8a6a28a89ea26fffea13a7ea9e0a7369b3a686987a5b6953a4e691fa4168eba3468b7a276883a1a684fa0d681ba0067e79f367b3b88ec1fa8b6789939a2487e91d0069717b854512703f30d282a107e014f02987e526b0fffe409915e9509ac6952a552b08b8aeb09b8a6e28a556e42b896e58b95ee40b956e54b94ee52b946e50fffdf8d9d82745a7929b69162bb2a7e248ca84abd2b90ee2ab842df6b772dc2b6a2d8eb5d2d5ab502d26b432cf2b95abe6a8b278893aa24a7e99d0269697ba54592723f38d2a2a187e214f829a88ce6fefffe9a0916e99e9bfe9a2acf6b39b916ee0bb7eedea68eedcbb6eedabb66ed8bb5eed6bb56ed4bb4eed28917fff9e36744a742a3193a6b3ca78ebeba7f6e5bb906e27b836df3b766dbfb696d8bb5c6d57b4f6d23b426cefbb76bb7a85e773922a2327e39cea69197a253f925a3ed8d1229b87ca1498282ae1bfff9d06bb5aec6bbbaee6bb8aedabb4b972e44b976ec4bb0ee5abb06ec0bafeebebaf6ebcbaeeebabae6eb89e1eb8bac7ffffadc6b57bb8ec21ae96bbfaf2ee61b91ee2db84edf9b77edc5b6aed91b5ded5db50ed29b43ecf5bb0abe5a78a742928a2047d81cbc6859774534122c3e20ce4290079c13e0254fffe9cfa796a30a78678cb036b70a8ca78aae1ebbab01ec06b016c04b00ec02b006c00affebfeaff6bfcafeebfafffe7729d7e9e6a74a9b8a852c22a7f2beaaf56bc0ae82b8cadcab58acfab23ac2aaf0ab5aabcaa8aa88a9baa54bb1ac0ea8de78e938a2467e9dd03697d7bb545d2733f3cd2b2a1c7e314fc29b88c674afffe747a79eb24af66b229dd299ab026bdab022c27b0e6c38b0dec36b0d6c34b0cec32b0c6c30b0bec2e892ffffa7fa7469e42717a74ec20b02ebecaf5ebbdae8eb89adbeb55aceeb21ac1eaedab4eab9aa7ea85a9aea51bb1ec3aa86277592da22c7e41cec69217a4540125c3ee0d1429c07cc14a0284fffda18a5be9d49d269ba9d329e9ba56b8aba4ee5eba46e90ba3ee8eba36e24ba2ee8aba26e88ba1ee86ba16e84697a7779e2ffffa746a2fbb86ec5a80abe9a856e59b926e2fb856dfbb786dc7b6b6d93b5e6d5fb516d2bb446cf7ba4ac3ba7ae74b92962057d85cbd6865775534522d3e24ce5290479d13e425592fe9ffa7aaa00a816ba6afceba4afc7fffafbebeeafb6c88b21ec86b216be8b20ec82b206c80b1fec7eb1f6c7ca8bbfff921a9e8a73a9b4b0f2c24b02abf0af5abbcae8ab88adbab54aceab20ac1aaecab4aab8aa7aa84a9aaa50ba32c84a87277892ea2307e31ce869117a053f12583ed0d1029b07c8149028092a274da757fffa75a748ba5e9edbabeb56b97eeacbaaeeaabaa6ea8ba9eea6ba96ea4ba8eea2ba86ea0ba7ee9efffe7769d8e4a6a80e9eebb92ec9b226e96a85ae62b922e2eb852dfab782dc6b6b2d92b5e2d5eb512d2ab442cf6bac2bf4a8ce78f93ae2477e8dcff696d7b7544d26f3f2cd272a0c7df14ec297fffe764a6eea01a7be4ecb98ee7cb9eebbeb9e6e78b9dee76b9d6e74b9cee72b9c6e70b9bee6eb9b6e6cb9aee6afffe4a49d969ecb22ea06bb8aec8bab6e94a86ee60b91ae2cb84adf8b77adc4b6aad90b5dad5cb50ad28b43acf4b9eac3da8d679193b62497e95d0169757b954552713f34d292a147e114f4299fffe77ba6f29f1922ec0cbac6efebbf6eaebbeeefabb96ef8bbdeef6bbd6ef4bbceef2bbc6ef0bbbeeeebbb6eecfffe48e9deaa19b0faa07bb9eecabacee99b9fee65b92ee31b85edfdb78edc9b6bed95b5eed61b51ed2db44ecf9bbe6c8aa8d279493c224c7ea1d0469817bc54612743f40d2c2a207e4150029c88d3fff9c66475a6f6c42b106c40b0fec58b15ec56b156c54b14ec52b146c50b13ec4eb136c4cb12ec4ab126c48fffe238a882c8c9df24c0b112c26b042bf2af62bc2aea2b8eadd2b5aad02b26ac32af2ab62abeaa92a8aa9c2a56bbf2c59a8da79293ba24f7eadd07698d7bf546d2773f4cd2f2a2c7e7150c29ffffe7329e4ebdca75ec28b16ec5ab096c72b1c6c70b1bec6eb1b6c6cb1aec6ab1a6c68b19ec66b196c64b18ec62fffe779a876c8d9ccec5cb10ec29b03ebf5af6ebc1ae9eb8dadceb59acfeb25ac2eaf1ab5eabdaa8ea89a9bea55b9f6c73a8e279593be24d7ea5d0569857bd54652753f44d2d2a247e5150429db177fffb1d2c75bb2ec76bc66f18bc5ef16bc56effbc4ef12bc46f10bc3ef0ebc36f0cbc2ef0abc26f08bc1ef06fffec2ab17abf6b1e2f00bb9aeccbacae98b9fae64b92ae30b85adfcb78adc8b6bad94b5ead60b51ad2cb44acf8bc6ac90a8ea79693ca24e7ea9d0669897be54692763f48d2e2a287e6150829e9d9ffffa812a08bc06f34bc52f32bcc6f30bcbef2ebcb6f2cbcaef2abca6f28bc9ef26bc96f24bc8ef22bc86f20fffea1a9d9a9f0bc6ef02bba2ecdbad2e9aba02e66b932e32b862dfeb792dcab6c2d96b5f2d62b522d2eb452cfabccec91a8ee79793c62527eb9d0a69997c2547927a3f58d322a387ea15182a2fffea1fa826c92b1decaab23ec8eb29eca6b296ca4b28eca2b286ca0b27ec9eb276c9cb26ec9ab266c98b25ec96a8e7fffa82ac93b1e6c5fb116c2bb046bf7af76bc3aea6b8fadd6b5bad06b27ac36af3ab66abfaa96a8ba9c6a57bcdaca8a87a77d923e2357e45ced69257a5540525d3ee4d1529c47cd14a428592a64c2fffe4c393664d8935e4d693564d4934e4d293464d0933e4ce93364cc932e4ca93264c8931e4c693164c493cffff93064a79236473916643f909640b8fc63d78ef63a38e2636f8d5633b8c863078bb62d38ae629f8a1626bbcd6caba88677e936a2367e49cee69297a6540925e3ee8d1629c87ce14a8286fffe4dcb2b6cc6b316cc4b2a6cc2b306cc0b2fecbeb2f6cbcb2eecbab2e6cb8b2decb6b2d6cb4b2cecb2b2c6cb093dbfffb2bac94b1eac60b11ac2cb04abf8af7abc4aeaab90addab5cad0ab28ac3aaf4ab6aac0aa9aa8ca9caa58bb3acc3a88a77f936e2377e4dcef692d7a7540d25f3eecd1729cc7cf14ac287fffea3ea88ef1cbd3ef4ebd36f4cbd2ef4abd26f48bd1ef46bd16f44bd0ef42bd06f40bcfef3ebcf6f3cbceef3afffea24a82ef37bc76f03bba6ecfbad6e9bba06e67b936e33b866dffb796dcbb6c6d97b5f6d63b526d2fb456cfbbd46cc7a8f679993d62517eb5d0969957c154752793f54d312a347e915142a1fffe780bdaef6abda6f68bd9ef66bd96f64bd8ef62bd86f60bd7ef5ebd76f5cbd6ef5abd66f58bd5ef56bd56f549e6bfffbd4af38bc7af04bbaaed0badae9cba0ae68b93ae34b86ae00b79adccb6cad98b5fad64b52ad30b45acfcbdb2cc8a89678193762397e55cf169357a954152613ef4d1929d47d114b4289fffece2b386cacb37ecdeb376cdcb36ecdab366cd8b35ecd6b356cd4b34ecd2b346cd0b33ecceb336cccb32eccafffecc9b2bec95b1eec61b11ec2db04ebf9af7ebc5aeaeb91addeb5dad0eb29ac3eaf5ab6eac1aa9ea8da9cea59bd42ce0a8f279893d22507eb1d0869917c054712783f50d302a307e815102a0fffef86be16f84be0ef82be06f80bdfef7ebdf6f7cbdeef7abde6f78bddef76bdd6f74bdcef72bdc6f70bdbef6efffef6dbd4ef39bc7ef05bbaeed1badee9dba0ee69b93ee35b86ee01b79edcdb6ced99b5fed65b52ed31b45ecfdbe1ece3a8fe79b93de2537ebdd0b699d7c3547d27b3f5cd332a3c7eb151c2a3
open Friedland.Binary.PivotSteps
def mask := geometric 12168 12530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n97 := eval% (catRows 12168 (row 18 26 26 P) 97 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n97eq : catRows 12168 (row 18 26 26 P) 97 0 = block0n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block97n98 := eval% (catRows 12168 (row 18 26 26 P) 98 97)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block97n98eq : catRows 12168 (row 18 26 26 P) 98 97 = block97n98 := by decide +kernel
def block0n195 := block0n97 + (block97n98 <<< 1180296)
theorem block0n195eq : catRows 12168 (row 18 26 26 P) 195 0 = block0n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 0 block0n97 block97n98 block0n97eq block97n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block195n98 := eval% (catRows 12168 (row 18 26 26 P) 98 195)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block195n98eq : catRows 12168 (row 18 26 26 P) 98 195 = block195n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block293n98 := eval% (catRows 12168 (row 18 26 26 P) 98 293)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block293n98eq : catRows 12168 (row 18 26 26 P) 98 293 = block293n98 := by decide +kernel
def block195n196 := block195n98 + (block293n98 <<< 1192464)
theorem block195n196eq : catRows 12168 (row 18 26 26 P) 196 195 = block195n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 195 block195n98 block293n98 block195n98eq block293n98eq
def block0n391 := block0n195 + (block195n196 <<< 2372760)
theorem block0n391eq : catRows 12168 (row 18 26 26 P) 391 0 = block0n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 0 block0n195 block195n196 block0n195eq block195n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block391n98 := eval% (catRows 12168 (row 18 26 26 P) 98 391)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block391n98eq : catRows 12168 (row 18 26 26 P) 98 391 = block391n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block489n98 := eval% (catRows 12168 (row 18 26 26 P) 98 489)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block489n98eq : catRows 12168 (row 18 26 26 P) 98 489 = block489n98 := by decide +kernel
def block391n196 := block391n98 + (block489n98 <<< 1192464)
theorem block391n196eq : catRows 12168 (row 18 26 26 P) 196 391 = block391n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 391 block391n98 block489n98 block391n98eq block489n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block587n98 := eval% (catRows 12168 (row 18 26 26 P) 98 587)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block587n98eq : catRows 12168 (row 18 26 26 P) 98 587 = block587n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block685n98 := eval% (catRows 12168 (row 18 26 26 P) 98 685)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block685n98eq : catRows 12168 (row 18 26 26 P) 98 685 = block685n98 := by decide +kernel
def block587n196 := block587n98 + (block685n98 <<< 1192464)
theorem block587n196eq : catRows 12168 (row 18 26 26 P) 196 587 = block587n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 587 block587n98 block685n98 block587n98eq block685n98eq
def block391n392 := block391n196 + (block587n196 <<< 2384928)
theorem block391n392eq : catRows 12168 (row 18 26 26 P) 392 391 = block391n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 391 block391n196 block587n196 block391n196eq block587n196eq
def block0n783 := block0n391 + (block391n392 <<< 4757688)
theorem block0n783eq : catRows 12168 (row 18 26 26 P) 783 0 = block0n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 0 block0n391 block391n392 block0n391eq block391n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block783n97 := eval% (catRows 12168 (row 18 26 26 P) 97 783)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block783n97eq : catRows 12168 (row 18 26 26 P) 97 783 = block783n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block880n98 := eval% (catRows 12168 (row 18 26 26 P) 98 880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block880n98eq : catRows 12168 (row 18 26 26 P) 98 880 = block880n98 := by decide +kernel
def block783n195 := block783n97 + (block880n98 <<< 1180296)
theorem block783n195eq : catRows 12168 (row 18 26 26 P) 195 783 = block783n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 783 block783n97 block880n98 block783n97eq block880n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block978n98 := eval% (catRows 12168 (row 18 26 26 P) 98 978)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block978n98eq : catRows 12168 (row 18 26 26 P) 98 978 = block978n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1076n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1076)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1076n98eq : catRows 12168 (row 18 26 26 P) 98 1076 = block1076n98 := by decide +kernel
def block978n196 := block978n98 + (block1076n98 <<< 1192464)
theorem block978n196eq : catRows 12168 (row 18 26 26 P) 196 978 = block978n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 978 block978n98 block1076n98 block978n98eq block1076n98eq
def block783n391 := block783n195 + (block978n196 <<< 2372760)
theorem block783n391eq : catRows 12168 (row 18 26 26 P) 391 783 = block783n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 783 block783n195 block978n196 block783n195eq block978n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1174n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1174)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1174n98eq : catRows 12168 (row 18 26 26 P) 98 1174 = block1174n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1272n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1272)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1272n98eq : catRows 12168 (row 18 26 26 P) 98 1272 = block1272n98 := by decide +kernel
def block1174n196 := block1174n98 + (block1272n98 <<< 1192464)
theorem block1174n196eq : catRows 12168 (row 18 26 26 P) 196 1174 = block1174n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 1174 block1174n98 block1272n98 block1174n98eq block1272n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1370n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1370)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1370n98eq : catRows 12168 (row 18 26 26 P) 98 1370 = block1370n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1468n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1468)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1468n98eq : catRows 12168 (row 18 26 26 P) 98 1468 = block1468n98 := by decide +kernel
def block1370n196 := block1370n98 + (block1468n98 <<< 1192464)
theorem block1370n196eq : catRows 12168 (row 18 26 26 P) 196 1370 = block1370n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 1370 block1370n98 block1468n98 block1370n98eq block1468n98eq
def block1174n392 := block1174n196 + (block1370n196 <<< 2384928)
theorem block1174n392eq : catRows 12168 (row 18 26 26 P) 392 1174 = block1174n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 1174 block1174n196 block1370n196 block1174n196eq block1370n196eq
def block783n783 := block783n391 + (block1174n392 <<< 4757688)
theorem block783n783eq : catRows 12168 (row 18 26 26 P) 783 783 = block783n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 783 block783n391 block1174n392 block783n391eq block1174n392eq
def block0n1566 := block0n783 + (block783n783 <<< 9527544)
theorem block0n1566eq : catRows 12168 (row 18 26 26 P) 1566 0 = block0n1566 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 783 0 block0n783 block783n783 block0n783eq block783n783eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1566n97 := eval% (catRows 12168 (row 18 26 26 P) 97 1566)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1566n97eq : catRows 12168 (row 18 26 26 P) 97 1566 = block1566n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1663n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1663)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1663n98eq : catRows 12168 (row 18 26 26 P) 98 1663 = block1663n98 := by decide +kernel
def block1566n195 := block1566n97 + (block1663n98 <<< 1180296)
theorem block1566n195eq : catRows 12168 (row 18 26 26 P) 195 1566 = block1566n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 1566 block1566n97 block1663n98 block1566n97eq block1663n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1761n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1761)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1761n98eq : catRows 12168 (row 18 26 26 P) 98 1761 = block1761n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1859n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1859)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1859n98eq : catRows 12168 (row 18 26 26 P) 98 1859 = block1859n98 := by decide +kernel
def block1761n196 := block1761n98 + (block1859n98 <<< 1192464)
theorem block1761n196eq : catRows 12168 (row 18 26 26 P) 196 1761 = block1761n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 1761 block1761n98 block1859n98 block1761n98eq block1859n98eq
def block1566n391 := block1566n195 + (block1761n196 <<< 2372760)
theorem block1566n391eq : catRows 12168 (row 18 26 26 P) 391 1566 = block1566n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 1566 block1566n195 block1761n196 block1566n195eq block1761n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1957n98 := eval% (catRows 12168 (row 18 26 26 P) 98 1957)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1957n98eq : catRows 12168 (row 18 26 26 P) 98 1957 = block1957n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2055n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2055)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2055n98eq : catRows 12168 (row 18 26 26 P) 98 2055 = block2055n98 := by decide +kernel
def block1957n196 := block1957n98 + (block2055n98 <<< 1192464)
theorem block1957n196eq : catRows 12168 (row 18 26 26 P) 196 1957 = block1957n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 1957 block1957n98 block2055n98 block1957n98eq block2055n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2153n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2153n98eq : catRows 12168 (row 18 26 26 P) 98 2153 = block2153n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2251n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2251)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2251n98eq : catRows 12168 (row 18 26 26 P) 98 2251 = block2251n98 := by decide +kernel
def block2153n196 := block2153n98 + (block2251n98 <<< 1192464)
theorem block2153n196eq : catRows 12168 (row 18 26 26 P) 196 2153 = block2153n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 2153 block2153n98 block2251n98 block2153n98eq block2251n98eq
def block1957n392 := block1957n196 + (block2153n196 <<< 2384928)
theorem block1957n392eq : catRows 12168 (row 18 26 26 P) 392 1957 = block1957n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 1957 block1957n196 block2153n196 block1957n196eq block2153n196eq
def block1566n783 := block1566n391 + (block1957n392 <<< 4757688)
theorem block1566n783eq : catRows 12168 (row 18 26 26 P) 783 1566 = block1566n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 1566 block1566n391 block1957n392 block1566n391eq block1957n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2349n97 := eval% (catRows 12168 (row 18 26 26 P) 97 2349)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2349n97eq : catRows 12168 (row 18 26 26 P) 97 2349 = block2349n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2446n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2446n98eq : catRows 12168 (row 18 26 26 P) 98 2446 = block2446n98 := by decide +kernel
def block2349n195 := block2349n97 + (block2446n98 <<< 1180296)
theorem block2349n195eq : catRows 12168 (row 18 26 26 P) 195 2349 = block2349n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 2349 block2349n97 block2446n98 block2349n97eq block2446n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2544n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2544)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2544n98eq : catRows 12168 (row 18 26 26 P) 98 2544 = block2544n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2642n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2642)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2642n98eq : catRows 12168 (row 18 26 26 P) 98 2642 = block2642n98 := by decide +kernel
def block2544n196 := block2544n98 + (block2642n98 <<< 1192464)
theorem block2544n196eq : catRows 12168 (row 18 26 26 P) 196 2544 = block2544n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 2544 block2544n98 block2642n98 block2544n98eq block2642n98eq
def block2349n391 := block2349n195 + (block2544n196 <<< 2372760)
theorem block2349n391eq : catRows 12168 (row 18 26 26 P) 391 2349 = block2349n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 2349 block2349n195 block2544n196 block2349n195eq block2544n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2740n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2740n98eq : catRows 12168 (row 18 26 26 P) 98 2740 = block2740n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2838n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2838)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2838n98eq : catRows 12168 (row 18 26 26 P) 98 2838 = block2838n98 := by decide +kernel
def block2740n196 := block2740n98 + (block2838n98 <<< 1192464)
theorem block2740n196eq : catRows 12168 (row 18 26 26 P) 196 2740 = block2740n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 2740 block2740n98 block2838n98 block2740n98eq block2838n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2936n98 := eval% (catRows 12168 (row 18 26 26 P) 98 2936)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2936n98eq : catRows 12168 (row 18 26 26 P) 98 2936 = block2936n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3034n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3034)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3034n98eq : catRows 12168 (row 18 26 26 P) 98 3034 = block3034n98 := by decide +kernel
def block2936n196 := block2936n98 + (block3034n98 <<< 1192464)
theorem block2936n196eq : catRows 12168 (row 18 26 26 P) 196 2936 = block2936n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 2936 block2936n98 block3034n98 block2936n98eq block3034n98eq
def block2740n392 := block2740n196 + (block2936n196 <<< 2384928)
theorem block2740n392eq : catRows 12168 (row 18 26 26 P) 392 2740 = block2740n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 2740 block2740n196 block2936n196 block2740n196eq block2936n196eq
def block2349n783 := block2349n391 + (block2740n392 <<< 4757688)
theorem block2349n783eq : catRows 12168 (row 18 26 26 P) 783 2349 = block2349n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 2349 block2349n391 block2740n392 block2349n391eq block2740n392eq
def block1566n1566 := block1566n783 + (block2349n783 <<< 9527544)
theorem block1566n1566eq : catRows 12168 (row 18 26 26 P) 1566 1566 = block1566n1566 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 783 1566 block1566n783 block2349n783 block1566n783eq block2349n783eq
def block0n3132 := block0n1566 + (block1566n1566 <<< 19055088)
theorem block0n3132eq : catRows 12168 (row 18 26 26 P) 3132 0 = block0n3132 :=
  PivotSteps.join 12168 (row 18 26 26 P) 1566 1566 0 block0n1566 block1566n1566 block0n1566eq block1566n1566eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3132n97 := eval% (catRows 12168 (row 18 26 26 P) 97 3132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3132n97eq : catRows 12168 (row 18 26 26 P) 97 3132 = block3132n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3229n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3229)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3229n98eq : catRows 12168 (row 18 26 26 P) 98 3229 = block3229n98 := by decide +kernel
def block3132n195 := block3132n97 + (block3229n98 <<< 1180296)
theorem block3132n195eq : catRows 12168 (row 18 26 26 P) 195 3132 = block3132n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 3132 block3132n97 block3229n98 block3132n97eq block3229n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3327n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3327n98eq : catRows 12168 (row 18 26 26 P) 98 3327 = block3327n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3425n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3425n98eq : catRows 12168 (row 18 26 26 P) 98 3425 = block3425n98 := by decide +kernel
def block3327n196 := block3327n98 + (block3425n98 <<< 1192464)
theorem block3327n196eq : catRows 12168 (row 18 26 26 P) 196 3327 = block3327n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 3327 block3327n98 block3425n98 block3327n98eq block3425n98eq
def block3132n391 := block3132n195 + (block3327n196 <<< 2372760)
theorem block3132n391eq : catRows 12168 (row 18 26 26 P) 391 3132 = block3132n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 3132 block3132n195 block3327n196 block3132n195eq block3327n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3523n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3523)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3523n98eq : catRows 12168 (row 18 26 26 P) 98 3523 = block3523n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3621n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3621n98eq : catRows 12168 (row 18 26 26 P) 98 3621 = block3621n98 := by decide +kernel
def block3523n196 := block3523n98 + (block3621n98 <<< 1192464)
theorem block3523n196eq : catRows 12168 (row 18 26 26 P) 196 3523 = block3523n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 3523 block3523n98 block3621n98 block3523n98eq block3621n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3719n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3719n98eq : catRows 12168 (row 18 26 26 P) 98 3719 = block3719n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3817n98 := eval% (catRows 12168 (row 18 26 26 P) 98 3817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3817n98eq : catRows 12168 (row 18 26 26 P) 98 3817 = block3817n98 := by decide +kernel
def block3719n196 := block3719n98 + (block3817n98 <<< 1192464)
theorem block3719n196eq : catRows 12168 (row 18 26 26 P) 196 3719 = block3719n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 3719 block3719n98 block3817n98 block3719n98eq block3817n98eq
def block3523n392 := block3523n196 + (block3719n196 <<< 2384928)
theorem block3523n392eq : catRows 12168 (row 18 26 26 P) 392 3523 = block3523n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 3523 block3523n196 block3719n196 block3523n196eq block3719n196eq
def block3132n783 := block3132n391 + (block3523n392 <<< 4757688)
theorem block3132n783eq : catRows 12168 (row 18 26 26 P) 783 3132 = block3132n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 3132 block3132n391 block3523n392 block3132n391eq block3523n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3915n97 := eval% (catRows 12168 (row 18 26 26 P) 97 3915)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3915n97eq : catRows 12168 (row 18 26 26 P) 97 3915 = block3915n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4012n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4012)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4012n98eq : catRows 12168 (row 18 26 26 P) 98 4012 = block4012n98 := by decide +kernel
def block3915n195 := block3915n97 + (block4012n98 <<< 1180296)
theorem block3915n195eq : catRows 12168 (row 18 26 26 P) 195 3915 = block3915n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 3915 block3915n97 block4012n98 block3915n97eq block4012n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4110n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4110)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4110n98eq : catRows 12168 (row 18 26 26 P) 98 4110 = block4110n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4208n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4208)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4208n98eq : catRows 12168 (row 18 26 26 P) 98 4208 = block4208n98 := by decide +kernel
def block4110n196 := block4110n98 + (block4208n98 <<< 1192464)
theorem block4110n196eq : catRows 12168 (row 18 26 26 P) 196 4110 = block4110n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 4110 block4110n98 block4208n98 block4110n98eq block4208n98eq
def block3915n391 := block3915n195 + (block4110n196 <<< 2372760)
theorem block3915n391eq : catRows 12168 (row 18 26 26 P) 391 3915 = block3915n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 3915 block3915n195 block4110n196 block3915n195eq block4110n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4306n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4306)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4306n98eq : catRows 12168 (row 18 26 26 P) 98 4306 = block4306n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4404n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4404)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4404n98eq : catRows 12168 (row 18 26 26 P) 98 4404 = block4404n98 := by decide +kernel
def block4306n196 := block4306n98 + (block4404n98 <<< 1192464)
theorem block4306n196eq : catRows 12168 (row 18 26 26 P) 196 4306 = block4306n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 4306 block4306n98 block4404n98 block4306n98eq block4404n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4502n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4502)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4502n98eq : catRows 12168 (row 18 26 26 P) 98 4502 = block4502n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4600n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4600)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4600n98eq : catRows 12168 (row 18 26 26 P) 98 4600 = block4600n98 := by decide +kernel
def block4502n196 := block4502n98 + (block4600n98 <<< 1192464)
theorem block4502n196eq : catRows 12168 (row 18 26 26 P) 196 4502 = block4502n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 4502 block4502n98 block4600n98 block4502n98eq block4600n98eq
def block4306n392 := block4306n196 + (block4502n196 <<< 2384928)
theorem block4306n392eq : catRows 12168 (row 18 26 26 P) 392 4306 = block4306n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 4306 block4306n196 block4502n196 block4306n196eq block4502n196eq
def block3915n783 := block3915n391 + (block4306n392 <<< 4757688)
theorem block3915n783eq : catRows 12168 (row 18 26 26 P) 783 3915 = block3915n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 3915 block3915n391 block4306n392 block3915n391eq block4306n392eq
def block3132n1566 := block3132n783 + (block3915n783 <<< 9527544)
theorem block3132n1566eq : catRows 12168 (row 18 26 26 P) 1566 3132 = block3132n1566 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 783 3132 block3132n783 block3915n783 block3132n783eq block3915n783eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4698n97 := eval% (catRows 12168 (row 18 26 26 P) 97 4698)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4698n97eq : catRows 12168 (row 18 26 26 P) 97 4698 = block4698n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4795n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4795n98eq : catRows 12168 (row 18 26 26 P) 98 4795 = block4795n98 := by decide +kernel
def block4698n195 := block4698n97 + (block4795n98 <<< 1180296)
theorem block4698n195eq : catRows 12168 (row 18 26 26 P) 195 4698 = block4698n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 4698 block4698n97 block4795n98 block4698n97eq block4795n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4893n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4893)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4893n98eq : catRows 12168 (row 18 26 26 P) 98 4893 = block4893n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4991n98 := eval% (catRows 12168 (row 18 26 26 P) 98 4991)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4991n98eq : catRows 12168 (row 18 26 26 P) 98 4991 = block4991n98 := by decide +kernel
def block4893n196 := block4893n98 + (block4991n98 <<< 1192464)
theorem block4893n196eq : catRows 12168 (row 18 26 26 P) 196 4893 = block4893n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 4893 block4893n98 block4991n98 block4893n98eq block4991n98eq
def block4698n391 := block4698n195 + (block4893n196 <<< 2372760)
theorem block4698n391eq : catRows 12168 (row 18 26 26 P) 391 4698 = block4698n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 4698 block4698n195 block4893n196 block4698n195eq block4893n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5089n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5089)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5089n98eq : catRows 12168 (row 18 26 26 P) 98 5089 = block5089n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5187n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5187)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5187n98eq : catRows 12168 (row 18 26 26 P) 98 5187 = block5187n98 := by decide +kernel
def block5089n196 := block5089n98 + (block5187n98 <<< 1192464)
theorem block5089n196eq : catRows 12168 (row 18 26 26 P) 196 5089 = block5089n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 5089 block5089n98 block5187n98 block5089n98eq block5187n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5285n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5285)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5285n98eq : catRows 12168 (row 18 26 26 P) 98 5285 = block5285n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5383n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5383)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5383n98eq : catRows 12168 (row 18 26 26 P) 98 5383 = block5383n98 := by decide +kernel
def block5285n196 := block5285n98 + (block5383n98 <<< 1192464)
theorem block5285n196eq : catRows 12168 (row 18 26 26 P) 196 5285 = block5285n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 5285 block5285n98 block5383n98 block5285n98eq block5383n98eq
def block5089n392 := block5089n196 + (block5285n196 <<< 2384928)
theorem block5089n392eq : catRows 12168 (row 18 26 26 P) 392 5089 = block5089n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 5089 block5089n196 block5285n196 block5089n196eq block5285n196eq
def block4698n783 := block4698n391 + (block5089n392 <<< 4757688)
theorem block4698n783eq : catRows 12168 (row 18 26 26 P) 783 4698 = block4698n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 4698 block4698n391 block5089n392 block4698n391eq block5089n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5481n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5481n98eq : catRows 12168 (row 18 26 26 P) 98 5481 = block5481n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5579n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5579)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5579n98eq : catRows 12168 (row 18 26 26 P) 98 5579 = block5579n98 := by decide +kernel
def block5481n196 := block5481n98 + (block5579n98 <<< 1192464)
theorem block5481n196eq : catRows 12168 (row 18 26 26 P) 196 5481 = block5481n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 5481 block5481n98 block5579n98 block5481n98eq block5579n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5677n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5677)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5677n98eq : catRows 12168 (row 18 26 26 P) 98 5677 = block5677n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5775n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5775)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5775n98eq : catRows 12168 (row 18 26 26 P) 98 5775 = block5775n98 := by decide +kernel
def block5677n196 := block5677n98 + (block5775n98 <<< 1192464)
theorem block5677n196eq : catRows 12168 (row 18 26 26 P) 196 5677 = block5677n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 5677 block5677n98 block5775n98 block5677n98eq block5775n98eq
def block5481n392 := block5481n196 + (block5677n196 <<< 2384928)
theorem block5481n392eq : catRows 12168 (row 18 26 26 P) 392 5481 = block5481n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 5481 block5481n196 block5677n196 block5481n196eq block5677n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5873n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5873)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5873n98eq : catRows 12168 (row 18 26 26 P) 98 5873 = block5873n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5971n98 := eval% (catRows 12168 (row 18 26 26 P) 98 5971)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5971n98eq : catRows 12168 (row 18 26 26 P) 98 5971 = block5971n98 := by decide +kernel
def block5873n196 := block5873n98 + (block5971n98 <<< 1192464)
theorem block5873n196eq : catRows 12168 (row 18 26 26 P) 196 5873 = block5873n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 5873 block5873n98 block5971n98 block5873n98eq block5971n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6069n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6069)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6069n98eq : catRows 12168 (row 18 26 26 P) 98 6069 = block6069n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6167n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6167)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6167n98eq : catRows 12168 (row 18 26 26 P) 98 6167 = block6167n98 := by decide +kernel
def block6069n196 := block6069n98 + (block6167n98 <<< 1192464)
theorem block6069n196eq : catRows 12168 (row 18 26 26 P) 196 6069 = block6069n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 6069 block6069n98 block6167n98 block6069n98eq block6167n98eq
def block5873n392 := block5873n196 + (block6069n196 <<< 2384928)
theorem block5873n392eq : catRows 12168 (row 18 26 26 P) 392 5873 = block5873n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 5873 block5873n196 block6069n196 block5873n196eq block6069n196eq
def block5481n784 := block5481n392 + (block5873n392 <<< 4769856)
theorem block5481n784eq : catRows 12168 (row 18 26 26 P) 784 5481 = block5481n784 :=
  PivotSteps.join 12168 (row 18 26 26 P) 392 392 5481 block5481n392 block5873n392 block5481n392eq block5873n392eq
def block4698n1567 := block4698n783 + (block5481n784 <<< 9527544)
theorem block4698n1567eq : catRows 12168 (row 18 26 26 P) 1567 4698 = block4698n1567 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 784 4698 block4698n783 block5481n784 block4698n783eq block5481n784eq
def block3132n3133 := block3132n1566 + (block4698n1567 <<< 19055088)
theorem block3132n3133eq : catRows 12168 (row 18 26 26 P) 3133 3132 = block3132n3133 :=
  PivotSteps.join 12168 (row 18 26 26 P) 1566 1567 3132 block3132n1566 block4698n1567 block3132n1566eq block4698n1567eq
def block0n6265 := block0n3132 + (block3132n3133 <<< 38110176)
theorem block0n6265eq : catRows 12168 (row 18 26 26 P) 6265 0 = block0n6265 :=
  PivotSteps.join 12168 (row 18 26 26 P) 3132 3133 0 block0n3132 block3132n3133 block0n3132eq block3132n3133eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6265n97 := eval% (catRows 12168 (row 18 26 26 P) 97 6265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6265n97eq : catRows 12168 (row 18 26 26 P) 97 6265 = block6265n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6362n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6362)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6362n98eq : catRows 12168 (row 18 26 26 P) 98 6362 = block6362n98 := by decide +kernel
def block6265n195 := block6265n97 + (block6362n98 <<< 1180296)
theorem block6265n195eq : catRows 12168 (row 18 26 26 P) 195 6265 = block6265n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 6265 block6265n97 block6362n98 block6265n97eq block6362n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6460n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6460)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6460n98eq : catRows 12168 (row 18 26 26 P) 98 6460 = block6460n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6558n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6558)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6558n98eq : catRows 12168 (row 18 26 26 P) 98 6558 = block6558n98 := by decide +kernel
def block6460n196 := block6460n98 + (block6558n98 <<< 1192464)
theorem block6460n196eq : catRows 12168 (row 18 26 26 P) 196 6460 = block6460n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 6460 block6460n98 block6558n98 block6460n98eq block6558n98eq
def block6265n391 := block6265n195 + (block6460n196 <<< 2372760)
theorem block6265n391eq : catRows 12168 (row 18 26 26 P) 391 6265 = block6265n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 6265 block6265n195 block6460n196 block6265n195eq block6460n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6656n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6656n98eq : catRows 12168 (row 18 26 26 P) 98 6656 = block6656n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6754n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6754)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6754n98eq : catRows 12168 (row 18 26 26 P) 98 6754 = block6754n98 := by decide +kernel
def block6656n196 := block6656n98 + (block6754n98 <<< 1192464)
theorem block6656n196eq : catRows 12168 (row 18 26 26 P) 196 6656 = block6656n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 6656 block6656n98 block6754n98 block6656n98eq block6754n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6852n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6852)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6852n98eq : catRows 12168 (row 18 26 26 P) 98 6852 = block6852n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6950n98 := eval% (catRows 12168 (row 18 26 26 P) 98 6950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6950n98eq : catRows 12168 (row 18 26 26 P) 98 6950 = block6950n98 := by decide +kernel
def block6852n196 := block6852n98 + (block6950n98 <<< 1192464)
theorem block6852n196eq : catRows 12168 (row 18 26 26 P) 196 6852 = block6852n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 6852 block6852n98 block6950n98 block6852n98eq block6950n98eq
def block6656n392 := block6656n196 + (block6852n196 <<< 2384928)
theorem block6656n392eq : catRows 12168 (row 18 26 26 P) 392 6656 = block6656n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 6656 block6656n196 block6852n196 block6656n196eq block6852n196eq
def block6265n783 := block6265n391 + (block6656n392 <<< 4757688)
theorem block6265n783eq : catRows 12168 (row 18 26 26 P) 783 6265 = block6265n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 6265 block6265n391 block6656n392 block6265n391eq block6656n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7048n97 := eval% (catRows 12168 (row 18 26 26 P) 97 7048)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7048n97eq : catRows 12168 (row 18 26 26 P) 97 7048 = block7048n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7145n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7145)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7145n98eq : catRows 12168 (row 18 26 26 P) 98 7145 = block7145n98 := by decide +kernel
def block7048n195 := block7048n97 + (block7145n98 <<< 1180296)
theorem block7048n195eq : catRows 12168 (row 18 26 26 P) 195 7048 = block7048n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 7048 block7048n97 block7145n98 block7048n97eq block7145n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7243n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7243)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7243n98eq : catRows 12168 (row 18 26 26 P) 98 7243 = block7243n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7341n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7341)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7341n98eq : catRows 12168 (row 18 26 26 P) 98 7341 = block7341n98 := by decide +kernel
def block7243n196 := block7243n98 + (block7341n98 <<< 1192464)
theorem block7243n196eq : catRows 12168 (row 18 26 26 P) 196 7243 = block7243n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 7243 block7243n98 block7341n98 block7243n98eq block7341n98eq
def block7048n391 := block7048n195 + (block7243n196 <<< 2372760)
theorem block7048n391eq : catRows 12168 (row 18 26 26 P) 391 7048 = block7048n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 7048 block7048n195 block7243n196 block7048n195eq block7243n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7439n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7439)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7439n98eq : catRows 12168 (row 18 26 26 P) 98 7439 = block7439n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7537n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7537n98eq : catRows 12168 (row 18 26 26 P) 98 7537 = block7537n98 := by decide +kernel
def block7439n196 := block7439n98 + (block7537n98 <<< 1192464)
theorem block7439n196eq : catRows 12168 (row 18 26 26 P) 196 7439 = block7439n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 7439 block7439n98 block7537n98 block7439n98eq block7537n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7635n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7635)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7635n98eq : catRows 12168 (row 18 26 26 P) 98 7635 = block7635n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7733n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7733)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7733n98eq : catRows 12168 (row 18 26 26 P) 98 7733 = block7733n98 := by decide +kernel
def block7635n196 := block7635n98 + (block7733n98 <<< 1192464)
theorem block7635n196eq : catRows 12168 (row 18 26 26 P) 196 7635 = block7635n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 7635 block7635n98 block7733n98 block7635n98eq block7733n98eq
def block7439n392 := block7439n196 + (block7635n196 <<< 2384928)
theorem block7439n392eq : catRows 12168 (row 18 26 26 P) 392 7439 = block7439n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 7439 block7439n196 block7635n196 block7439n196eq block7635n196eq
def block7048n783 := block7048n391 + (block7439n392 <<< 4757688)
theorem block7048n783eq : catRows 12168 (row 18 26 26 P) 783 7048 = block7048n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 7048 block7048n391 block7439n392 block7048n391eq block7439n392eq
def block6265n1566 := block6265n783 + (block7048n783 <<< 9527544)
theorem block6265n1566eq : catRows 12168 (row 18 26 26 P) 1566 6265 = block6265n1566 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 783 6265 block6265n783 block7048n783 block6265n783eq block7048n783eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7831n97 := eval% (catRows 12168 (row 18 26 26 P) 97 7831)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7831n97eq : catRows 12168 (row 18 26 26 P) 97 7831 = block7831n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7928n98 := eval% (catRows 12168 (row 18 26 26 P) 98 7928)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7928n98eq : catRows 12168 (row 18 26 26 P) 98 7928 = block7928n98 := by decide +kernel
def block7831n195 := block7831n97 + (block7928n98 <<< 1180296)
theorem block7831n195eq : catRows 12168 (row 18 26 26 P) 195 7831 = block7831n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 7831 block7831n97 block7928n98 block7831n97eq block7928n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8026n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8026)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8026n98eq : catRows 12168 (row 18 26 26 P) 98 8026 = block8026n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8124n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8124)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8124n98eq : catRows 12168 (row 18 26 26 P) 98 8124 = block8124n98 := by decide +kernel
def block8026n196 := block8026n98 + (block8124n98 <<< 1192464)
theorem block8026n196eq : catRows 12168 (row 18 26 26 P) 196 8026 = block8026n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 8026 block8026n98 block8124n98 block8026n98eq block8124n98eq
def block7831n391 := block7831n195 + (block8026n196 <<< 2372760)
theorem block7831n391eq : catRows 12168 (row 18 26 26 P) 391 7831 = block7831n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 7831 block7831n195 block8026n196 block7831n195eq block8026n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8222n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8222n98eq : catRows 12168 (row 18 26 26 P) 98 8222 = block8222n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8320n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8320)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8320n98eq : catRows 12168 (row 18 26 26 P) 98 8320 = block8320n98 := by decide +kernel
def block8222n196 := block8222n98 + (block8320n98 <<< 1192464)
theorem block8222n196eq : catRows 12168 (row 18 26 26 P) 196 8222 = block8222n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 8222 block8222n98 block8320n98 block8222n98eq block8320n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8418n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8418n98eq : catRows 12168 (row 18 26 26 P) 98 8418 = block8418n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8516n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8516)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8516n98eq : catRows 12168 (row 18 26 26 P) 98 8516 = block8516n98 := by decide +kernel
def block8418n196 := block8418n98 + (block8516n98 <<< 1192464)
theorem block8418n196eq : catRows 12168 (row 18 26 26 P) 196 8418 = block8418n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 8418 block8418n98 block8516n98 block8418n98eq block8516n98eq
def block8222n392 := block8222n196 + (block8418n196 <<< 2384928)
theorem block8222n392eq : catRows 12168 (row 18 26 26 P) 392 8222 = block8222n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 8222 block8222n196 block8418n196 block8222n196eq block8418n196eq
def block7831n783 := block7831n391 + (block8222n392 <<< 4757688)
theorem block7831n783eq : catRows 12168 (row 18 26 26 P) 783 7831 = block7831n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 7831 block7831n391 block8222n392 block7831n391eq block8222n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8614n97 := eval% (catRows 12168 (row 18 26 26 P) 97 8614)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8614n97eq : catRows 12168 (row 18 26 26 P) 97 8614 = block8614n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8711n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8711)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8711n98eq : catRows 12168 (row 18 26 26 P) 98 8711 = block8711n98 := by decide +kernel
def block8614n195 := block8614n97 + (block8711n98 <<< 1180296)
theorem block8614n195eq : catRows 12168 (row 18 26 26 P) 195 8614 = block8614n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 8614 block8614n97 block8711n98 block8614n97eq block8711n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8809n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8809)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8809n98eq : catRows 12168 (row 18 26 26 P) 98 8809 = block8809n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8907n98 := eval% (catRows 12168 (row 18 26 26 P) 98 8907)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8907n98eq : catRows 12168 (row 18 26 26 P) 98 8907 = block8907n98 := by decide +kernel
def block8809n196 := block8809n98 + (block8907n98 <<< 1192464)
theorem block8809n196eq : catRows 12168 (row 18 26 26 P) 196 8809 = block8809n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 8809 block8809n98 block8907n98 block8809n98eq block8907n98eq
def block8614n391 := block8614n195 + (block8809n196 <<< 2372760)
theorem block8614n391eq : catRows 12168 (row 18 26 26 P) 391 8614 = block8614n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 8614 block8614n195 block8809n196 block8614n195eq block8809n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9005n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9005)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9005n98eq : catRows 12168 (row 18 26 26 P) 98 9005 = block9005n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9103n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9103n98eq : catRows 12168 (row 18 26 26 P) 98 9103 = block9103n98 := by decide +kernel
def block9005n196 := block9005n98 + (block9103n98 <<< 1192464)
theorem block9005n196eq : catRows 12168 (row 18 26 26 P) 196 9005 = block9005n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 9005 block9005n98 block9103n98 block9005n98eq block9103n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9201n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9201)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9201n98eq : catRows 12168 (row 18 26 26 P) 98 9201 = block9201n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9299n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9299)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9299n98eq : catRows 12168 (row 18 26 26 P) 98 9299 = block9299n98 := by decide +kernel
def block9201n196 := block9201n98 + (block9299n98 <<< 1192464)
theorem block9201n196eq : catRows 12168 (row 18 26 26 P) 196 9201 = block9201n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 9201 block9201n98 block9299n98 block9201n98eq block9299n98eq
def block9005n392 := block9005n196 + (block9201n196 <<< 2384928)
theorem block9005n392eq : catRows 12168 (row 18 26 26 P) 392 9005 = block9005n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 9005 block9005n196 block9201n196 block9005n196eq block9201n196eq
def block8614n783 := block8614n391 + (block9005n392 <<< 4757688)
theorem block8614n783eq : catRows 12168 (row 18 26 26 P) 783 8614 = block8614n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 8614 block8614n391 block9005n392 block8614n391eq block9005n392eq
def block7831n1566 := block7831n783 + (block8614n783 <<< 9527544)
theorem block7831n1566eq : catRows 12168 (row 18 26 26 P) 1566 7831 = block7831n1566 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 783 7831 block7831n783 block8614n783 block7831n783eq block8614n783eq
def block6265n3132 := block6265n1566 + (block7831n1566 <<< 19055088)
theorem block6265n3132eq : catRows 12168 (row 18 26 26 P) 3132 6265 = block6265n3132 :=
  PivotSteps.join 12168 (row 18 26 26 P) 1566 1566 6265 block6265n1566 block7831n1566 block6265n1566eq block7831n1566eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9397n97 := eval% (catRows 12168 (row 18 26 26 P) 97 9397)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9397n97eq : catRows 12168 (row 18 26 26 P) 97 9397 = block9397n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9494n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9494)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9494n98eq : catRows 12168 (row 18 26 26 P) 98 9494 = block9494n98 := by decide +kernel
def block9397n195 := block9397n97 + (block9494n98 <<< 1180296)
theorem block9397n195eq : catRows 12168 (row 18 26 26 P) 195 9397 = block9397n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 9397 block9397n97 block9494n98 block9397n97eq block9494n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9592n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9592n98eq : catRows 12168 (row 18 26 26 P) 98 9592 = block9592n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9690n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9690)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9690n98eq : catRows 12168 (row 18 26 26 P) 98 9690 = block9690n98 := by decide +kernel
def block9592n196 := block9592n98 + (block9690n98 <<< 1192464)
theorem block9592n196eq : catRows 12168 (row 18 26 26 P) 196 9592 = block9592n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 9592 block9592n98 block9690n98 block9592n98eq block9690n98eq
def block9397n391 := block9397n195 + (block9592n196 <<< 2372760)
theorem block9397n391eq : catRows 12168 (row 18 26 26 P) 391 9397 = block9397n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 9397 block9397n195 block9592n196 block9397n195eq block9592n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9788n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9788)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9788n98eq : catRows 12168 (row 18 26 26 P) 98 9788 = block9788n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9886n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9886)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9886n98eq : catRows 12168 (row 18 26 26 P) 98 9886 = block9886n98 := by decide +kernel
def block9788n196 := block9788n98 + (block9886n98 <<< 1192464)
theorem block9788n196eq : catRows 12168 (row 18 26 26 P) 196 9788 = block9788n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 9788 block9788n98 block9886n98 block9788n98eq block9886n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9984n98 := eval% (catRows 12168 (row 18 26 26 P) 98 9984)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9984n98eq : catRows 12168 (row 18 26 26 P) 98 9984 = block9984n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10082n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10082)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10082n98eq : catRows 12168 (row 18 26 26 P) 98 10082 = block10082n98 := by decide +kernel
def block9984n196 := block9984n98 + (block10082n98 <<< 1192464)
theorem block9984n196eq : catRows 12168 (row 18 26 26 P) 196 9984 = block9984n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 9984 block9984n98 block10082n98 block9984n98eq block10082n98eq
def block9788n392 := block9788n196 + (block9984n196 <<< 2384928)
theorem block9788n392eq : catRows 12168 (row 18 26 26 P) 392 9788 = block9788n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 9788 block9788n196 block9984n196 block9788n196eq block9984n196eq
def block9397n783 := block9397n391 + (block9788n392 <<< 4757688)
theorem block9397n783eq : catRows 12168 (row 18 26 26 P) 783 9397 = block9397n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 9397 block9397n391 block9788n392 block9397n391eq block9788n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10180n97 := eval% (catRows 12168 (row 18 26 26 P) 97 10180)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10180n97eq : catRows 12168 (row 18 26 26 P) 97 10180 = block10180n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10277n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10277)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10277n98eq : catRows 12168 (row 18 26 26 P) 98 10277 = block10277n98 := by decide +kernel
def block10180n195 := block10180n97 + (block10277n98 <<< 1180296)
theorem block10180n195eq : catRows 12168 (row 18 26 26 P) 195 10180 = block10180n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 10180 block10180n97 block10277n98 block10180n97eq block10277n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10375n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10375)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10375n98eq : catRows 12168 (row 18 26 26 P) 98 10375 = block10375n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10473n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10473)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10473n98eq : catRows 12168 (row 18 26 26 P) 98 10473 = block10473n98 := by decide +kernel
def block10375n196 := block10375n98 + (block10473n98 <<< 1192464)
theorem block10375n196eq : catRows 12168 (row 18 26 26 P) 196 10375 = block10375n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 10375 block10375n98 block10473n98 block10375n98eq block10473n98eq
def block10180n391 := block10180n195 + (block10375n196 <<< 2372760)
theorem block10180n391eq : catRows 12168 (row 18 26 26 P) 391 10180 = block10180n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 10180 block10180n195 block10375n196 block10180n195eq block10375n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10571n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10571)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10571n98eq : catRows 12168 (row 18 26 26 P) 98 10571 = block10571n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10669n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10669)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10669n98eq : catRows 12168 (row 18 26 26 P) 98 10669 = block10669n98 := by decide +kernel
def block10571n196 := block10571n98 + (block10669n98 <<< 1192464)
theorem block10571n196eq : catRows 12168 (row 18 26 26 P) 196 10571 = block10571n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 10571 block10571n98 block10669n98 block10571n98eq block10669n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10767n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10767)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10767n98eq : catRows 12168 (row 18 26 26 P) 98 10767 = block10767n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10865n98 := eval% (catRows 12168 (row 18 26 26 P) 98 10865)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10865n98eq : catRows 12168 (row 18 26 26 P) 98 10865 = block10865n98 := by decide +kernel
def block10767n196 := block10767n98 + (block10865n98 <<< 1192464)
theorem block10767n196eq : catRows 12168 (row 18 26 26 P) 196 10767 = block10767n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 10767 block10767n98 block10865n98 block10767n98eq block10865n98eq
def block10571n392 := block10571n196 + (block10767n196 <<< 2384928)
theorem block10571n392eq : catRows 12168 (row 18 26 26 P) 392 10571 = block10571n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 10571 block10571n196 block10767n196 block10571n196eq block10767n196eq
def block10180n783 := block10180n391 + (block10571n392 <<< 4757688)
theorem block10180n783eq : catRows 12168 (row 18 26 26 P) 783 10180 = block10180n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 10180 block10180n391 block10571n392 block10180n391eq block10571n392eq
def block9397n1566 := block9397n783 + (block10180n783 <<< 9527544)
theorem block9397n1566eq : catRows 12168 (row 18 26 26 P) 1566 9397 = block9397n1566 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 783 9397 block9397n783 block10180n783 block9397n783eq block10180n783eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10963n97 := eval% (catRows 12168 (row 18 26 26 P) 97 10963)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10963n97eq : catRows 12168 (row 18 26 26 P) 97 10963 = block10963n97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11060n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11060)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11060n98eq : catRows 12168 (row 18 26 26 P) 98 11060 = block11060n98 := by decide +kernel
def block10963n195 := block10963n97 + (block11060n98 <<< 1180296)
theorem block10963n195eq : catRows 12168 (row 18 26 26 P) 195 10963 = block10963n195 :=
  PivotSteps.join 12168 (row 18 26 26 P) 97 98 10963 block10963n97 block11060n98 block10963n97eq block11060n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11158n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11158)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11158n98eq : catRows 12168 (row 18 26 26 P) 98 11158 = block11158n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11256n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11256n98eq : catRows 12168 (row 18 26 26 P) 98 11256 = block11256n98 := by decide +kernel
def block11158n196 := block11158n98 + (block11256n98 <<< 1192464)
theorem block11158n196eq : catRows 12168 (row 18 26 26 P) 196 11158 = block11158n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 11158 block11158n98 block11256n98 block11158n98eq block11256n98eq
def block10963n391 := block10963n195 + (block11158n196 <<< 2372760)
theorem block10963n391eq : catRows 12168 (row 18 26 26 P) 391 10963 = block10963n391 :=
  PivotSteps.join 12168 (row 18 26 26 P) 195 196 10963 block10963n195 block11158n196 block10963n195eq block11158n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11354n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11354)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11354n98eq : catRows 12168 (row 18 26 26 P) 98 11354 = block11354n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11452n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11452n98eq : catRows 12168 (row 18 26 26 P) 98 11452 = block11452n98 := by decide +kernel
def block11354n196 := block11354n98 + (block11452n98 <<< 1192464)
theorem block11354n196eq : catRows 12168 (row 18 26 26 P) 196 11354 = block11354n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 11354 block11354n98 block11452n98 block11354n98eq block11452n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11550n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11550)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11550n98eq : catRows 12168 (row 18 26 26 P) 98 11550 = block11550n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11648n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11648)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11648n98eq : catRows 12168 (row 18 26 26 P) 98 11648 = block11648n98 := by decide +kernel
def block11550n196 := block11550n98 + (block11648n98 <<< 1192464)
theorem block11550n196eq : catRows 12168 (row 18 26 26 P) 196 11550 = block11550n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 11550 block11550n98 block11648n98 block11550n98eq block11648n98eq
def block11354n392 := block11354n196 + (block11550n196 <<< 2384928)
theorem block11354n392eq : catRows 12168 (row 18 26 26 P) 392 11354 = block11354n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 11354 block11354n196 block11550n196 block11354n196eq block11550n196eq
def block10963n783 := block10963n391 + (block11354n392 <<< 4757688)
theorem block10963n783eq : catRows 12168 (row 18 26 26 P) 783 10963 = block10963n783 :=
  PivotSteps.join 12168 (row 18 26 26 P) 391 392 10963 block10963n391 block11354n392 block10963n391eq block11354n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11746n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11746)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11746n98eq : catRows 12168 (row 18 26 26 P) 98 11746 = block11746n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11844n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11844)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11844n98eq : catRows 12168 (row 18 26 26 P) 98 11844 = block11844n98 := by decide +kernel
def block11746n196 := block11746n98 + (block11844n98 <<< 1192464)
theorem block11746n196eq : catRows 12168 (row 18 26 26 P) 196 11746 = block11746n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 11746 block11746n98 block11844n98 block11746n98eq block11844n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11942n98 := eval% (catRows 12168 (row 18 26 26 P) 98 11942)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11942n98eq : catRows 12168 (row 18 26 26 P) 98 11942 = block11942n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12040n98 := eval% (catRows 12168 (row 18 26 26 P) 98 12040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12040n98eq : catRows 12168 (row 18 26 26 P) 98 12040 = block12040n98 := by decide +kernel
def block11942n196 := block11942n98 + (block12040n98 <<< 1192464)
theorem block11942n196eq : catRows 12168 (row 18 26 26 P) 196 11942 = block11942n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 11942 block11942n98 block12040n98 block11942n98eq block12040n98eq
def block11746n392 := block11746n196 + (block11942n196 <<< 2384928)
theorem block11746n392eq : catRows 12168 (row 18 26 26 P) 392 11746 = block11746n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 11746 block11746n196 block11942n196 block11746n196eq block11942n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12138n98 := eval% (catRows 12168 (row 18 26 26 P) 98 12138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12138n98eq : catRows 12168 (row 18 26 26 P) 98 12138 = block12138n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12236n98 := eval% (catRows 12168 (row 18 26 26 P) 98 12236)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12236n98eq : catRows 12168 (row 18 26 26 P) 98 12236 = block12236n98 := by decide +kernel
def block12138n196 := block12138n98 + (block12236n98 <<< 1192464)
theorem block12138n196eq : catRows 12168 (row 18 26 26 P) 196 12138 = block12138n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 12138 block12138n98 block12236n98 block12138n98eq block12236n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12334n98 := eval% (catRows 12168 (row 18 26 26 P) 98 12334)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12334n98eq : catRows 12168 (row 18 26 26 P) 98 12334 = block12334n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12432n98 := eval% (catRows 12168 (row 18 26 26 P) 98 12432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12432n98eq : catRows 12168 (row 18 26 26 P) 98 12432 = block12432n98 := by decide +kernel
def block12334n196 := block12334n98 + (block12432n98 <<< 1192464)
theorem block12334n196eq : catRows 12168 (row 18 26 26 P) 196 12334 = block12334n196 :=
  PivotSteps.join 12168 (row 18 26 26 P) 98 98 12334 block12334n98 block12432n98 block12334n98eq block12432n98eq
def block12138n392 := block12138n196 + (block12334n196 <<< 2384928)
theorem block12138n392eq : catRows 12168 (row 18 26 26 P) 392 12138 = block12138n392 :=
  PivotSteps.join 12168 (row 18 26 26 P) 196 196 12138 block12138n196 block12334n196 block12138n196eq block12334n196eq
def block11746n784 := block11746n392 + (block12138n392 <<< 4769856)
theorem block11746n784eq : catRows 12168 (row 18 26 26 P) 784 11746 = block11746n784 :=
  PivotSteps.join 12168 (row 18 26 26 P) 392 392 11746 block11746n392 block12138n392 block11746n392eq block12138n392eq
def block10963n1567 := block10963n783 + (block11746n784 <<< 9527544)
theorem block10963n1567eq : catRows 12168 (row 18 26 26 P) 1567 10963 = block10963n1567 :=
  PivotSteps.join 12168 (row 18 26 26 P) 783 784 10963 block10963n783 block11746n784 block10963n783eq block11746n784eq
def block9397n3133 := block9397n1566 + (block10963n1567 <<< 19055088)
theorem block9397n3133eq : catRows 12168 (row 18 26 26 P) 3133 9397 = block9397n3133 :=
  PivotSteps.join 12168 (row 18 26 26 P) 1566 1567 9397 block9397n1566 block10963n1567 block9397n1566eq block10963n1567eq
def block6265n6265 := block6265n3132 + (block9397n3133 <<< 38110176)
theorem block6265n6265eq : catRows 12168 (row 18 26 26 P) 6265 6265 = block6265n6265 :=
  PivotSteps.join 12168 (row 18 26 26 P) 3132 3133 6265 block6265n3132 block9397n3133 block6265n3132eq block9397n3133eq
def block0n12530 := block0n6265 + (block6265n6265 <<< 76232520)
theorem block0n12530eq : catRows 12168 (row 18 26 26 P) 12530 0 = block0n12530 :=
  PivotSteps.join 12168 (row 18 26 26 P) 6265 6265 0 block0n6265 block6265n6265 block0n6265eq block6265n6265eq
def initialWord := block0n12530
theorem initialEq : catRows 12168 (row 18 26 26 P) 12530 0 = initialWord := block0n12530eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 12168 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 12168 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 12168 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 12168 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 12168 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 12168 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 12168 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 12168 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 12168 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 12168 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 12168 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 12168 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 12168 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 12168 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 12168 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 12168 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 12168 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 12168 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 12168 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 12168 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 12168 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 12168 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 12168 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 12168 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 12168 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 12168 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 12168 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 12168 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 12168 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 12168 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 12168 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 12168 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 12168 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 12168 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 12168 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 12168 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 12168 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 12168 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 12168 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 12168 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 12168 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 12168 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 12168 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 12168 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 12168 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 12168 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 12168 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 12168 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 12168 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 12168 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 12168 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 12168 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 12168 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 12168 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 12168 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 12168 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 12168 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 12168 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 12168 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 12168 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 12168 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 12168 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 12168 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 12168 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 12168 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 12168 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 12168 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 12168 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 12168 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 12168 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 12168 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 12168 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 12168 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 12168 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 12168 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 12168 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 12168 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 12168 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 12168 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 12168 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 12168 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 12168 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 12168 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 12168 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 12168 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 12168 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 12168 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 12168 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 12168 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 12168 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 12168 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 12168 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 12168 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 12168 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 12168 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 12168 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 12168 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 12168 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 12168 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 12168 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 12168 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 12168 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 12168 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 12168 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 12168 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 12168 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 12168 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 12168 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 12168 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 12168 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 12168 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 12168 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 12168 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 12168 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 12168 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 12168 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 12168 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 12168 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 12168 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 12168 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 12168 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 12168 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 12168 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 12168 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 12168 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 12168 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 12168 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 12168 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 12168 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 12168 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 12168 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 12168 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 12168 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 12168 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 12168 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 12168 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 12168 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 12168 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 12168 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 12168 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 12168 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 12168 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 12168 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 12168 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 12168 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 12168 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 12168 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 12168 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 12168 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 12168 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 12168 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 12168 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 12168 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 12168 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 12168 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 12168 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 12168 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 12168 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 12168 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 12168 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 12168 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 12168 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 12168 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 12168 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 12168 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 12168 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 12168 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 12168 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 12168 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 12168 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 12168 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 12168 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 12168 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 12168 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 12168 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 12168 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 12168 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 12168 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 12168 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 12168 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 12168 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 12168 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 12168 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 12168 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 12168 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 12168 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 12168 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 12168 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 12168 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 12168 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 12168 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 12168 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 12168 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 12168 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 12168 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 12168 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 12168 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 12168 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 12168 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 12168 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 12168 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 12168 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 12168 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 12168 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 12168 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 12168 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 12168 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 12168 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 12168 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 12168 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 12168 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 12168 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 12168 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 12168 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 12168 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 12168 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 12168 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 12168 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 12168 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 12168 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 12168 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 12168 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 12168 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 12168 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 12168 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 12168 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 12168 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 12168 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 12168 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 12168 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 12168 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 12168 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 12168 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 12168 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 12168 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 12168 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 12168 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 12168 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 12168 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 12168 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 12168 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 12168 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 12168 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 12168 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 12168 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 12168 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 12168 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 12168 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 12168 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 12168 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 12168 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 12168 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 12168 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 12168 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 12168 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 12168 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 12168 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 12168 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 12168 mask 12 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 12168 mask 12 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 12168 mask 12 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 12168 mask 12 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 12168 mask 12 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 12168 mask 12 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 12168 mask 12 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 12168 mask 12 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 12168 mask 12 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 12168 mask 12 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 12168 mask 12 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 12168 mask 12 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 12168 mask 12 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 12168 mask 12 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 12168 mask 12 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 12168 mask 12 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 12168 mask 12 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 12168 mask 12 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 12168 mask 12 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 12168 mask 12 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 12168 mask 12 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 12168 mask 12 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 12168 mask 12 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 12168 mask 12 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 12168 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 12168 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 12168 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 12168 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 12168 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 12168 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 12168 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 12168 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 12168 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 12168 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 12168 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 12168 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 12168 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 12168 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 12168 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 12168 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 12168 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 12168 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 12168 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 12168 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 12168 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 12168 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 12168 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 12168 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 12168 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 12168 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 12168 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 12168 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 12168 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 12168 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 12168 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 12168 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 12168 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 12168 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 12168 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 12168 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 12168 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 12168 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 12168 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 12168 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 12168 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 12168 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 12168 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 12168 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 12168 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 12168 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 12168 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 12168 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 12168 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 12168 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 12168 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 12168 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 12168 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 12168 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 12168 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 12168 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 12168 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 12168 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 12168 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 12168 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 12168 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 12168 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 12168 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 12168 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 12168 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 12168 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 12168 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 12168 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 12168 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 12168 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 12168 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 12168 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 12168 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 12168 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 12168 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 12168 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 12168 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 12168 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 12168 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 12168 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 12168 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 12168 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 12168 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 12168 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 12168 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 12168 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 12168 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 12168 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 12168 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 12168 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 12168 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 12168 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 12168 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 12168 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 12168 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 12168 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 12168 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 12168 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 12168 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 12168 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 12168 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 12168 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 12168 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 12168 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 12168 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 12168 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 12168 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 12168 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 12168 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 12168 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 12168 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 12168 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 12168 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 12168 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 12168 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 12168 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 12168 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 12168 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 12168 mask 13 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 12168 mask 13 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 12168 mask 13 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 12168 mask 13 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 12168 mask 13 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 12168 mask 13 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 12168 mask 13 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 12168 mask 13 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 12168 mask 13 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 12168 mask 13 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 12168 mask 13 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 12168 mask 13 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 12168 mask 13 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 12168 mask 13 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 12168 mask 13 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 12168 mask 13 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 12168 mask 13 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 12168 mask 13 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 12168 mask 13 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 12168 mask 13 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 12168 mask 13 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 12168 mask 13 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 12168 mask 13 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 12168 mask 13 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 12168 mask 13 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 12168 mask 13 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 12168 mask 13 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 12168 mask 13 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 12168 mask 13 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 12168 mask 13 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 12168 mask 13 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 12168 mask 13 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 12168 mask 13 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 12168 mask 13 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 12168 mask 13 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 12168 mask 13 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 12168 mask 13 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 12168 mask 13 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 12168 mask 13 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 12168 mask 13 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 12168 mask 13 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 12168 mask 13 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 12168 mask 13 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 12168 mask 13 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 12168 mask 13 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 12168 mask 13 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 12168 mask 13 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 12168 mask 13 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 12168 mask 13 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 12168 mask 13 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 12168 mask 13 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 12168 mask 13 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 12168 mask 13 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 12168 mask 13 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 12168 mask 13 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 12168 mask 13 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 12168 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 12168 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 12168 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 12168 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 12168 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 12168 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 12168 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 12168 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 12168 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 12168 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 12168 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 12168 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 12168 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 12168 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 12168 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 12168 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 12168 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 12168 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 12168 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 12168 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 12168 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 12168 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 12168 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 12168 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 12168 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 12168 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 12168 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 12168 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 12168 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 12168 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 12168 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 12168 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 12168 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 12168 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 12168 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 12168 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 12168 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 12168 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 12168 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 12168 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 12168 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 12168 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 12168 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 12168 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 12168 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 12168 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 12168 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 12168 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 12168 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 12168 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 12168 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 12168 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 12168 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 12168 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 12168 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 12168 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 12168 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 12168 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 12168 mask 14 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 12168 mask 14 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 12168 mask 14 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 12168 mask 14 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 12168 mask 14 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 12168 mask 14 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 12168 mask 14 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 12168 mask 14 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 12168 mask 14 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 12168 mask 14 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 12168 mask 14 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 12168 mask 14 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 12168 mask 14 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 12168 mask 14 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 12168 mask 14 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 12168 mask 14 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 12168 mask 14 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 12168 mask 14 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 12168 mask 14 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 12168 mask 14 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 12168 mask 14 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 12168 mask 14 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 12168 mask 14 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 12168 mask 14 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 12168 mask 14 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 12168 mask 14 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 12168 mask 14 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 12168 mask 14 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 12168 mask 14 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 12168 mask 14 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 12168 mask 14 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 12168 mask 14 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 12168 mask 14 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 12168 mask 14 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 12168 mask 14 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 12168 mask 14 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 12168 mask 14 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 12168 mask 14 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 12168 mask 14 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 12168 mask 14 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 12168 mask 14 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 12168 mask 14 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 12168 mask 14 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 12168 mask 14 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 12168 mask 14 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 12168 mask 14 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 12168 mask 14 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 12168 mask 14 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 12168 mask 14 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 12168 mask 14 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 12168 mask 14 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 12168 mask 14 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 12168 mask 14 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 12168 mask 14 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 12168 mask 14 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 12168 mask 14 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 12168 mask 14 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 12168 mask 14 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 12168 mask 14 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 12168 mask 14 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 12168 mask 14 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 12168 mask 14 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 12168 mask 14 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 12168 mask 14 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 12168 mask 14 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 12168 mask 14 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 12168 mask 14 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 12168 mask 14 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 12168 mask 14 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 12168 mask 14 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 12168 mask 14 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 12168 mask 14 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 12168 mask 14 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 12168 mask 14 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 12168 mask 14 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 12168 mask 14 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 12168 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 12168 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 12168 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 12168 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 12168 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 12168 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 12168 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 12168 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 12168 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 12168 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 12168 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 12168 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 12168 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 12168 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 12168 mask 15 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 12168 mask 15 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 12168 mask 15 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 12168 mask 15 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 12168 mask 15 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 12168 mask 15 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 12168 mask 15 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 12168 mask 15 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 12168 mask 15 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 12168 mask 15 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 12168 mask 15 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 12168 mask 15 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 12168 mask 15 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 12168 mask 15 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 12168 mask 15 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 12168 mask 15 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 12168 mask 15 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 12168 mask 15 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 12168 mask 15 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 12168 mask 15 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 12168 mask 15 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 12168 mask 15 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 12168 mask 15 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 12168 mask 15 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 12168 mask 15 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 12168 mask 15 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 12168 mask 15 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 12168 mask 15 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 12168 mask 15 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 12168 mask 15 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 12168 mask 15 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 12168 mask 15 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 12168 mask 15 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 12168 mask 15 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 12168 mask 15 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 12168 mask 15 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 12168 mask 15 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 12168 mask 15 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 12168 mask 15 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 12168 mask 15 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 12168 mask 15 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 12168 mask 15 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 12168 mask 15 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 12168 mask 15 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 12168 mask 15 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 12168 mask 15 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 12168 mask 15 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 12168 mask 15 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 12168 mask 15 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 12168 mask 15 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 12168 mask 15 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 12168 mask 15 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 12168 mask 15 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 12168 mask 15 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 12168 mask 15 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 12168 mask 15 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 12168 mask 15 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 12168 mask 15 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 12168 mask 15 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 12168 mask 15 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 12168 mask 15 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 12168 mask 15 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 12168 mask 15 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 12168 mask 15 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 12168 mask 15 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 12168 mask 15 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 12168 mask 15 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 12168 mask 15 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 12168 mask 15 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 12168 mask 15 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 12168 mask 15 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 12168 mask 15 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 12168 mask 15 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 12168 mask 15 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 12168 mask 15 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 12168 mask 15 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 12168 mask 16 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 12168 mask 16 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 12168 mask 16 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 12168 mask 16 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 12168 mask 16 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 12168 mask 16 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 12168 mask 16 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 12168 mask 16 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 12168 mask 16 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 12168 mask 16 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 12168 mask 16 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 12168 mask 16 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 12168 mask 16 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 12168 mask 16 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 12168 mask 16 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 12168 mask 16 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 12168 mask 16 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 12168 mask 16 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 12168 mask 16 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 12168 mask 16 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 12168 mask 16 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 12168 mask 16 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 12168 mask 16 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 12168 mask 16 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 12168 mask 16 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 12168 mask 16 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 12168 mask 16 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 12168 mask 16 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 12168 mask 16 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 12168 mask 16 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 12168 mask 16 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 12168 mask 16 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 12168 mask 16 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 12168 mask 16 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 12168 mask 16 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 12168 mask 16 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 12168 mask 16 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 12168 mask 16 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 12168 mask 16 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 12168 mask 16 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 12168 mask 16 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 12168 mask 16 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 12168 mask 16 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 12168 mask 16 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 12168 mask 16 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 12168 mask 16 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 12168 mask 16 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 12168 mask 16 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 12168 mask 16 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 12168 mask 16 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 12168 mask 16 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 12168 mask 16 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 12168 mask 16 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 12168 mask 16 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 12168 mask 16 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 12168 mask 16 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 12168 mask 16 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 12168 mask 16 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 12168 mask 16 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 12168 mask 16 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 12168 mask 17 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 12168 mask 17 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 12168 mask 17 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 12168 mask 17 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 12168 mask 17 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 12168 mask 17 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 12168 mask 17 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 12168 mask 17 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 12168 mask 17 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 12168 mask 17 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 12168 mask 17 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 12168 mask 17 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 12168 mask 17 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 12168 mask 17 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 12168 mask 17 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 12168 mask 17 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 12168 mask 17 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 12168 mask 17 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 12168 mask 17 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 12168 mask 17 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 12168 mask 17 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 12168 mask 17 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 12168 mask 17 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 12168 mask 17 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 12168 mask 17 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 12168 mask 17 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 12168 mask 17 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 12168 mask 17 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 12168 mask 17 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 12168 mask 17 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 12168 mask 17 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 12168 mask 17 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 12168 mask 17 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 12168 mask 17 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 12168 mask 17 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 12168 mask 17 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 12168 mask 17 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 12168 mask 17 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 12168 mask 17 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 12168 mask 17 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 12168 mask 17 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 12168 mask 17 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 12168 mask 17 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 12168 mask 17 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 12168 mask 17 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 12168 mask 17 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 12168 mask 17 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 12168 mask 17 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 12168 mask 17 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 12168 mask 17 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 12168 mask 17 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 12168 mask 17 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 12168 mask 18 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 12168 mask 18 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 12168 mask 18 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 12168 mask 18 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 12168 mask 18 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 12168 mask 18 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 12168 mask 18 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 12168 mask 18 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 12168 mask 18 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 12168 mask 18 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 12168 mask 18 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 12168 mask 18 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 12168 mask 18 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 12168 mask 18 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 12168 mask 18 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 12168 mask 18 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 12168 mask 18 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 12168 mask 18 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 12168 mask 18 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 12168 mask 18 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 12168 mask 18 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 12168 mask 18 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 12168 mask 18 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 12168 mask 18 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 12168 mask 18 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 12168 mask 18 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 12168 mask 18 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 12168 mask 18 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 12168 mask 18 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 12168 mask 18 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 12168 mask 18 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 12168 mask 18 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 12168 mask 18 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 12168 mask 18 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 12168 mask 18 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 12168 mask 18 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 12168 mask 18 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 12168 mask 18 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 12168 mask 18 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 12168 mask 18 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 12168 mask 18 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 12168 mask 18 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 12168 mask 18 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 12168 mask 18 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 12168 mask 19 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 12168 mask 19 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 12168 mask 19 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 12168 mask 19 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 12168 mask 19 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 12168 mask 19 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 12168 mask 19 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 12168 mask 19 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 12168 mask 19 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 12168 mask 19 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 12168 mask 19 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 12168 mask 19 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 12168 mask 19 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 12168 mask 19 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 12168 mask 19 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 12168 mask 19 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 12168 mask 19 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 12168 mask 19 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 12168 mask 19 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 12168 mask 19 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 12168 mask 19 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 12168 mask 19 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 12168 mask 19 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 12168 mask 19 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 12168 mask 19 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 12168 mask 19 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 12168 mask 19 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 12168 mask 19 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 12168 mask 19 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 12168 mask 19 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 12168 mask 19 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 12168 mask 19 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 12168 mask 19 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 12168 mask 19 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 12168 mask 19 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 12168 mask 19 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 12168 mask 20 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 12168 mask 20 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 12168 mask 20 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 12168 mask 20 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 12168 mask 20 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 12168 mask 20 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 12168 mask 20 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 12168 mask 20 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 12168 mask 20 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 12168 mask 20 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 12168 mask 20 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 12168 mask 20 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 12168 mask 20 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 12168 mask 20 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 12168 mask 20 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 12168 mask 20 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 12168 mask 20 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 12168 mask 20 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 12168 mask 20 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 12168 mask 20 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 12168 mask 20 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 12168 mask 20 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 12168 mask 20 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 12168 mask 20 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 12168 mask 20 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 12168 mask 20 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 12168 mask 20 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 12168 mask 20 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 12168 mask 20 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 12168 mask 20 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 12168 mask 20 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 12168 mask 20 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 12168 mask 21 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 12168 mask 21 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 12168 mask 21 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 12168 mask 21 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 12168 mask 21 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 12168 mask 21 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 12168 mask 21 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 12168 mask 21 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 12168 mask 21 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 12168 mask 21 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 12168 mask 21 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 12168 mask 21 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 12168 mask 21 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 12168 mask 21 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 12168 mask 21 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 12168 mask 21 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 12168 mask 21 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 12168 mask 21 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 12168 mask 21 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 12168 mask 21 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 12168 mask 21 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 12168 mask 21 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 12168 mask 21 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 12168 mask 21 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 12168 mask 21 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 12168 mask 21 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 12168 mask 21 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 12168 mask 21 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 12168 mask 22 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 12168 mask 22 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 12168 mask 22 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 12168 mask 22 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 12168 mask 22 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 12168 mask 22 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 12168 mask 22 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 12168 mask 22 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 12168 mask 22 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 12168 mask 22 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 12168 mask 22 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 12168 mask 22 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 12168 mask 22 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 12168 mask 22 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 12168 mask 22 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 12168 mask 22 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 12168 mask 22 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 12168 mask 22 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 12168 mask 22 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 12168 mask 22 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 12168 mask 22 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 12168 mask 22 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 12168 mask 22 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 12168 mask 22 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 12168 mask 23 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 12168 mask 23 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 12168 mask 23 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 12168 mask 23 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 12168 mask 23 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 12168 mask 23 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 12168 mask 23 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 12168 mask 23 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 12168 mask 23 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 12168 mask 23 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 12168 mask 23 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 12168 mask 23 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 12168 mask 23 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 12168 mask 23 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 12168 mask 23 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 12168 mask 23 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 12168 mask 23 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 12168 mask 23 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 12168 mask 23 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 12168 mask 23 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 12168 mask 23 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 12168 mask 23 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 12168 mask 24 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 12168 mask 24 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 12168 mask 24 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 12168 mask 24 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 12168 mask 24 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 12168 mask 24 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 12168 mask 24 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 12168 mask 24 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 12168 mask 24 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 12168 mask 24 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 12168 mask 24 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 12168 mask 24 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 12168 mask 24 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 12168 mask 24 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 12168 mask 24 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 12168 mask 24 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 12168 mask 24 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 12168 mask 24 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 12168 mask 25 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 12168 mask 25 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 12168 mask 25 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 12168 mask 25 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 12168 mask 25 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 12168 mask 25 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 12168 mask 25 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 12168 mask 25 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 12168 mask 25 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 12168 mask 25 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 12168 mask 25 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 12168 mask 25 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 12168 mask 25 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 12168 mask 25 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 12168 mask 25 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 12168 mask 25 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 12168 mask 26 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 12168 mask 26 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 12168 mask 26 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 12168 mask 26 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 12168 mask 26 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 12168 mask 26 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 12168 mask 26 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 12168 mask 26 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 12168 mask 26 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 12168 mask 26 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 12168 mask 26 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 12168 mask 26 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 12168 mask 26 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 12168 mask 26 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 12168 mask 26 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 12168 mask 26 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 12168 mask 27 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 12168 mask 27 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 12168 mask 27 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 12168 mask 27 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 12168 mask 27 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 12168 mask 27 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 12168 mask 27 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 12168 mask 27 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 12168 mask 27 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 12168 mask 27 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 12168 mask 27 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 12168 mask 27 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 12168 mask 28 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 12168 mask 28 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 12168 mask 28 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 12168 mask 28 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 12168 mask 28 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 12168 mask 28 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 12168 mask 28 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 12168 mask 28 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 12168 mask 28 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 12168 mask 28 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 12168 mask 28 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 12168 mask 28 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 12168 mask 29 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 12168 mask 29 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 12168 mask 29 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 12168 mask 29 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 12168 mask 29 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 12168 mask 29 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 12168 mask 29 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 12168 mask 29 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 12168 mask 29 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 12168 mask 29 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 12168 mask 30 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 12168 mask 30 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 12168 mask 30 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 12168 mask 30 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 12168 mask 30 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 12168 mask 30 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 12168 mask 30 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 12168 mask 30 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 12168 mask 30 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 12168 mask 30 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 12168 mask 31 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 12168 mask 31 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 12168 mask 31 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 12168 mask 31 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 12168 mask 31 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 12168 mask 31 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 12168 mask 31 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 12168 mask 31 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 12168 mask 31 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 12168 mask 31 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 12168 mask 32 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 12168 mask 32 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 12168 mask 32 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 12168 mask 32 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 12168 mask 32 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 12168 mask 32 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 12168 mask 32 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 12168 mask 32 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 12168 mask 33 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 12168 mask 33 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 12168 mask 33 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 12168 mask 33 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 12168 mask 33 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 12168 mask 33 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 12168 mask 34 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 12168 mask 34 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 12168 mask 34 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 12168 mask 34 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 12168 mask 34 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 12168 mask 34 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 12168 mask 34 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 12168 mask 34 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 12168 mask 35 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 12168 mask 35 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 12168 mask 35 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 12168 mask 35 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 12168 mask 35 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 12168 mask 35 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 12168 mask 36 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 12168 mask 36 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 12168 mask 36 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 12168 mask 36 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 12168 mask 37 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 12168 mask 37 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 12168 mask 37 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 12168 mask 37 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 12168 mask 37 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 12168 mask 37 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 12168 mask 38 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 12168 mask 38 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 12168 mask 38 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 12168 mask 38 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 12168 mask 39 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 12168 mask 39 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 12168 mask 39 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 12168 mask 39 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 12168 mask 39 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 12168 mask 39 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 12168 mask 40 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 12168 mask 40 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 12168 mask 40 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 12168 mask 40 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 12168 mask 41 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 12168 mask 41 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 12168 mask 41 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 12168 mask 41 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 12168 mask 42 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 12168 mask 42 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 12168 mask 43 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 12168 mask 43 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 12168 mask 43 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 12168 mask 43 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 12168 mask 44 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 12168 mask 44 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 12168 mask 44 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 12168 mask 44 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 12168 mask 45 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 12168 mask 45 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 12168 mask 46 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 12168 mask 46 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 12168 mask 47 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 12168 mask 47 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 12168 mask 47 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 12168 mask 47 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 12168 mask 48 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 12168 mask 48 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 12168 mask 49 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 12168 mask 49 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 12168 mask 50 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 12168 mask 50 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 12168 mask 51 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 12168 mask 51 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 12168 mask 52 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 12168 mask 52 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 12168 mask 53 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 12168 mask 53 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 12168 mask 54 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 12168 mask 54 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 12168 mask 55 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 12168 mask 55 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 12168 mask 57 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 12168 mask 57 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 12168 mask 58 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 12168 mask 58 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 12168 mask 60 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 12168 mask 60 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 12168 mask 61 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 12168 mask 61 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 12168 mask 63 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 12168 mask 63 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 12168 mask 65 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 12168 mask 65 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 12168 mask 67 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 12168 mask 67 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 12168 mask 70 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 12168 mask 70 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 12168 mask 72 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 12168 mask 72 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 12168 mask 75 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 12168 mask 75 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 12168 mask 79 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 12168 mask 79 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 12168 mask 83 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 12168 mask 83 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 12168 mask 87 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 12168 mask 87 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 12168 mask 92 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 12168 mask 92 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 12168 mask 99 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 12168 mask 99 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 12168 mask 107 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 12168 mask 107 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 12168 mask 117 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 12168 mask 117 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 12168 mask 130 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 12168 mask 130 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 12168 mask 149 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 12168 mask 149 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 12168 mask 179 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 12168 mask 179 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 12168 mask 236 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 12168 mask 236 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 12168 mask 330 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 12168 mask 330 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 12168 mask 1 z608 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 18 26 26 179 P 12527 ops=true :=
  PivotSteps.verify_of_pass 18 26 26 179 P 12527 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 12168 mask 10 12517 z0 z1 step0 (PivotSteps.append 12168 mask 10 12507 z1 z2 step1 (PivotSteps.append 12168 mask 10 12497 z2 z3 step2 (PivotSteps.append 12168 mask 10 12487 z3 z4 step3 (PivotSteps.append 12168 mask 10 12477 z4 z5 step4 (PivotSteps.append 12168 mask 10 12467 z5 z6 step5 (PivotSteps.append 12168 mask 10 12457 z6 z7 step6 (PivotSteps.append 12168 mask 10 12447 z7 z8 step7 (PivotSteps.append 12168 mask 10 12437 z8 z9 step8 (PivotSteps.append 12168 mask 10 12427 z9 z10 step9 (PivotSteps.append 12168 mask 10 12417 z10 z11 step10 (PivotSteps.append 12168 mask 10 12407 z11 z12 step11 (PivotSteps.append 12168 mask 10 12397 z12 z13 step12 (PivotSteps.append 12168 mask 10 12387 z13 z14 step13 (PivotSteps.append 12168 mask 10 12377 z14 z15 step14 (PivotSteps.append 12168 mask 10 12367 z15 z16 step15 (PivotSteps.append 12168 mask 10 12357 z16 z17 step16 (PivotSteps.append 12168 mask 10 12347 z17 z18 step17 (PivotSteps.append 12168 mask 10 12337 z18 z19 step18 (PivotSteps.append 12168 mask 10 12327 z19 z20 step19 (PivotSteps.append 12168 mask 10 12317 z20 z21 step20 (PivotSteps.append 12168 mask 10 12307 z21 z22 step21 (PivotSteps.append 12168 mask 10 12297 z22 z23 step22 (PivotSteps.append 12168 mask 10 12287 z23 z24 step23 (PivotSteps.append 12168 mask 10 12277 z24 z25 step24 (PivotSteps.append 12168 mask 10 12267 z25 z26 step25 (PivotSteps.append 12168 mask 10 12257 z26 z27 step26 (PivotSteps.append 12168 mask 10 12247 z27 z28 step27 (PivotSteps.append 12168 mask 10 12237 z28 z29 step28 (PivotSteps.append 12168 mask 10 12227 z29 z30 step29 (PivotSteps.append 12168 mask 10 12217 z30 z31 step30 (PivotSteps.append 12168 mask 10 12207 z31 z32 step31 (PivotSteps.append 12168 mask 10 12197 z32 z33 step32 (PivotSteps.append 12168 mask 10 12187 z33 z34 step33 (PivotSteps.append 12168 mask 10 12177 z34 z35 step34 (PivotSteps.append 12168 mask 10 12167 z35 z36 step35 (PivotSteps.append 12168 mask 11 12156 z36 z37 step36 (PivotSteps.append 12168 mask 11 12145 z37 z38 step37 (PivotSteps.append 12168 mask 11 12134 z38 z39 step38 (PivotSteps.append 12168 mask 11 12123 z39 z40 step39 (PivotSteps.append 12168 mask 11 12112 z40 z41 step40 (PivotSteps.append 12168 mask 11 12101 z41 z42 step41 (PivotSteps.append 12168 mask 11 12090 z42 z43 step42 (PivotSteps.append 12168 mask 11 12079 z43 z44 step43 (PivotSteps.append 12168 mask 11 12068 z44 z45 step44 (PivotSteps.append 12168 mask 11 12057 z45 z46 step45 (PivotSteps.append 12168 mask 11 12046 z46 z47 step46 (PivotSteps.append 12168 mask 11 12035 z47 z48 step47 (PivotSteps.append 12168 mask 11 12024 z48 z49 step48 (PivotSteps.append 12168 mask 11 12013 z49 z50 step49 (PivotSteps.append 12168 mask 11 12002 z50 z51 step50 (PivotSteps.append 12168 mask 11 11991 z51 z52 step51 (PivotSteps.append 12168 mask 11 11980 z52 z53 step52 (PivotSteps.append 12168 mask 11 11969 z53 z54 step53 (PivotSteps.append 12168 mask 11 11958 z54 z55 step54 (PivotSteps.append 12168 mask 11 11947 z55 z56 step55 (PivotSteps.append 12168 mask 11 11936 z56 z57 step56 (PivotSteps.append 12168 mask 11 11925 z57 z58 step57 (PivotSteps.append 12168 mask 11 11914 z58 z59 step58 (PivotSteps.append 12168 mask 11 11903 z59 z60 step59 (PivotSteps.append 12168 mask 11 11892 z60 z61 step60 (PivotSteps.append 12168 mask 11 11881 z61 z62 step61 (PivotSteps.append 12168 mask 11 11870 z62 z63 step62 (PivotSteps.append 12168 mask 11 11859 z63 z64 step63 (PivotSteps.append 12168 mask 11 11848 z64 z65 step64 (PivotSteps.append 12168 mask 11 11837 z65 z66 step65 (PivotSteps.append 12168 mask 11 11826 z66 z67 step66 (PivotSteps.append 12168 mask 11 11815 z67 z68 step67 (PivotSteps.append 12168 mask 11 11804 z68 z69 step68 (PivotSteps.append 12168 mask 11 11793 z69 z70 step69 (PivotSteps.append 12168 mask 11 11782 z70 z71 step70 (PivotSteps.append 12168 mask 11 11771 z71 z72 step71 (PivotSteps.append 12168 mask 11 11760 z72 z73 step72 (PivotSteps.append 12168 mask 11 11749 z73 z74 step73 (PivotSteps.append 12168 mask 11 11738 z74 z75 step74 (PivotSteps.append 12168 mask 11 11727 z75 z76 step75 (PivotSteps.append 12168 mask 11 11716 z76 z77 step76 (PivotSteps.append 12168 mask 11 11705 z77 z78 step77 (PivotSteps.append 12168 mask 11 11694 z78 z79 step78 (PivotSteps.append 12168 mask 11 11683 z79 z80 step79 (PivotSteps.append 12168 mask 11 11672 z80 z81 step80 (PivotSteps.append 12168 mask 11 11661 z81 z82 step81 (PivotSteps.append 12168 mask 11 11650 z82 z83 step82 (PivotSteps.append 12168 mask 11 11639 z83 z84 step83 (PivotSteps.append 12168 mask 11 11628 z84 z85 step84 (PivotSteps.append 12168 mask 11 11617 z85 z86 step85 (PivotSteps.append 12168 mask 11 11606 z86 z87 step86 (PivotSteps.append 12168 mask 11 11595 z87 z88 step87 (PivotSteps.append 12168 mask 11 11584 z88 z89 step88 (PivotSteps.append 12168 mask 11 11573 z89 z90 step89 (PivotSteps.append 12168 mask 11 11562 z90 z91 step90 (PivotSteps.append 12168 mask 11 11551 z91 z92 step91 (PivotSteps.append 12168 mask 11 11540 z92 z93 step92 (PivotSteps.append 12168 mask 11 11529 z93 z94 step93 (PivotSteps.append 12168 mask 11 11518 z94 z95 step94 (PivotSteps.append 12168 mask 11 11507 z95 z96 step95 (PivotSteps.append 12168 mask 11 11496 z96 z97 step96 (PivotSteps.append 12168 mask 11 11485 z97 z98 step97 (PivotSteps.append 12168 mask 11 11474 z98 z99 step98 (PivotSteps.append 12168 mask 11 11463 z99 z100 step99 (PivotSteps.append 12168 mask 11 11452 z100 z101 step100 (PivotSteps.append 12168 mask 11 11441 z101 z102 step101 (PivotSteps.append 12168 mask 11 11430 z102 z103 step102 (PivotSteps.append 12168 mask 11 11419 z103 z104 step103 (PivotSteps.append 12168 mask 11 11408 z104 z105 step104 (PivotSteps.append 12168 mask 11 11397 z105 z106 step105 (PivotSteps.append 12168 mask 11 11386 z106 z107 step106 (PivotSteps.append 12168 mask 11 11375 z107 z108 step107 (PivotSteps.append 12168 mask 11 11364 z108 z109 step108 (PivotSteps.append 12168 mask 11 11353 z109 z110 step109 (PivotSteps.append 12168 mask 11 11342 z110 z111 step110 (PivotSteps.append 12168 mask 11 11331 z111 z112 step111 (PivotSteps.append 12168 mask 11 11320 z112 z113 step112 (PivotSteps.append 12168 mask 11 11309 z113 z114 step113 (PivotSteps.append 12168 mask 11 11298 z114 z115 step114 (PivotSteps.append 12168 mask 11 11287 z115 z116 step115 (PivotSteps.append 12168 mask 11 11276 z116 z117 step116 (PivotSteps.append 12168 mask 11 11265 z117 z118 step117 (PivotSteps.append 12168 mask 11 11254 z118 z119 step118 (PivotSteps.append 12168 mask 11 11243 z119 z120 step119 (PivotSteps.append 12168 mask 11 11232 z120 z121 step120 (PivotSteps.append 12168 mask 11 11221 z121 z122 step121 (PivotSteps.append 12168 mask 11 11210 z122 z123 step122 (PivotSteps.append 12168 mask 11 11199 z123 z124 step123 (PivotSteps.append 12168 mask 11 11188 z124 z125 step124 (PivotSteps.append 12168 mask 11 11177 z125 z126 step125 (PivotSteps.append 12168 mask 11 11166 z126 z127 step126 (PivotSteps.append 12168 mask 11 11155 z127 z128 step127 (PivotSteps.append 12168 mask 11 11144 z128 z129 step128 (PivotSteps.append 12168 mask 12 11132 z129 z130 step129 (PivotSteps.append 12168 mask 12 11120 z130 z131 step130 (PivotSteps.append 12168 mask 12 11108 z131 z132 step131 (PivotSteps.append 12168 mask 12 11096 z132 z133 step132 (PivotSteps.append 12168 mask 12 11084 z133 z134 step133 (PivotSteps.append 12168 mask 12 11072 z134 z135 step134 (PivotSteps.append 12168 mask 12 11060 z135 z136 step135 (PivotSteps.append 12168 mask 12 11048 z136 z137 step136 (PivotSteps.append 12168 mask 12 11036 z137 z138 step137 (PivotSteps.append 12168 mask 12 11024 z138 z139 step138 (PivotSteps.append 12168 mask 12 11012 z139 z140 step139 (PivotSteps.append 12168 mask 12 11000 z140 z141 step140 (PivotSteps.append 12168 mask 12 10988 z141 z142 step141 (PivotSteps.append 12168 mask 12 10976 z142 z143 step142 (PivotSteps.append 12168 mask 12 10964 z143 z144 step143 (PivotSteps.append 12168 mask 12 10952 z144 z145 step144 (PivotSteps.append 12168 mask 12 10940 z145 z146 step145 (PivotSteps.append 12168 mask 12 10928 z146 z147 step146 (PivotSteps.append 12168 mask 12 10916 z147 z148 step147 (PivotSteps.append 12168 mask 12 10904 z148 z149 step148 (PivotSteps.append 12168 mask 12 10892 z149 z150 step149 (PivotSteps.append 12168 mask 12 10880 z150 z151 step150 (PivotSteps.append 12168 mask 12 10868 z151 z152 step151 (PivotSteps.append 12168 mask 12 10856 z152 z153 step152 (PivotSteps.append 12168 mask 12 10844 z153 z154 step153 (PivotSteps.append 12168 mask 12 10832 z154 z155 step154 (PivotSteps.append 12168 mask 12 10820 z155 z156 step155 (PivotSteps.append 12168 mask 12 10808 z156 z157 step156 (PivotSteps.append 12168 mask 12 10796 z157 z158 step157 (PivotSteps.append 12168 mask 12 10784 z158 z159 step158 (PivotSteps.append 12168 mask 12 10772 z159 z160 step159 (PivotSteps.append 12168 mask 12 10760 z160 z161 step160 (PivotSteps.append 12168 mask 12 10748 z161 z162 step161 (PivotSteps.append 12168 mask 12 10736 z162 z163 step162 (PivotSteps.append 12168 mask 12 10724 z163 z164 step163 (PivotSteps.append 12168 mask 12 10712 z164 z165 step164 (PivotSteps.append 12168 mask 12 10700 z165 z166 step165 (PivotSteps.append 12168 mask 12 10688 z166 z167 step166 (PivotSteps.append 12168 mask 12 10676 z167 z168 step167 (PivotSteps.append 12168 mask 12 10664 z168 z169 step168 (PivotSteps.append 12168 mask 12 10652 z169 z170 step169 (PivotSteps.append 12168 mask 12 10640 z170 z171 step170 (PivotSteps.append 12168 mask 12 10628 z171 z172 step171 (PivotSteps.append 12168 mask 12 10616 z172 z173 step172 (PivotSteps.append 12168 mask 12 10604 z173 z174 step173 (PivotSteps.append 12168 mask 12 10592 z174 z175 step174 (PivotSteps.append 12168 mask 12 10580 z175 z176 step175 (PivotSteps.append 12168 mask 12 10568 z176 z177 step176 (PivotSteps.append 12168 mask 12 10556 z177 z178 step177 (PivotSteps.append 12168 mask 12 10544 z178 z179 step178 (PivotSteps.append 12168 mask 12 10532 z179 z180 step179 (PivotSteps.append 12168 mask 12 10520 z180 z181 step180 (PivotSteps.append 12168 mask 12 10508 z181 z182 step181 (PivotSteps.append 12168 mask 12 10496 z182 z183 step182 (PivotSteps.append 12168 mask 12 10484 z183 z184 step183 (PivotSteps.append 12168 mask 12 10472 z184 z185 step184 (PivotSteps.append 12168 mask 12 10460 z185 z186 step185 (PivotSteps.append 12168 mask 12 10448 z186 z187 step186 (PivotSteps.append 12168 mask 12 10436 z187 z188 step187 (PivotSteps.append 12168 mask 12 10424 z188 z189 step188 (PivotSteps.append 12168 mask 12 10412 z189 z190 step189 (PivotSteps.append 12168 mask 12 10400 z190 z191 step190 (PivotSteps.append 12168 mask 12 10388 z191 z192 step191 (PivotSteps.append 12168 mask 12 10376 z192 z193 step192 (PivotSteps.append 12168 mask 12 10364 z193 z194 step193 (PivotSteps.append 12168 mask 12 10352 z194 z195 step194 (PivotSteps.append 12168 mask 12 10340 z195 z196 step195 (PivotSteps.append 12168 mask 12 10328 z196 z197 step196 (PivotSteps.append 12168 mask 12 10316 z197 z198 step197 (PivotSteps.append 12168 mask 12 10304 z198 z199 step198 (PivotSteps.append 12168 mask 12 10292 z199 z200 step199 (PivotSteps.append 12168 mask 13 10279 z200 z201 step200 (PivotSteps.append 12168 mask 13 10266 z201 z202 step201 (PivotSteps.append 12168 mask 13 10253 z202 z203 step202 (PivotSteps.append 12168 mask 13 10240 z203 z204 step203 (PivotSteps.append 12168 mask 13 10227 z204 z205 step204 (PivotSteps.append 12168 mask 13 10214 z205 z206 step205 (PivotSteps.append 12168 mask 13 10201 z206 z207 step206 (PivotSteps.append 12168 mask 13 10188 z207 z208 step207 (PivotSteps.append 12168 mask 13 10175 z208 z209 step208 (PivotSteps.append 12168 mask 13 10162 z209 z210 step209 (PivotSteps.append 12168 mask 13 10149 z210 z211 step210 (PivotSteps.append 12168 mask 13 10136 z211 z212 step211 (PivotSteps.append 12168 mask 13 10123 z212 z213 step212 (PivotSteps.append 12168 mask 13 10110 z213 z214 step213 (PivotSteps.append 12168 mask 13 10097 z214 z215 step214 (PivotSteps.append 12168 mask 13 10084 z215 z216 step215 (PivotSteps.append 12168 mask 13 10071 z216 z217 step216 (PivotSteps.append 12168 mask 13 10058 z217 z218 step217 (PivotSteps.append 12168 mask 13 10045 z218 z219 step218 (PivotSteps.append 12168 mask 13 10032 z219 z220 step219 (PivotSteps.append 12168 mask 13 10019 z220 z221 step220 (PivotSteps.append 12168 mask 13 10006 z221 z222 step221 (PivotSteps.append 12168 mask 13 9993 z222 z223 step222 (PivotSteps.append 12168 mask 13 9980 z223 z224 step223 (PivotSteps.append 12168 mask 13 9967 z224 z225 step224 (PivotSteps.append 12168 mask 13 9954 z225 z226 step225 (PivotSteps.append 12168 mask 13 9941 z226 z227 step226 (PivotSteps.append 12168 mask 13 9928 z227 z228 step227 (PivotSteps.append 12168 mask 13 9915 z228 z229 step228 (PivotSteps.append 12168 mask 13 9902 z229 z230 step229 (PivotSteps.append 12168 mask 13 9889 z230 z231 step230 (PivotSteps.append 12168 mask 13 9876 z231 z232 step231 (PivotSteps.append 12168 mask 13 9863 z232 z233 step232 (PivotSteps.append 12168 mask 13 9850 z233 z234 step233 (PivotSteps.append 12168 mask 13 9837 z234 z235 step234 (PivotSteps.append 12168 mask 13 9824 z235 z236 step235 (PivotSteps.append 12168 mask 13 9811 z236 z237 step236 (PivotSteps.append 12168 mask 13 9798 z237 z238 step237 (PivotSteps.append 12168 mask 13 9785 z238 z239 step238 (PivotSteps.append 12168 mask 13 9772 z239 z240 step239 (PivotSteps.append 12168 mask 13 9759 z240 z241 step240 (PivotSteps.append 12168 mask 13 9746 z241 z242 step241 (PivotSteps.append 12168 mask 13 9733 z242 z243 step242 (PivotSteps.append 12168 mask 13 9720 z243 z244 step243 (PivotSteps.append 12168 mask 13 9707 z244 z245 step244 (PivotSteps.append 12168 mask 13 9694 z245 z246 step245 (PivotSteps.append 12168 mask 13 9681 z246 z247 step246 (PivotSteps.append 12168 mask 13 9668 z247 z248 step247 (PivotSteps.append 12168 mask 13 9655 z248 z249 step248 (PivotSteps.append 12168 mask 13 9642 z249 z250 step249 (PivotSteps.append 12168 mask 13 9629 z250 z251 step250 (PivotSteps.append 12168 mask 13 9616 z251 z252 step251 (PivotSteps.append 12168 mask 13 9603 z252 z253 step252 (PivotSteps.append 12168 mask 13 9590 z253 z254 step253 (PivotSteps.append 12168 mask 13 9577 z254 z255 step254 (PivotSteps.append 12168 mask 13 9564 z255 z256 step255 (PivotSteps.append 12168 mask 13 9551 z256 z257 step256 (PivotSteps.append 12168 mask 14 9537 z257 z258 step257 (PivotSteps.append 12168 mask 14 9523 z258 z259 step258 (PivotSteps.append 12168 mask 14 9509 z259 z260 step259 (PivotSteps.append 12168 mask 14 9495 z260 z261 step260 (PivotSteps.append 12168 mask 14 9481 z261 z262 step261 (PivotSteps.append 12168 mask 14 9467 z262 z263 step262 (PivotSteps.append 12168 mask 14 9453 z263 z264 step263 (PivotSteps.append 12168 mask 14 9439 z264 z265 step264 (PivotSteps.append 12168 mask 14 9425 z265 z266 step265 (PivotSteps.append 12168 mask 14 9411 z266 z267 step266 (PivotSteps.append 12168 mask 14 9397 z267 z268 step267 (PivotSteps.append 12168 mask 14 9383 z268 z269 step268 (PivotSteps.append 12168 mask 14 9369 z269 z270 step269 (PivotSteps.append 12168 mask 14 9355 z270 z271 step270 (PivotSteps.append 12168 mask 14 9341 z271 z272 step271 (PivotSteps.append 12168 mask 14 9327 z272 z273 step272 (PivotSteps.append 12168 mask 14 9313 z273 z274 step273 (PivotSteps.append 12168 mask 14 9299 z274 z275 step274 (PivotSteps.append 12168 mask 14 9285 z275 z276 step275 (PivotSteps.append 12168 mask 14 9271 z276 z277 step276 (PivotSteps.append 12168 mask 14 9257 z277 z278 step277 (PivotSteps.append 12168 mask 14 9243 z278 z279 step278 (PivotSteps.append 12168 mask 14 9229 z279 z280 step279 (PivotSteps.append 12168 mask 14 9215 z280 z281 step280 (PivotSteps.append 12168 mask 14 9201 z281 z282 step281 (PivotSteps.append 12168 mask 14 9187 z282 z283 step282 (PivotSteps.append 12168 mask 14 9173 z283 z284 step283 (PivotSteps.append 12168 mask 14 9159 z284 z285 step284 (PivotSteps.append 12168 mask 14 9145 z285 z286 step285 (PivotSteps.append 12168 mask 14 9131 z286 z287 step286 (PivotSteps.append 12168 mask 14 9117 z287 z288 step287 (PivotSteps.append 12168 mask 14 9103 z288 z289 step288 (PivotSteps.append 12168 mask 14 9089 z289 z290 step289 (PivotSteps.append 12168 mask 14 9075 z290 z291 step290 (PivotSteps.append 12168 mask 14 9061 z291 z292 step291 (PivotSteps.append 12168 mask 14 9047 z292 z293 step292 (PivotSteps.append 12168 mask 14 9033 z293 z294 step293 (PivotSteps.append 12168 mask 14 9019 z294 z295 step294 (PivotSteps.append 12168 mask 14 9005 z295 z296 step295 (PivotSteps.append 12168 mask 14 8991 z296 z297 step296 (PivotSteps.append 12168 mask 14 8977 z297 z298 step297 (PivotSteps.append 12168 mask 14 8963 z298 z299 step298 (PivotSteps.append 12168 mask 14 8949 z299 z300 step299 (PivotSteps.append 12168 mask 14 8935 z300 z301 step300 (PivotSteps.append 12168 mask 14 8921 z301 z302 step301 (PivotSteps.append 12168 mask 15 8906 z302 z303 step302 (PivotSteps.append 12168 mask 15 8891 z303 z304 step303 (PivotSteps.append 12168 mask 15 8876 z304 z305 step304 (PivotSteps.append 12168 mask 15 8861 z305 z306 step305 (PivotSteps.append 12168 mask 15 8846 z306 z307 step306 (PivotSteps.append 12168 mask 15 8831 z307 z308 step307 (PivotSteps.append 12168 mask 15 8816 z308 z309 step308 (PivotSteps.append 12168 mask 15 8801 z309 z310 step309 (PivotSteps.append 12168 mask 15 8786 z310 z311 step310 (PivotSteps.append 12168 mask 15 8771 z311 z312 step311 (PivotSteps.append 12168 mask 15 8756 z312 z313 step312 (PivotSteps.append 12168 mask 15 8741 z313 z314 step313 (PivotSteps.append 12168 mask 15 8726 z314 z315 step314 (PivotSteps.append 12168 mask 15 8711 z315 z316 step315 (PivotSteps.append 12168 mask 15 8696 z316 z317 step316 (PivotSteps.append 12168 mask 15 8681 z317 z318 step317 (PivotSteps.append 12168 mask 15 8666 z318 z319 step318 (PivotSteps.append 12168 mask 15 8651 z319 z320 step319 (PivotSteps.append 12168 mask 15 8636 z320 z321 step320 (PivotSteps.append 12168 mask 15 8621 z321 z322 step321 (PivotSteps.append 12168 mask 15 8606 z322 z323 step322 (PivotSteps.append 12168 mask 15 8591 z323 z324 step323 (PivotSteps.append 12168 mask 15 8576 z324 z325 step324 (PivotSteps.append 12168 mask 15 8561 z325 z326 step325 (PivotSteps.append 12168 mask 15 8546 z326 z327 step326 (PivotSteps.append 12168 mask 15 8531 z327 z328 step327 (PivotSteps.append 12168 mask 15 8516 z328 z329 step328 (PivotSteps.append 12168 mask 15 8501 z329 z330 step329 (PivotSteps.append 12168 mask 15 8486 z330 z331 step330 (PivotSteps.append 12168 mask 15 8471 z331 z332 step331 (PivotSteps.append 12168 mask 15 8456 z332 z333 step332 (PivotSteps.append 12168 mask 15 8441 z333 z334 step333 (PivotSteps.append 12168 mask 15 8426 z334 z335 step334 (PivotSteps.append 12168 mask 15 8411 z335 z336 step335 (PivotSteps.append 12168 mask 15 8396 z336 z337 step336 (PivotSteps.append 12168 mask 15 8381 z337 z338 step337 (PivotSteps.append 12168 mask 15 8366 z338 z339 step338 (PivotSteps.append 12168 mask 15 8351 z339 z340 step339 (PivotSteps.append 12168 mask 16 8335 z340 z341 step340 (PivotSteps.append 12168 mask 16 8319 z341 z342 step341 (PivotSteps.append 12168 mask 16 8303 z342 z343 step342 (PivotSteps.append 12168 mask 16 8287 z343 z344 step343 (PivotSteps.append 12168 mask 16 8271 z344 z345 step344 (PivotSteps.append 12168 mask 16 8255 z345 z346 step345 (PivotSteps.append 12168 mask 16 8239 z346 z347 step346 (PivotSteps.append 12168 mask 16 8223 z347 z348 step347 (PivotSteps.append 12168 mask 16 8207 z348 z349 step348 (PivotSteps.append 12168 mask 16 8191 z349 z350 step349 (PivotSteps.append 12168 mask 16 8175 z350 z351 step350 (PivotSteps.append 12168 mask 16 8159 z351 z352 step351 (PivotSteps.append 12168 mask 16 8143 z352 z353 step352 (PivotSteps.append 12168 mask 16 8127 z353 z354 step353 (PivotSteps.append 12168 mask 16 8111 z354 z355 step354 (PivotSteps.append 12168 mask 16 8095 z355 z356 step355 (PivotSteps.append 12168 mask 16 8079 z356 z357 step356 (PivotSteps.append 12168 mask 16 8063 z357 z358 step357 (PivotSteps.append 12168 mask 16 8047 z358 z359 step358 (PivotSteps.append 12168 mask 16 8031 z359 z360 step359 (PivotSteps.append 12168 mask 16 8015 z360 z361 step360 (PivotSteps.append 12168 mask 16 7999 z361 z362 step361 (PivotSteps.append 12168 mask 16 7983 z362 z363 step362 (PivotSteps.append 12168 mask 16 7967 z363 z364 step363 (PivotSteps.append 12168 mask 16 7951 z364 z365 step364 (PivotSteps.append 12168 mask 16 7935 z365 z366 step365 (PivotSteps.append 12168 mask 16 7919 z366 z367 step366 (PivotSteps.append 12168 mask 16 7903 z367 z368 step367 (PivotSteps.append 12168 mask 16 7887 z368 z369 step368 (PivotSteps.append 12168 mask 16 7871 z369 z370 step369 (PivotSteps.append 12168 mask 17 7854 z370 z371 step370 (PivotSteps.append 12168 mask 17 7837 z371 z372 step371 (PivotSteps.append 12168 mask 17 7820 z372 z373 step372 (PivotSteps.append 12168 mask 17 7803 z373 z374 step373 (PivotSteps.append 12168 mask 17 7786 z374 z375 step374 (PivotSteps.append 12168 mask 17 7769 z375 z376 step375 (PivotSteps.append 12168 mask 17 7752 z376 z377 step376 (PivotSteps.append 12168 mask 17 7735 z377 z378 step377 (PivotSteps.append 12168 mask 17 7718 z378 z379 step378 (PivotSteps.append 12168 mask 17 7701 z379 z380 step379 (PivotSteps.append 12168 mask 17 7684 z380 z381 step380 (PivotSteps.append 12168 mask 17 7667 z381 z382 step381 (PivotSteps.append 12168 mask 17 7650 z382 z383 step382 (PivotSteps.append 12168 mask 17 7633 z383 z384 step383 (PivotSteps.append 12168 mask 17 7616 z384 z385 step384 (PivotSteps.append 12168 mask 17 7599 z385 z386 step385 (PivotSteps.append 12168 mask 17 7582 z386 z387 step386 (PivotSteps.append 12168 mask 17 7565 z387 z388 step387 (PivotSteps.append 12168 mask 17 7548 z388 z389 step388 (PivotSteps.append 12168 mask 17 7531 z389 z390 step389 (PivotSteps.append 12168 mask 17 7514 z390 z391 step390 (PivotSteps.append 12168 mask 17 7497 z391 z392 step391 (PivotSteps.append 12168 mask 17 7480 z392 z393 step392 (PivotSteps.append 12168 mask 17 7463 z393 z394 step393 (PivotSteps.append 12168 mask 17 7446 z394 z395 step394 (PivotSteps.append 12168 mask 17 7429 z395 z396 step395 (PivotSteps.append 12168 mask 18 7411 z396 z397 step396 (PivotSteps.append 12168 mask 18 7393 z397 z398 step397 (PivotSteps.append 12168 mask 18 7375 z398 z399 step398 (PivotSteps.append 12168 mask 18 7357 z399 z400 step399 (PivotSteps.append 12168 mask 18 7339 z400 z401 step400 (PivotSteps.append 12168 mask 18 7321 z401 z402 step401 (PivotSteps.append 12168 mask 18 7303 z402 z403 step402 (PivotSteps.append 12168 mask 18 7285 z403 z404 step403 (PivotSteps.append 12168 mask 18 7267 z404 z405 step404 (PivotSteps.append 12168 mask 18 7249 z405 z406 step405 (PivotSteps.append 12168 mask 18 7231 z406 z407 step406 (PivotSteps.append 12168 mask 18 7213 z407 z408 step407 (PivotSteps.append 12168 mask 18 7195 z408 z409 step408 (PivotSteps.append 12168 mask 18 7177 z409 z410 step409 (PivotSteps.append 12168 mask 18 7159 z410 z411 step410 (PivotSteps.append 12168 mask 18 7141 z411 z412 step411 (PivotSteps.append 12168 mask 18 7123 z412 z413 step412 (PivotSteps.append 12168 mask 18 7105 z413 z414 step413 (PivotSteps.append 12168 mask 18 7087 z414 z415 step414 (PivotSteps.append 12168 mask 18 7069 z415 z416 step415 (PivotSteps.append 12168 mask 18 7051 z416 z417 step416 (PivotSteps.append 12168 mask 18 7033 z417 z418 step417 (PivotSteps.append 12168 mask 19 7014 z418 z419 step418 (PivotSteps.append 12168 mask 19 6995 z419 z420 step419 (PivotSteps.append 12168 mask 19 6976 z420 z421 step420 (PivotSteps.append 12168 mask 19 6957 z421 z422 step421 (PivotSteps.append 12168 mask 19 6938 z422 z423 step422 (PivotSteps.append 12168 mask 19 6919 z423 z424 step423 (PivotSteps.append 12168 mask 19 6900 z424 z425 step424 (PivotSteps.append 12168 mask 19 6881 z425 z426 step425 (PivotSteps.append 12168 mask 19 6862 z426 z427 step426 (PivotSteps.append 12168 mask 19 6843 z427 z428 step427 (PivotSteps.append 12168 mask 19 6824 z428 z429 step428 (PivotSteps.append 12168 mask 19 6805 z429 z430 step429 (PivotSteps.append 12168 mask 19 6786 z430 z431 step430 (PivotSteps.append 12168 mask 19 6767 z431 z432 step431 (PivotSteps.append 12168 mask 19 6748 z432 z433 step432 (PivotSteps.append 12168 mask 19 6729 z433 z434 step433 (PivotSteps.append 12168 mask 19 6710 z434 z435 step434 (PivotSteps.append 12168 mask 19 6691 z435 z436 step435 (PivotSteps.append 12168 mask 20 6671 z436 z437 step436 (PivotSteps.append 12168 mask 20 6651 z437 z438 step437 (PivotSteps.append 12168 mask 20 6631 z438 z439 step438 (PivotSteps.append 12168 mask 20 6611 z439 z440 step439 (PivotSteps.append 12168 mask 20 6591 z440 z441 step440 (PivotSteps.append 12168 mask 20 6571 z441 z442 step441 (PivotSteps.append 12168 mask 20 6551 z442 z443 step442 (PivotSteps.append 12168 mask 20 6531 z443 z444 step443 (PivotSteps.append 12168 mask 20 6511 z444 z445 step444 (PivotSteps.append 12168 mask 20 6491 z445 z446 step445 (PivotSteps.append 12168 mask 20 6471 z446 z447 step446 (PivotSteps.append 12168 mask 20 6451 z447 z448 step447 (PivotSteps.append 12168 mask 20 6431 z448 z449 step448 (PivotSteps.append 12168 mask 20 6411 z449 z450 step449 (PivotSteps.append 12168 mask 20 6391 z450 z451 step450 (PivotSteps.append 12168 mask 20 6371 z451 z452 step451 (PivotSteps.append 12168 mask 21 6350 z452 z453 step452 (PivotSteps.append 12168 mask 21 6329 z453 z454 step453 (PivotSteps.append 12168 mask 21 6308 z454 z455 step454 (PivotSteps.append 12168 mask 21 6287 z455 z456 step455 (PivotSteps.append 12168 mask 21 6266 z456 z457 step456 (PivotSteps.append 12168 mask 21 6245 z457 z458 step457 (PivotSteps.append 12168 mask 21 6224 z458 z459 step458 (PivotSteps.append 12168 mask 21 6203 z459 z460 step459 (PivotSteps.append 12168 mask 21 6182 z460 z461 step460 (PivotSteps.append 12168 mask 21 6161 z461 z462 step461 (PivotSteps.append 12168 mask 21 6140 z462 z463 step462 (PivotSteps.append 12168 mask 21 6119 z463 z464 step463 (PivotSteps.append 12168 mask 21 6098 z464 z465 step464 (PivotSteps.append 12168 mask 21 6077 z465 z466 step465 (PivotSteps.append 12168 mask 22 6055 z466 z467 step466 (PivotSteps.append 12168 mask 22 6033 z467 z468 step467 (PivotSteps.append 12168 mask 22 6011 z468 z469 step468 (PivotSteps.append 12168 mask 22 5989 z469 z470 step469 (PivotSteps.append 12168 mask 22 5967 z470 z471 step470 (PivotSteps.append 12168 mask 22 5945 z471 z472 step471 (PivotSteps.append 12168 mask 22 5923 z472 z473 step472 (PivotSteps.append 12168 mask 22 5901 z473 z474 step473 (PivotSteps.append 12168 mask 22 5879 z474 z475 step474 (PivotSteps.append 12168 mask 22 5857 z475 z476 step475 (PivotSteps.append 12168 mask 22 5835 z476 z477 step476 (PivotSteps.append 12168 mask 22 5813 z477 z478 step477 (PivotSteps.append 12168 mask 23 5790 z478 z479 step478 (PivotSteps.append 12168 mask 23 5767 z479 z480 step479 (PivotSteps.append 12168 mask 23 5744 z480 z481 step480 (PivotSteps.append 12168 mask 23 5721 z481 z482 step481 (PivotSteps.append 12168 mask 23 5698 z482 z483 step482 (PivotSteps.append 12168 mask 23 5675 z483 z484 step483 (PivotSteps.append 12168 mask 23 5652 z484 z485 step484 (PivotSteps.append 12168 mask 23 5629 z485 z486 step485 (PivotSteps.append 12168 mask 23 5606 z486 z487 step486 (PivotSteps.append 12168 mask 23 5583 z487 z488 step487 (PivotSteps.append 12168 mask 23 5560 z488 z489 step488 (PivotSteps.append 12168 mask 24 5536 z489 z490 step489 (PivotSteps.append 12168 mask 24 5512 z490 z491 step490 (PivotSteps.append 12168 mask 24 5488 z491 z492 step491 (PivotSteps.append 12168 mask 24 5464 z492 z493 step492 (PivotSteps.append 12168 mask 24 5440 z493 z494 step493 (PivotSteps.append 12168 mask 24 5416 z494 z495 step494 (PivotSteps.append 12168 mask 24 5392 z495 z496 step495 (PivotSteps.append 12168 mask 24 5368 z496 z497 step496 (PivotSteps.append 12168 mask 24 5344 z497 z498 step497 (PivotSteps.append 12168 mask 25 5319 z498 z499 step498 (PivotSteps.append 12168 mask 25 5294 z499 z500 step499 (PivotSteps.append 12168 mask 25 5269 z500 z501 step500 (PivotSteps.append 12168 mask 25 5244 z501 z502 step501 (PivotSteps.append 12168 mask 25 5219 z502 z503 step502 (PivotSteps.append 12168 mask 25 5194 z503 z504 step503 (PivotSteps.append 12168 mask 25 5169 z504 z505 step504 (PivotSteps.append 12168 mask 25 5144 z505 z506 step505 (PivotSteps.append 12168 mask 26 5118 z506 z507 step506 (PivotSteps.append 12168 mask 26 5092 z507 z508 step507 (PivotSteps.append 12168 mask 26 5066 z508 z509 step508 (PivotSteps.append 12168 mask 26 5040 z509 z510 step509 (PivotSteps.append 12168 mask 26 5014 z510 z511 step510 (PivotSteps.append 12168 mask 26 4988 z511 z512 step511 (PivotSteps.append 12168 mask 26 4962 z512 z513 step512 (PivotSteps.append 12168 mask 26 4936 z513 z514 step513 (PivotSteps.append 12168 mask 27 4909 z514 z515 step514 (PivotSteps.append 12168 mask 27 4882 z515 z516 step515 (PivotSteps.append 12168 mask 27 4855 z516 z517 step516 (PivotSteps.append 12168 mask 27 4828 z517 z518 step517 (PivotSteps.append 12168 mask 27 4801 z518 z519 step518 (PivotSteps.append 12168 mask 27 4774 z519 z520 step519 (PivotSteps.append 12168 mask 28 4746 z520 z521 step520 (PivotSteps.append 12168 mask 28 4718 z521 z522 step521 (PivotSteps.append 12168 mask 28 4690 z522 z523 step522 (PivotSteps.append 12168 mask 28 4662 z523 z524 step523 (PivotSteps.append 12168 mask 28 4634 z524 z525 step524 (PivotSteps.append 12168 mask 28 4606 z525 z526 step525 (PivotSteps.append 12168 mask 29 4577 z526 z527 step526 (PivotSteps.append 12168 mask 29 4548 z527 z528 step527 (PivotSteps.append 12168 mask 29 4519 z528 z529 step528 (PivotSteps.append 12168 mask 29 4490 z529 z530 step529 (PivotSteps.append 12168 mask 29 4461 z530 z531 step530 (PivotSteps.append 12168 mask 30 4431 z531 z532 step531 (PivotSteps.append 12168 mask 30 4401 z532 z533 step532 (PivotSteps.append 12168 mask 30 4371 z533 z534 step533 (PivotSteps.append 12168 mask 30 4341 z534 z535 step534 (PivotSteps.append 12168 mask 30 4311 z535 z536 step535 (PivotSteps.append 12168 mask 31 4280 z536 z537 step536 (PivotSteps.append 12168 mask 31 4249 z537 z538 step537 (PivotSteps.append 12168 mask 31 4218 z538 z539 step538 (PivotSteps.append 12168 mask 31 4187 z539 z540 step539 (PivotSteps.append 12168 mask 31 4156 z540 z541 step540 (PivotSteps.append 12168 mask 32 4124 z541 z542 step541 (PivotSteps.append 12168 mask 32 4092 z542 z543 step542 (PivotSteps.append 12168 mask 32 4060 z543 z544 step543 (PivotSteps.append 12168 mask 32 4028 z544 z545 step544 (PivotSteps.append 12168 mask 33 3995 z545 z546 step545 (PivotSteps.append 12168 mask 33 3962 z546 z547 step546 (PivotSteps.append 12168 mask 33 3929 z547 z548 step547 (PivotSteps.append 12168 mask 34 3895 z548 z549 step548 (PivotSteps.append 12168 mask 34 3861 z549 z550 step549 (PivotSteps.append 12168 mask 34 3827 z550 z551 step550 (PivotSteps.append 12168 mask 34 3793 z551 z552 step551 (PivotSteps.append 12168 mask 35 3758 z552 z553 step552 (PivotSteps.append 12168 mask 35 3723 z553 z554 step553 (PivotSteps.append 12168 mask 35 3688 z554 z555 step554 (PivotSteps.append 12168 mask 36 3652 z555 z556 step555 (PivotSteps.append 12168 mask 36 3616 z556 z557 step556 (PivotSteps.append 12168 mask 37 3579 z557 z558 step557 (PivotSteps.append 12168 mask 37 3542 z558 z559 step558 (PivotSteps.append 12168 mask 37 3505 z559 z560 step559 (PivotSteps.append 12168 mask 38 3467 z560 z561 step560 (PivotSteps.append 12168 mask 38 3429 z561 z562 step561 (PivotSteps.append 12168 mask 39 3390 z562 z563 step562 (PivotSteps.append 12168 mask 39 3351 z563 z564 step563 (PivotSteps.append 12168 mask 39 3312 z564 z565 step564 (PivotSteps.append 12168 mask 40 3272 z565 z566 step565 (PivotSteps.append 12168 mask 40 3232 z566 z567 step566 (PivotSteps.append 12168 mask 41 3191 z567 z568 step567 (PivotSteps.append 12168 mask 41 3150 z568 z569 step568 (PivotSteps.append 12168 mask 42 3108 z569 z570 step569 (PivotSteps.append 12168 mask 43 3065 z570 z571 step570 (PivotSteps.append 12168 mask 43 3022 z571 z572 step571 (PivotSteps.append 12168 mask 44 2978 z572 z573 step572 (PivotSteps.append 12168 mask 44 2934 z573 z574 step573 (PivotSteps.append 12168 mask 45 2889 z574 z575 step574 (PivotSteps.append 12168 mask 46 2843 z575 z576 step575 (PivotSteps.append 12168 mask 47 2796 z576 z577 step576 (PivotSteps.append 12168 mask 47 2749 z577 z578 step577 (PivotSteps.append 12168 mask 48 2701 z578 z579 step578 (PivotSteps.append 12168 mask 49 2652 z579 z580 step579 (PivotSteps.append 12168 mask 50 2602 z580 z581 step580 (PivotSteps.append 12168 mask 51 2551 z581 z582 step581 (PivotSteps.append 12168 mask 52 2499 z582 z583 step582 (PivotSteps.append 12168 mask 53 2446 z583 z584 step583 (PivotSteps.append 12168 mask 54 2392 z584 z585 step584 (PivotSteps.append 12168 mask 55 2337 z585 z586 step585 (PivotSteps.append 12168 mask 57 2280 z586 z587 step586 (PivotSteps.append 12168 mask 58 2222 z587 z588 step587 (PivotSteps.append 12168 mask 60 2162 z588 z589 step588 (PivotSteps.append 12168 mask 61 2101 z589 z590 step589 (PivotSteps.append 12168 mask 63 2038 z590 z591 step590 (PivotSteps.append 12168 mask 65 1973 z591 z592 step591 (PivotSteps.append 12168 mask 67 1906 z592 z593 step592 (PivotSteps.append 12168 mask 70 1836 z593 z594 step593 (PivotSteps.append 12168 mask 72 1764 z594 z595 step594 (PivotSteps.append 12168 mask 75 1689 z595 z596 step595 (PivotSteps.append 12168 mask 79 1610 z596 z597 step596 (PivotSteps.append 12168 mask 83 1527 z597 z598 step597 (PivotSteps.append 12168 mask 87 1440 z598 z599 step598 (PivotSteps.append 12168 mask 92 1348 z599 z600 step599 (PivotSteps.append 12168 mask 99 1249 z600 z601 step600 (PivotSteps.append 12168 mask 107 1142 z601 z602 step601 (PivotSteps.append 12168 mask 117 1025 z602 z603 step602 (PivotSteps.append 12168 mask 130 895 z603 z604 step603 (PivotSteps.append 12168 mask 149 746 z604 z605 step604 (PivotSteps.append 12168 mask 179 567 z605 z606 step605 (PivotSteps.append 12168 mask 236 331 z606 z607 step606 (PivotSteps.append 12168 mask 330 1 z607 z608 step607 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex12168

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness12168 : BoundedSquare 18 26 :=
  LiftTwo.bounded 18 26 Ex12168.P 12527 Ex12168.ops (by decide) (by decide) Ex12168.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness12168
