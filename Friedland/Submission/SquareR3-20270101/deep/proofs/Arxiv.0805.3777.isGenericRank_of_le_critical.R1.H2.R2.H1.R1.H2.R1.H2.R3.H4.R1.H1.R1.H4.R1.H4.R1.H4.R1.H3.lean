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
namespace Friedland.Binary.Ex13750
def P : Array Point := #[(3541762,3870496,14033355),(1615836,16322359,25910254),(3179092,19698959,22219607),(3733954,21144237,23790295),(1764006,11249811,1569666),(169804,28356099,5559130),(1085976,6388055,14943540),(4049454,8154923,2143669),(2144442,543885,8698213),(2038129,24544706,23538977),(1698417,9094525,5291084),(3851354,3930375,14977515),(3287490,23667053,17702417),(3480656,7397429,29693844),(1272186,12484269,16349921),(4059248,26661781,30468762),(1998993,5720420,18837624),(1501768,11158062,20266119),(2446882,14298589,25349863),(3739896,27377501,2321),(3808902,2086833,29657929),(916216,3375829,1305610),(2116811,26277097,16595441),(584157,4910976,10936863),(1182114,28699865,10470938),(586137,23409943,28109784),(3170073,7340823,15666304),(397750,1517804,1672924),(2593628,27418008,27147075),(3352938,19255749,27605900),(1050700,21280436,29360676),(4140866,30535071,32687952),(3815753,31424388,27260122),(2233734,17924710,13929701),(4122102,20205489,6308277),(2957707,22836782,18406689),(3398298,2482924,33534983),(2524561,895796,32314186),(3783959,4175639,21242934),(616401,21307062,32835420),(1300854,6325703,2800690),(414244,20345342,28100106),(3061137,27853069,24345565),(309299,19325775,4379584),(3770002,4016314,33112235),(3567146,13126810,494233),(2868837,3071300,13482736),(1384948,12419836,31861529),(1980311,27979177,22767186),(2348029,32900680,14008475),(422372,3893863,10609145),(1483909,1221115,113844),(1821049,20317349,7164699),(1326226,726001,479537),(2562246,6529389,24069405),(2686131,32246859,25325336),(3829446,32571016,79107),(857642,6206629,32891553),(4054241,24095885,27606286),(2317453,4157232,22674807),(2000725,16080414,17728350),(1856791,7065776,20537392),(3629373,24399281,3281099),(2186716,26868598,6390775),(1092584,2049669,3989753),(261220,31439468,20413163),(3376532,22795110,21785733),(3852321,764457,6661105),(2301412,18261511,29314958),(3841960,14281399,10147399),(58896,20823880,9394662),(391211,3405783,23103569),(3018661,28048239,32833522),(3523598,8721465,6114328),(1672788,2348955,3361507),(2979019,7409801,15958672),(3459651,2414970,28653409),(3292729,21707226,30963015),(2802438,10101949,13310915),(2622555,11753916,21060074),(4794,14632036,2729500),(2566483,6050465,733014),(2070216,2048245,9217867),(3473150,16899237,30664762),(3638990,15674324,15199426),(1397271,1321331,26837659),(1023037,20014713,26586571),(3063011,3386355,3884912),(1364006,23465391,28902443),(2951291,33159670,8606336),(3651021,13129051,4476851),(264176,6689271,21930070),(801394,8728624,17477347),(3846257,12031120,27423139),(2380313,30346583,21836662),(929894,24548366,21640618),(1000828,15777837,11645167),(3369474,28129572,3862429),(4058158,30276306,29254896),(597665,30819144,5182152),(3368779,19118260,9341884),(2277465,5684947,28562867),(1878921,23410829,623252),(382588,22570073,1419273),(337415,6825465,1364434),(4165874,32432000,6903346),(1342407,25747938,22850460),(3670383,1947867,8713059),(2130458,26462646,18735310),(4185797,22689567,10560024),(3912589,5308601,31759356),(2052218,28367743,12310913),(457422,5434277,31488781),(1264360,11486103,19041060),(2312183,17766207,30529540),(1220923,8411672,28502403),(2963534,3933011,1409439),(523495,20024997,28399127),(2296134,30917671,25136794),(1395657,14841597,32252618),(3416122,22334026,23532556),(3868196,5865969,20387556),(2266114,443045,21990296),(852291,15825123,16592186),(4042632,22859987,23902757),(3353041,13754143,21613868),(2529944,30202279,30289927),(2295250,19096255,15390223),(2464645,29353575,21479575),(1206523,17065789,14610963),(1866420,30786565,12497324),(384333,10450394,29239693),(2501009,21774595,18049895),(3346783,11984022,5982364),(1614393,13040670,6974091),(1329791,28107245,12602338),(2414456,22065939,19700663),(1015472,8419904,9765531),(1217731,5147679,298537),(771202,18810622,4645845),(794365,23180166,5067497),(3445484,417294,9105782),(783201,15366394,11187330),(138297,24883108,11324993),(2570157,2653277,26495357),(4115870,11271490,12321237),(2754230,24797267,24108841),(1090755,1533320,3144303),(1998716,18264332,11349987),(289765,9424876,26152892),(376751,4524400,20821804),(2846775,8057440,1196735),(3177622,25574070,1382542),(546201,31981714,9047018),(3677442,16167435,5498248),(627260,11818729,5013571),(3872941,20472756,32947569),(162075,9659580,19577373),(3533535,22595671,9715044),(336586,12052793,12110017),(3767212,19806433,13247021),(2933173,31772888,33195502),(3871689,29928659,18404080),(3478592,21265050,4350029),(2267441,28647915,9845106),(2866801,20839881,3855284),(1641215,4440738,16041189),(3514262,24012201,24512242),(2958173,10411860,8043202),(2200223,13019698,31331588),(1156094,25115019,1619215),(2188547,13905561,10330731),(3404218,27813362,6025935),(987766,21838328,28757376),(3563003,2708619,17550654),(902620,51145,24449798),(3754066,19950692,2377764),(2849923,6452838,10155943),(2473806,23440546,13528112),(3461406,11220659,28036733),(3983603,5371387,11023326),(1759189,8033467,10040342),(2431418,7485921,13915749),(1154318,21387575,3645737),(1889799,15036927,3335322),(2066347,12705321,18818332),(2769270,23835390,30489489),(2689375,29374335,16145464),(4178609,22608145,15904957),(2936959,19063999,11310547),(3845931,29344615,28214189),(4120738,13905172,26772221),(3327447,1058491,32756825),(1498909,13497844,27257227),(345498,29249003,11531035),(1360317,23549495,4171649),(2570199,19041213,16075477)]
def ops : ℕ := 0x8000000c00400040050020006001c0090038013002800b003c011003001500340100048016006c01700500180064022007001d006801f007bfff0080024009c021008c02600a002500ac02a00a402c00c002e00bc02d00c403300c803400dbfff00d403700e403800ec03c00fc03e00f403a01080400104043011004501180490138047012004a012c04d013004f01400550144053015c05401580580148059016805b017005f017805d01840600190066018bfff01a4065019c068018c06c01ac06a01b406e01c407001bc07401d407601c807301e407801ec07a01dffff020007c01f407e01fc0820204085020c086021c088022408d022808c021008b024008e023c0940244095024c0920260096025c099026c09a02700a002740a2027c0a102780a602900a302940a9029c0a8fffc0aa02ac0ad02b00af02b80b302c40b202c00b402d40b602e40b702e00ba02f00c002ec0bd02f80bf03100c3fffc0c103340c203180c503200c703240cc03380ca032c0d103400d2034c0d403680d5033c0d603600de035c0db03640dc037c0e003740e4038c0e103880e503a00e603ac0e703a80ec03b40e903b80effffc0f103c80f403d40f003cc0f903d80f803dc0fa03ec0fc03f40fe040410004080ff041c10304201050410106042410a0437fff043c10b043810c0444113044811404401170454118045811b046411e046811c047411f0480123049012204a0121049812a049c12504ac12904b012d04c413204bc13004cc13404b8136fffc13704d413804e413a04ec13c04f813f050014104f41420510145050c1470528146052014d052c1490544150fffc14c0538153053c15205501560554157056015c056415b057c167056815e05801620574161058c164059416b05a016905a816c059816e05bc17005c417205b417305d017505dc17605e417805e817bfffc17d05f818005f017f06101820604183061818706201850628189063018b063418e064019106481930657fff0650197065819a0664198067019b06741a3067819f06801a406941a206981a1069c1aa06a41ab06a01ac06b41ae06bc1b006e027309c81b409c427509d827909dc27a09d027809f027d09ec27e09fc1b20a03fff0a042820a102830a182850a1c28a0a302880a342920a3c28b0a4028e0a542890a4c2910a502980a5bfff0a5c29b0a6429a0a7029d0a7829f0a842a20a942a00a8c2a40aa42a70a982ab0aa82a80ab42ac0ab82af0ac42b80ac02b30ad82b40ac82b90adc2b50ae82bd0aec2bc0af82bf0b0c2c00b042c20b101b10b2bfff0b142c60b2c2c70b242cc0b382c80b342cf0b402d10b482d50b4c2d90b602d60b5c2da0b502dc0b7ffff0b6c2de0b742e00b842e20b902e50b8c2e70b982e80ba82e90bac2ed0bbc2ec0bc42f00bd42ee0bc82f40bec2f30bdc2f60be42f80c082fa0bf42fc0bf83040bfc3000c043070c143030c183090c201b50c2bfff0c3830b0c343100c5030c0c443130c5c3120c3c31c0c543160c743180c6431b0c6831e0c7c3200c9ffff0c8c3210c903250c883260ca43280cc832c0ca832b0cb43310cbc32e0cc03330cd43360cd03380cdc3390cf033d0ce833b0cf83410cfc3440d083430d143460d1c3400d2034a0d2434b0d3034d0d381b6fffc3520d3c3500d443580d4c3570d6c3540d6835c0d643550d7c3620d783560d743660d803610d8c3680d97fff0d9c3640db03690da836f0db43700db83740dac3720dd83710de03750dcc3770de437a0df037d0dfc37e0e003810dec3850e0c3820e1c3860e203890e1038a0e2c38c0e3438f0e4838e0e403950e441b3fffc3940e4c3960e5c39a0e6039e0e883990e7c39c0e6c39d0e8c3a00e843a40e983a50eb43a90e9c3ac0ea83a8fffc3ab0ec03ae0ebc3b10ec83b30ed83b70ee43b40ed43b80ee83bb0ef43bc0ef83c20f143bf0f0c3c10f103c80f183cb0f003c90f1c3ca0f303ce0f3c3d10f403cd0f483d30f503d60f5c3db0f541b70f603d90f77fff0f903da0f703df0f883e00f8c3de0f843e60f9c3e80fb03e50fa43eb0fa83f10fb83ef0fc83edfffc3f00fcc3f40fd43f60fdc3f80fe83fb0ff03fd0ffc4010ff83f910084041024405100c40a101c40c1018408103440e1040411103c40b104c41210504151060417106441d106c41a105841e10701ba1080422107ffff109042110944271098429108c42810ac4e213904e513a04e313984e9139c4ed13a84eb13b3fff13b84ef13c04f113d04f513cc4f213e04f613dc4fa13e44fb13f84fc13f44ff142850014105021404505140c506141c5081430510142450b143450e143c51214445141458515145c518144c51910a81b9146bfff146c51d147051e147c521148052314885241494529149852714a052a14b052b14b452e14c052f14c853314c7fff14d053814d453614dc53a14ec53914f853d14fc54014f0541150c54215105461530549151c545152054a154054d152c54e153c551154c55a15485541554557156c5591558558158055c10bc1be1577fff157855f158456315905651588566159c56815a456c15b856a15b456b15bc57015c457215d457315d057615e3fff15e857715e457b15f057d15fc57e1604580160858316105861614588162c587162458a163058e163458f1644590164c594164859516585971664598166859c16805a2167859b168459d10b01bb168ffff169059f16985ab16945a916bc5a716b45aa16b85b416a05b016b05b316c85b516c45b616e45b716e05ba16f7fff16ec5be16f05bf17005c1170c5c517245c217105c717205c6172c5ca17305cd17405ce173c5d117485d5174c5d717605d617505da17645db177c5dc17785e017845e517745e2178c5e410c01bffffc5e717a85e617a05e917b85ec17bc5ed17c05eb17c85f517cc5f117d05f617dc5fb17e85f817e45fe1808601fffc5fc17f4600182060317fc604181860e1814607182460f183460b184060a18306121844616185061318606151868619186c61e185c61c187461f1880621188c6241888625189862818a862710c41c018a7fff18ac62c18c462e18c063218bc63718b463618d463318d063918e063d18e863f190c63c18ec63e1907fff190864819146401910646191c649192c64a1930650195c64e193464f1944654194865319606561964655197065a1978661197c65b1974664198c660199466619a866719a466219b066b19b866d10b81bd19bffff19c866819c067519d067319d867919e067719e867b19f467f19f068019f86821a046841a0c6851a186891a1ffff1a2068a1a2c68c1a3c6931a3468e1a446901a506951a5c6921a586981a6469f1a7069d1a8469a1a8069b1d506a21d5c7561d547581d687531d6c7591d7c75e1d7075d1d807611d8c6a310c81c11d907621d9bfff1d947671da87681da476d1db876c1dac76f1dc07711dd07731dc87761dd47771dec7781de7fff1e0077c1df47821df87871dfc7811de87831e187851e107881e287891e3078b1e3478e1e3c7901e447951e4879a1e507961e4c7991e6c7981e7879c1e5c79d1e7c7a11e807aa1e8c7a21e9069e10b41bcfffc7a61e9c7a51ea47ab1eb07ad1ea07af1ec47b01eb87b21ed07b31ed47b71ee07b91ee87b61eec7bf1ef47bc1ef87c01f087c11f107c71f147c6fffc7c31f207ca1f247cb1f347cc1f387d21f5c7d11f407cf1f547d31f587d91f507da1f607db1f747de1f7c7dc1f847e21f807e31fa47e41f9c7e51f98671100018ffffc7ea1fb07eb1fb47e81fbc7f11fb87f41fc87f01fcc7f51fdc7f91ff47f61fe87f81fec7fe1ff07ff20048002008805fffc804201880f201c808200c80a2034809203080b20388102044812204c814206c81c205881e20548172064818206881d2088823207c824209882520a882020ac827208482920b46a510d01c3fffc82c20c082e20bc83120a083520c883320d883420f483820ec83720f083f20e8839210084120f8844211bfff212084321088452124847212884b213084f213484e21448502154853214885421588582168857216485b217485c218485e217c860218c86221908652198869219c86a21a086d21b086b21b86a410cc1c221bc870fffc87121c887321d087521d887721e087b21e887d21f087921fc8812200882221087e2214883221ffff22188882228889222c88c223888f22348912248896224089322548972250898226489a227489b228089e228489f229089c22888a622a88a5229c8a922a08a322b08ad22ac8ae22c88af22c06a810dc1c622d3fff22d88b122ec8b322dc8ba22d48b923008bc22e08bf22f48c222f88c423148c323048c6231c8cb23288c8fffc8c923348cc233c8ce23408d1234c8dd23508d9235c8d523588d8236c8da23488dc23788e123808df23888e4238c8e623948e723a08e923ac8ea23b08ed23b88f023c48f523dc8ef23d86a610d41c423c88f323d08f8fffc8fa23e48fb23fc8fc23f88fd240490024109032408905241890a2420907242c9092433fff244090e243490f245091324489112454919245891727189c527109c8271c9c927289cd272c9cc273c9ce27409d127509d327589d227549d727689e027609db27649dc27789dd27849e2246c6aa10e41c8fffc9df27989e327949e727909e927ac9f027a89e827b09ee27b49f127bc9f227cc9f427d49f627e89f727f09f8fffc9fb27e49fe27f4a0528009ff2804a032808a042818a08281ca092838a11282ca0a2830a0f2834a122840a132854a142858a19285ca1a2860a1c286ca1d2878a1f2880a212898a2224746ac10ec1ca28aca23fffca2428a4a3028a0a25289ca2c28a8a2d28bca3428b8a3628c4a3228cca3a28d4a3728e0a3928f4a3cfffca412908a3e28fca3b2914a462910a472934a492900a432928a48292ca4c2938a4f2944a55294ca582940a562948a5b2968a572974a542978a5c297ca602964a61298ca622994a6624786ad10f01cbfffca69299ca6429a0a6a29aca6d29b0a6e29c8a7129bca7429c0a7629cca7529dca7829e8a7b29e4a7c29f7fff2a00a8229fca842a04a8529f8a832a18a892a28a8d2a1ca882a2ca8c2a38a8f2a48a952a4ca902a58a912a60a972a64a9b2a68a942a70a9d2a78aa02a84aa42a9ca9f2a8caa82a88aa524606a710d81c52aabfff2aa4aab2ab4aa62ab8aaf2ac8ab12ac0ab52accaac2ad0ab62adcab82ae4aba2aecabd2b04abc2b08abe2b03fff2afcac32b18ac42b14ac72b20aca2b2cac92b34acc2b38acf2b4cad02b54ad62b44ad42b78ad72b60ad92b6cad22b68add2b70adf2b80ae32b84ae22b94ae42b9cae82b98aea24686a910e01c72ba4aeb2bb3fff2bb4af02bbcaf22bc4aee2bccaf52bd0af82bd8af92be8b012bdcafb2bf0afd2c00afe2c0bfff2c0caff2c10b062c30b082c14b0b2c24b0d2c1cb0e2c3cb102c28b182c44b132c48b142c54b162c64b172c70b1a2c7cb1d2ca8b1b2c78b202c8cb242c98b2c2c84b222c9cb2b2cbcb2524706ab10e81c92cb7fff2ca4b282cb8b302cd0b312cccb322cd4b362ce0b3a2cdcb3b2cf0b392cf4b402d04b3e2d14b432cfffff2d10b532d20b422d1cb492d18b4b2d38b4d2d30b4a2d44b542d3cb502d48b552d58b572d60b592d68b5c2d7cb602d6cb5d2d84b5e2d88b632d90b672da0b6d2d94b692db8b662dc0b7124806af10f81cd2db0b72fffcb6f2dd0b6a2dd4b782dccb762dacb772decb792de8b7d2df0b7e2dfcb802e0cb842e04b862e17fff2e1cb822e24b8b2e20b8a2e30b8d2e38b912e3cc3530d8c3730e4c3c30e8c3b30fcc3830f4c3e3108c453104c433100c44311cc493128c483118c4c3134c4e3144c4f312cc503148b9224846b010fc1cefffcc56315cc533154c583170c543174c593168c60316cc5f3178c623198c63319cc643194c6a3184c6b31b3fff31a4c6d31d4c6e31a0c6f31c4c7031c8c7331dcc7831d0c7931d8c7a31ecc7c31f8c803204c8231f4c7f320cc843218c85322cc893220c8a321cc8e3230c8f3244c8d3240c933254b90247c6ae10f41ccfffcc973248c983250c9b3268c9e3270c993258c9f3274ca13288ca0328cca43298ca5329cca932a0cab32abfff32b0cad32b8cb032bccb132cccb232d0cb532dccba32e0cb932f0cb632f8cc032eccbf330ccc132f4cc43314cc83308cca331ccc6332ccc9333cccc3344cd23338cd03350cd33334b94248c6b211041d0335bfff335ccd53368cd83364cdc3374ce03378cdf338ccdb3384ce43388ce5339cce633a4cee33a0cec33abfff33b4cf233accef33c0cf333d0cf633dccf833e4cf533eccf133f0cfe33f4cfa33fcd003404d023410d08340cd053418d0b341cd093428d0c3434d0f3444d0e3448d183454d10344cb9624946b4110c1d23453fff345cd193458d1d3470d1a346cd1f3478d223480d21348cd263494d2434a0d29349cd2b34b0d2e34c0d32fffcd3334bcd2a34d4d3434b4d3134d8d3734f8d3834e8d3d34ecd3f34f0d4034e4d423504d493510d45350cd4b3518d473534d503520d4a353cd4c3538d513548d533554d543558b9324886b111001cf3563fff355cd5d3568d59356cd5e357cd5c3584d60358cd643588d66359cd6535a0d6b35a4d6a35b4d6c35c7fff35bcd7235b8d7035d0d7535d8d7335dcd7835e4d7c35f4d7b35fcd7a3608d8335f8d803604d843618d873614d88362cd8a3630d8d3624d913638d93363cd903664d923650d953658b9524906b311081d1fffcd9b365cd983674d9a3670d9e3680da3367cda13690da53698da2369cda936a8dac36b4da836b8dab36bcdb0fffcdb136c8db436d4db636ccdba36f4dbb36dcdb836e4dbc36fcdc13708dbe3714dc33700dc7372cdc43728dc93718dc83730dcf3738dd23734dd03744dda374cdd63750dd5375cb98249c6b611141d4fffcddb3764dd83770de33778ddd3780de53790ddf3788de6379cde83784de937acdec37a8df137b4df237c3fff37b8df337e4def37d0df537d8df737e0dfa37f0dfd37ecdfe3800e043804e02380cdff3818e05381ce093a98ea83aa4ea73abcead3ac0eaa3ab8eab3ab0eb13ac8eb73acceb53820b9724986b511101d33ad0ebbfffceb83ad8eba3ae4ebc3afcebe3af4ec03b08ec13b0cec43b14ec63b20ec93b28ecb3b34ecf3b30ec7fffcece3b40ed13b48ed33b50ed83b68ed63b54ed73b70ede3b64edb3b7cee03b74ee13b90ee23b98ee33b9cee83b94eea3ba4eec3bc4eee3bbceeb3bccef53bb4ef23bd0ef0382cb9a24a46b8111c1d63bdcefafffcefb3bd8ef83bfcef93c00efd3bf0efe3c18f013c08f043c0cf053c1cf0c3c24f0f3c20f0d3c2cf0afffcf0e3c50f103c4cf153c44f1b3c58f173c60f1a3c48f1c3c64f1e3c7cf1d3c80f243c84f233c88f263c94f293c9cf2a3cacf283cb0f2e3cb4f343cc0f2f3cc4f323cccf383834b9c24ac6ba11241d83cd7fff3cd8f413cdcf393ce8f3e3cecf3c3cf4f3f3d00f483d14f423d0cf443d24f463d1cf4a3d30f4b3d37fff3d40f4e3d3cf513d48f543d4cf563d54f583d5cf593d68f5b3d74f5c3d78f5f3d80f623d84f633d90f653d9cf663da4f6b3da8f6c3db4f6f3da0f6e3dc0f723dd0f713dd8f773844ba024bc6be11341dc3de0f793dccf7dfffcf753df0f7f3de8f7e3e00f813decf823e10f853e28f863e0cf873e2cf893e30f8d3e23fff3e3cf8e3e40f913e48f933e50f953e58f973e60f9b3e70f993e74f9a3e78fa13e80fa23e7cfa43ea0fa53e8cfa73ea8fa93e98fab3ebcfad3eb0fb23eb8fb03ed0fb13eccfb83830b9b24a86b911201d73ed4fb93ed8fb7fffcfba3ef0fbe3eecfbf3f00fbd3f10fc13f0cfc23f18fc93f14fc73f34fca3f20fcf3f44fcb3f3bfff3f40fd23f4cfd43f30fd83f54fd63f70fdd3f64fd73f78fe43f68fe33f7cfe03f84fe23f6cfe63f94fe83f9cfeb3fc0fea3fa4ff23fbcfec3fb4fee3fc4ff43fccff63840b9f24b86bd11301dbfffcff73fd4ff93fe0ffa4008ffc3ff8ffb3ffd0004004ffd40110034015009401d0134019008404500a402d00c4037fff4049014403901040550174065016406901d403d018406d023407101e407d02140910254089026409d02040a502c40a102e40a903040b503140bd02b40c903440cd0353850ba324c86c111401dffffd03940e103740e903b40d903c40f903d41050404111042411903f410d048411d045412504a412d04c413504ffffd054414104e414505341490574155056416105b4171059417905d4169060418505f419106341950624199069419d06b41b106a41a106e41bd07141c906d41c107441d50733858ba524d06c311481e141e3fff41d907a41dd07941f508141f107e421d0824215118446511a445d11b4475125447111f448911e448ffff44811274485126449112844ad12a44a512e44b112f44c113344d112d44e113144dd13244d913944d513b44e914544fd13c44f913d450114145111424519147450d148452507b3828b9924a06b711181d5452d14c454bfff452914d453d14e4545150455515345511574559159456115e457d15a457115b4581163457516445851624597fff459916a45a516745ad16845b116e45bd17045b517145c917445d917545cd17a45e117745e517b45f518045f117e460517f460d18446091864615188461d0833848ba124c06bf11381ddfffd189462d18f463118a464118d464519646391924651195464d198466d197466519c467519e46691a1467ffff46891a0468d1a6469d1ac46911a546a91a846b51ab46b91a946bd1b046c51b346d11b546c91b646e11b746e51ba46ed1bd46f11be47011c146fd1c2470d1c447191c5472508f3878bad24f06cb11681e9471ffff47211ca472d1ce47411cf47311d147511d247591d747551cd474d1d847711da476d1d9477d1dd47851e0fffd1e2478d1de47911e547b51e747991eb47a11ea47a51ec47c11f147c91f547bd1f647b91f447dd1f847f11f347e51fa47ed1fd47f920247fd2004811201480d20748250863854ba424cc6c211441e0fffd20a4821206481520b484120c483520e4849215485120f4865211484d21a486d21c48752164861220485d21e488922bfffd225487d2234891226489d22148a122948a922c48b922f48b523048cd23148d123248d523648dd23848e923948f124048ed23d490523e48fd2424911245490d088385cba624d46c4114c1e24923fff491d249491924c492924b493924d49492514941253493d254495d25849692564971255496525b4977fff497d260498525e498d26549a126249ad264499926a49c526749c126949b526f49b126e49d127249dd27349d927849d527949ed27a49f527c4a0127f4a0528249f92844a0d084384cba224c46c0113c1de4a1ffff4a152864a2128d4a2d2894a3928f4a292914a312904a492934a512994a592954a5d2984a7129a4a6d29dfffd29e4a7d2a14a8d2a44a892a54aa12a04a9d2ad4aa52a64ab12ab4aa92ae4ac52b04ac92af4ad52b34ad92b84af12b44add2b94ae92bd4af92bb4afd2c04b052c34b110893860ba724d86c511501e34b0bfff4b152c64b1d2c84b252ca4b392cb4b3d2cd4b492cc4b452d34b412d44b592d54b5d2d94b612da4b6d2dd4b792dc4b7d2e04b87fff4b892e34b992e44b952e84bad2e74ba52ea4bb12ef4bb52ee4bc92f54bd138a4be12f74bcd3884bd92f94e2d38d4e313894e4138f4e593934bc107f3838b9d24b06bb11281d94e45394fffd3954e393974e613994e4939b4e7139d4e693a14e793a04e7d3a24e8d3a54e913a84e993a74ea7fff4eb53b04ea93ab4eb13ae4ed53b24ec53af4ed93b34ed13b74ee93b84ee53bb4ef13be4f013bd4efd3c14f0d3c64f093c44f213c54f1d3ca4f253cb4f313cf4f413cd4bed08a3864ba824dc6c611541e44f453d2fffd3ce4f4d3d44f553d64f5d3d94f7d3e14f613db4f753e24f693de4f8d3dc4f813e64f913e84f97fff4fad3e74fb13e94fb53ea4fb93f14fc93ef4fcd3f44fd53f04fdd3f64fe13fa4fe53fb4ff53fc4ff940050053ff500940350114055019407502140a502540e503d40d4be908c386cbaa24e46c8115c1e6502d40c50454125041413fffd4145059419505d415506141a507541f5071421506d420508941e509d423509142650a7fff509542a50a142b50b142e50bd42d50c943150c143350d943450e143750d543950e943c50ed43e510943d510143f5111441510d4455121446511d44a512544b4bf108b3868ba924e06c711581e55133fff513544e513d45251414515151453515545851594575175459518545c516945f517945b51914605189463fffd46d519546651a146951ad46a51b146751b947151bd47051d147651c947351e147a51d547b51dd47951f147d51f947f520d48452054825201487522548852314854bf508e3874bac24ec6ca11641e8fffd48b5219490522948d524948e524d48f524549552514975259498526549b526949c527549f52794a1528bfff52814a552914a3529d4a652a54a852b14aa52ad4ae52c94ad52c14af52cd4b152d54b652e14b452e94b952dd4bb52f14bd52fd4be53114c153094c653014c353154c74c05090387cbae24f46cc116c1ea532bfff53314c9532d4cf53214cd53394d053454d453614da53494d553714d6536d4d9534d4dd53854e2535ffff53814de537d4e353914e5539d4e653a54e853ad4ec53c14ef53b94ea53c94f153b54f553dd4f453cd4f853e94f653e54fb53f54fe53f14ff5405502540d50454015054bfd0923884bb024fc6ce11741ec5419508fffd50a542550c5435507542d50e543d51054455145449516545551354615195469517547151b5475520fffd51f548d52154795245489528549552b549952a549d52954b152d54c153154b953254bd53354d153954d553854d953754e953b54f953d54f1540550553f55095444bf908d3870bab24e86c911601e75519545fffd548552554b551d54c550d54a553954d5549550553d5545545553555d55555655565569558557155bfffd55e5575560557d561558d56855a95645595566559d56955b556c55ad56e55bd57055c557457e957257e55fc57f55ff57ed60158155fe5801602580d60658115764c01094388cbb225046d0117c1eefffd6085825607583160a582d60d584960f58396115841615584d616585161a585d6185871619587961b5877fff587d62058856225895623589162c589962958b9628589d62a58ad62d58bd63158cd63058d963458d563258e163958dd63b58f163a590163d58fd63e591164359215774c0d0953890bb325086d111801effffd64559056425919647592d649592964e5931650593564f5945652594d6545955656595d659596d658597165ffffd661597565a598965e598d660599566659a5668599166759a966b59b166e59c166d59bd67159c967659d167559cd67859dd68259ed67959fd67a59f167e59f55734c090913880baf24f86cd11701eb5a07fff5a016855a196875a316845a0d6885a2568a5a2d68e5a416925a3d68d5a456935a516965a616975a57fff5a6569b5a6969d5a7169e5a896a05a7d6a35a856a55a9d6a65a916af5aa56ac5aa16aa5ab56ae5ac56ab5ac96b65ac16b35add6b85ad16b55ae56ba5af56be5aed5784c190963894bb4250c6d211841f05afffff5b016c15b096bc5b116c35b296c55b196c75b256cd5b216ce5b416cf5b456cb5b4d6cc5b5d6d65b4bfff5b516dc5b556db5b616d95b696de5b7d6dd5b856e35b916e05b896e55b9d6e65ba96e95ba16ec5bad6ed5bb96f05bbd6f15bcd6f25bd56f45be16fb5bdd6fa5bd957c4c2d09a38a4bb8251c6d611941f4fffd6fc5be56fe5bfd7055c057025c016fd5c1d7045c0d7065c317085c297095c3970b5c3570f5c4d7105c47fff5c517125c557175c617195c697165c7171b5c7571f5c857225c817235c797245c957285c9972a5c9d72b5cb57295ccd7315cb17305cbd7375cc972e5cd57345cd957e4c3509c38acbba25246d8119c1f65ce3fff5ce97395cf973b5cf573c5cfd7415d017425d0d7465d2574a5d157445d2174d5d1d74f5d2d7515d33fff5d5d74e5d417555d497545d4d7565d617595d6d75a5d7d7605d7175d5d797615d897635d957645da97675da17695d9976b5db576c5dc176f5dc57745db97735dd557d4c1509b38a8bb925206d711981f5fffd7765dc97785de57775ded77a5df577c5df97805e057825e1177f5e0d7855e1d7895e197885e2978c5e2ffff5e3578e5e497945e4578f5e4d7905e5979c5e557975e697985e6579b5e8d7a05e797a65e757a15e7d7a45e897a85e957a75ea97ab5eb97a95eb17ad5ec17af5ec957f4c3909d38b0bbb25286d911a01f7fffd3075ec57b35ee17b45ed57b75ee57b65eed7ba5ef57be5f017bc5efd7c45f057c25f0d7c75f197c95f2130cfffd7ca5f417cc5f2d7c55f397cf5f357d15f517d65f557d85f497da5f5d7db5f657e15f797df5f757dc5f897e55f817e45f9d7e35fa17e961b97ee5fb57ef5fcd5824c450a038bcbbe25346dc11ac1fafffd7f061ad86c61a986f61b587261c187161d187561cd87861ed87761d987961f187a61f988061f58826207fff61fd8856219887620d8886225884622988d623d890622d88c624988e624589362518966255897626189a626d89c627589962798a0628d8a1629589f62898a45fc55804c3d09e38b4bbc252c6da11a41f8629ffff62998a862a58aa62b98ab62b18ad62bd8b062d18b262d98b362c58b862d58b762e58ba62ed8be62f58bcfffd8c562fd8c163018c463258c363218c263418c663358c763298cc633d8ce632d8d563458d2635d8d8634d8dc63518d663658db63758df638d8da63798e15fd55844c4d0a238c4bc0253c6de11b41fcfffd8e563818e2639d8e463998ea63a18e963b58ec63b98eb63c18f263c58ef63d18f563cd8f763d98f963e18fa63fd90163f18fb63fbfff63f5903640190264119076415906642190a643590c644190b642590e643d9116449914644d916645d9186455919647191b647591a5f4d5624bc5080383cb9e24b46bc112c1dafffd91f648191e6485922648d9246495926649d92864a592c64a992d64bd92b64c192e64c593364c993964d593664e3fff64e993764ed93c64d193d650193f650594364f9946650994565259486511947653194e652994f655194b65359506545955654d952655995765659585fd95854c510a338c8bc125406df11b81fdfffd95b656995c657595f65799606585962658d9646599965659d96965a196a65ad96d65b197065c597365bbfff65bd97565c997765d997465e597a65e197c65f997d65ed97f660d981660198466259886609985661d986662998c663598e664d98b6641994664598f665d9925fc95814c4109f38b8bbd25306db11a81f9fffd996665599b666199e666599a667599f668199c66859a266959a366919a766a99a666a19ab66a59ae66b19affffd9b166c19b366b59b266d19b666d59b766e59b866e99bc66ed9bf66f59c067159be67059c867119c267199c7670d9ca67319c9672d9ce67499cf67359d05fd15834c490a138c0bbf25386dd11b01fbfffd9d767459d367559d467599dd67619db67659de67719da67919df67959e067859e2678d9e6679d9e867a7fff67a99ee67ad9ec67d59ed67c99ef67c19f167d99f367dd9f967f19f467e19fb67fd9fa67f59fe6801a01680da026811a076821a056829a06682da0c6825a0d5fdd5864c550a438ccbc225446e011bc1fefffda116839a106849a0f684da146855a1a6865a18685da1c6859a1b687da1e6875a206889a21688da256893fff6899a2768a1a2b68b5a2968b9a2a68b1a3068c9a2f68c5a3568cda3768d9a3468f1a3868eda3968e9a4068fda3d68f9a41690da426911a48691da4a6919a4c5fe55884c5d0a638d4bc4254c6e211c42006915a4e6925a4bfffda4d6945a526959a4f694da506961a556951a5f6965a5a6981a646985a65699da5e6b6da62698da66fffdadc6b7dadd6b89ae06b79ae66b8dae46b85ae56ba1ae76ba9aed6ba5af06bd1af16badaec6bb9aef6bddaf26bd5af36be1af66bf5afa6beda695fe15874c590a538d0bc325486e111c01fffffdaf96c01aff6bf1afe6c05b026c0db056c11b076c25b086c29b0e6c31b0b6c19b0f6c35b106c4db116c49b14fffdb156c5db166c61b196c69b1b6c71b1e6c7db1d6c81b216c89b236c91b256c99b276ca1b2e6ca5b2a6cadb2c6cc1b2d6cbdb366cc9b356ccdb346cdda685fe95894c610a738d8bc525506e311c8201fffdb316ce1b396ce9b416cedb3d6cf1b3e6cfdb426d0db446d01b476d15b486d19b496d35b4a6d2db4c6d3bfff6d41b526d3db516d4db546d55b566d61b576d65b5b6d69b5c6d75b5f6d79b616d81b626d91b666d8db656d9db686da5b6a6dadb6f6db1b6d6dc5b6e6dcda6b5ff158b4c690a938e0bc725586e511d0203fffdb726dc1b756dd9b776df1b7a6dd1b7d6dedb786dfdb796df9b826e05b806e15b846e19b886e0db8d6e29b89fffdb876e31b8b6e39b906e3db916e49b936e51b966e69b956e65b9d6e5db986e71b9e6e6db9f6e81ba36e85ba46e99ba26e9dba56ea9bae6ea1bb06ea5a6a5fed58a4c650a838dcbc625546e411cc202fffdbad6ebdbab6ec5bb36eb1bb26ed9bb46ed5bb86eddbbb6ee9bbc6ee5bc06ef5bbe6f09bc36efdbc46f05bc56f1bfff6f1dbca6f21bcb6f25bcf6f31bd06f35bce6f45bd46f4dbd26f61bd56f69bd76f59bd96f81bdb6f71bdd6f79bdf6f85be26f8dbe46f9dbe86f95a705ffd58e4c750ac38ecbca25646e811dc2066f9bfff6fa5bea6fadbec6fc1bed6fc5bee6fbdbf36fc9bf56fd1bf66fddbf86fe9bfc6fedbf96ff9bfd6ffffff7001c01700dc067011c027015c097029c0b7031c0d703dc087039c12701dc137041c147055c167045c177065c187069c1c7075c1f7079c1b7081c217089a6d601d5964c950b4390cbd225846f011fc20efffdc237091c257099c28709dc2a70a5c2c70adc2e70b5c2f70c5c3070c9c3470cdc3570e5c3670ddc3e70e1c3a70f3fff70edc3f7101c4170f5c427111c43711dc4a712dc467125c487115c4c7135c4f7145c4e7159c50714dc577151c527165c55716dc587169c5e717da6c60215974c990b53910bd325886f1120020f7173fff7181c5d7185c697191c667195c62719dc6371a1c6a71adc6d71b1c6e71bdc7271c1c7371e1c7171d7fff71d1c7671ddc7971f1c7a71edc7d71f9c7f7201c81720dc847209c867215c877225c887229c8e7235c8b7241c8c7251c92723dc91724dc9c7259c987255a6f5ff958d4c710ab38e8bc925606e711d8205fffdc977265c9a726dc9d7279ca07289c9f7291ca37285ca67295ca772a1caa72a5cab72b1cad72b9cb472bffff72c5cb072d5cb672c9cb772cdcb872e5cba72edcbc72f9cbd72fdcc07305cc2730dccf7325cc47329cc6732dcc57341cd1734dcd67349cd77351cd87369a7760195954c910b33908bd125806ef11f820d7357fff7365cdb7371cdd7531d4f7381d4d7545d507539d52754dd567551d557561d5f7565d57756dd5a7571d5e7575d647583fff758dd627595d6675a1d6b759dd6975b9d6c75bdd6d75c9d7375a9d7175d1d7675d5d7075ddd7b75e5d7c75e1d7e75f5d8075fdd837389a71600158f4c790ad38f0bcb25686e911e0207fffdd817611d897609d86761dd857635d8c7621d8e762dd8a763dd907645d957649d947661d96765dd99766bfff7671d9b7675da17679d9f7689da07691da37699da8769dda976adda576b5daa76b9daf76c5db076c9db376d5db476dddbb76e5db876f5db676f9dc07385a7a60255984c9d0b63914bd4258c6f2120421076fddbafffddbc7709dc4770ddc67705dcc771ddc97721dd1772ddca773ddcd7739dd07749dd47755dd6774ffff775ddd87775dd97785dda778dddc777dddb7791de77799de87781de577adde977b1de277a9dee77b5def77d9df277c5df077d1df577cddfa77eddf873a1a79602d59a4ca50b8391cbd625946f4120c21277e5dfc7805dfefffddfd77fde007811e057821e037809e077819e097831e0a7839e13783de0b7845e157835e12785ffff7865e147869e18786de207859e22787de1c7879e247875e237885e257899e2778a9e2b78b5e2c78b9e2878c9e2f78d1e3178c1e3378d9e397379a78603959d4cb10bb3928bd925a06f7121821578dde3578e1e3afffde3b78f1e4078f5e3e7911e3f790de467905e477925e457921e4a7931e4d7939e4f7943fff792de547945e52794de557959e577965e587969e5d7971e5e7981e62797de61798de687991e657999e6779a5e6a79ade6e79b1e6d79c1e6f79c5e7373a5a7b60295994ca10b73918bd525906f3120821179c9e7579dde7679ebfff79e1e7b79e5e7d79f1e7e79fde817a09e847a0de807a15e877a19e887a29e897a2ffff7a31e8e7a3de907a45e947a4de957a49e9a7a59e997a6de977a61e9f7a71e9d7a79ea07a85ea27a9dea37a95ea47aa1ead7aa5eaa7ab1eab7ab9eb173a9a7c603559c4cad0ba3924bd8259c6f61214214fffdeaf7ac9eb07ad5eb47acdeb67addeb87ae5ebb7af5ebc7ae9ebe7b01ec17b19ec47b0dec27b1dec57b21ec97b2ffff7b31eca7b35ecf7b39ed47b41ed27b45ed37b55ed67b5deda7b65edc7b75ee07b79edb7b85edf7b95ee27b8dee67ba9ee77ba1ee97badeed73bda7f607d5ae4cf50cc396cbea25e4708125c2267b93fff7bb1d017bbdef07bb9ef27bcdef47bd5ef77bd9ef97be9efb7be1efe7c01efc7bf5eff7c05f047c0bfff73adf037c15f0e7c19f077c21f0b7c31f097c3df0d7c41f117c4df127c51f157c61f177c65f167ca1f1a7c71f1b7c81f1d7c89f277c91f217c7df2b740da9060855b04cfd0ce3974bec25ec70a12642287c79f2afffdf2d7ca5f2c7cbdf2e7cc9f307cc5f337cddfbd7cd1fbe7efdfc27f01fc37f11fc17f1dfc67f17fff7f21fc97f29fcb7f39fcc7f3dfcd7f51fd07f4dfd17f49fd57f59fdb7f5dfd97f61fdd7f85fe47f71fe07f69fe27f7dfde7f8dfe57fa1fe67fa5f3873b5a80603d59e4cb50bc392cbda25a46f8121c216fffdfea7cd9fec7f9dfef7fadfee7fb5ff77fc5ff47fc1ff27fd9ff37fe1ff57fe5ffa7fedffd7ff1ffe7ffffff8009f358002001800e00480160078022009803a006802e00c802a011803600f80420128056013805a0188052017807201a806e01f806601e8075f4173c5a81604159f4cb90bd3930bdb25a86f9122021780820218093fff8096022808e026809e02f80ae02980b603080aa02880ba03280ce02c80c603480e203580dbfff80e603780ea03c80ee03f80fa03d8102041810e044810a0478116046812204d812604c812a04e812e04f8146050814a0568162055814e0578165f3a73b9a7d603159b4ca90b93920bd725986f512102138153fff816a05d817e05c8182061818a05b818e065819205e819a06781a206981aa06b81b206e81ca07081b606ffffe07381da07481de07181d607a81ee07981e207c820207f820607e81f6083820a0858212086821e088822a089823a08c822e08d824a0918241f407411a9260895b14d010cf3978bed25f070b1268229fffe08f825209382560978262096827609b8272099826a0a182820a2827a0a5828e0a6827e0a4829e0a982abfff82a20ab82b20ad82be0ae82ca0b082ce0b182d60be82d20b682e20bc82ea0b782e60c182f60bf83020bb830e0c5831a0c2831e0c983220ca8311f3b73c1a9160815af4cf90cd3970beb25e87091260227fffe0cb83320cd833a0cf83420d183560d6834a0d7834e0d483620d9836a0dd837a0dc836e0e0837e0e28387fff838e0e583920ea839e0e683a20ec83c20e983ae0ed83ba0f383be0f183ca0f583da0f983de0f883d20fb83fa0fa83f20fd83fe10284021038411f437421a7e60995b54d110d33988bf1260070f127822dfffe105841e101841a108842a10b842610d843a1138432110843e1118452112845e115845a119846e118847611efffe11c8482122848611f849612784a2124848e12684b211a84a612e84aa12b84b612f84c613284c213384d213584da13884ea13f84de13984edf4273c9a8360495a14cc10bf3938bdd25b06fb1228219fffe13c84f613e8502141851a143850a1448522149852a147852e145853614c853e153854a150855a14e8552155fffe1578546158856615a857615e858215b857e1648572161859e162858e16585a2169859a16d85ae16e85be16c85aa17085c617285d217385d5f447425a93609d5b64d150d4398cbf22604710127c22efffe17885da17a85ee18185de17f860e18285f2180861218585e6187861a188862618a863e18b8632190863618e8647fff8652193864a196865e195866a199866e1a8867a19d867219f86821a1868a198868e1a486961a686b21ab86b61a786c61a986d61b386c9f477409a94608d5b24d050d0397cbee25f470c126c22a86d21b7fffe1b886e61b686f21ba86f61bb86fa1bf872a1c287021cc872e22f873a23088d623288ce22e88d2236fffe237873e23188e623a88ee23c88f623888fa23f891624289022488912241891a243893a24b891e24a892624c893624f894225289462548735f457415a9660955b44d0d0d23984bf025fc70e127422c8743fff895a2558966258895e253896e25a897225f897a25d8986260898e264898a268899626689a626a89b3fff874626789ae26d89ba26f89ce27089ca27489de27189d627889e627a89da27c89fa28089ee28389f62818a0a2858a1228689fe2898a2228a878df497441a9860b95bd4d310db39a8bf926207171298235fffe2878a2e28d8a4228c8a3e28e8a4e2918a4a2958a522978a6229a8a5a29b8a722998a7e29d8a8e2a18a8bfff8a962a08a7a2a48a9a2a78aa62ac8aa22aa8ac22ab8aba2b38ad22ad8ac62af8ada2b58aca2b78ae22bb8aea2bc8ae62be8af62bf8b022c187a1f4a7419a9560915b34d090d13980bef25f870d127022b73b22c28b17fff8b0e2c78b1a2c48b262c88b2a2cb8b362cf8b3a2d08b462d38b322d48b5e2d58b4a2d68b61d078b822defffe2d98b762db8b6a2dc8b862e28b962e38b7e2e78ba62e88b9a2e48baa2ec8bba2eb8bbe2ed8bc22f18bce2f68bca2f58be22f4874df4873d1a8560515a34cc90c13940bdf25b86fd123021bfffe2fa8bde2f98bee2ff8bf63028bf23008c0e3018bfa3078c163088c123098c1a30a8c2e30c8c3630e8c3ffff8c423118c4a3158c4e3178c623148c6631b8c723168c7e31a8c823218c7631e8c8a3238c923268ca23258c9e32a8cae32c8ca632f8cc232e8799f467429a9960a15b74d190d53990bf32608711128022ffffe3328cb63318cd63348cda3338cde3398ce233a8cf233b8cf63408cfe3418cfa3428d123458d0e3468d1e34c8d223498d2ffff8d3634f8d3a34a8d463508d4e3558d5e3568d4a3548d6235a8d6e35d8d7a3608d863598d7235f8d8a3678d9a3638d96368870df4b7395a74600d5924c850b038fcbce25746ec11ec20a8daffff8da63648daa36c8db636e8dbe3718dd23708dca3738dd63798dda3778dea3788dee37f8e0637d8df237efffe3828e023858e0e3848e2238c8e1e3868e2a38f8e2638b8e3a38d8e423928e463948e5639c8e4e3978e6a3968e623998e763a18e6e39e8791f4c742da9a60a55b84d1d0d63994bf4260c7121284230fffe3a0879e39f8e963a28e8e3a68e923a88ea63a78eaa3ab8eb63af8eda3ac8eba3b18ec23b38ed23b58ecbfff8ede3b8874a3bc8ee63bd8efa3c18eea3c08eee3bf8f0a3c38f123c58f1a3c88f2a3c78f2e3ce8f263cd8f3e3cc8f463d28f4e3d48f5a3d587a5f4f746da9760e55c84d5d0e639d4c04264c72212c42408f77fff8f423d78f663dc8f6a3de8f6e3d88f7e3e08f8e3e18f923e28fa23e78f963ec8fa63ea8f9a3ed8fba3eb8fc63f68fc3fff8fca3f38fde3fb8fbe3f48ff63ff900e3f88fea40290023f98fd63fc8ffa4019012405901a408902640c901e411903a40d8711f4e7399a7560115934c890b13900bcf25786ed11f020b875240a902e40f904bfff9042414904e41690564189066417907241a907a428908a425908e427909242b909a42d90abfff876242e90c242c90a642f90ee43390d644190f643e90f24a09152456927e4a192924a2929a4a392964a9929e4af92ae4a892c245987a9f597431a9b60a95b94d210d73998bf5261071312882317c99f257d37fff7d59f517d49f577d69f5b7d75f5e7d7df5c7d81f617d89f727dcdf747dd5f767de1f7c7de9f7bfffdf797d95f537cf1f237c29ef17b61ebf7a99e8d79d1e5b7909e297841df77779dc576b1d9375e9d6192ba4aa92c64ac92b64b292d645587adf777471aab60e95c94d610e739d8c05265072312c8241fffe4b492de4b992ce4b892ea4be92f24bd92ee4bf93024c193124c2930e4c793264c5931a4c893324ca932e4cdfffe4ce93424d393524d293464d5935e4da93664db93624d693724dd937a4e2937e4e093864e393964e693924e9939e4ec93aa4ee93ae4588795f7d7439a9d60b15bb4d290d939a0bf72618715129023393b7fff93be4f193ce4f693c24f493e64f793ca4f593e24fa93f64fc93fe500940e4fb94164fe9412508941a502fffe509942e50d943a507944250c943e514944e511942a512945a5159462519946e517948a521947e51c948251d947a523949a524949645787b1f8b7469aa960e15c74d590e539d0c03264872112c023ffffdf63949e52894a652a94b252f94ae52d94ba53494ca53794c253194ee53694d653994f653894ea53e9513fff94f253f7d9e5459502541950a543951a5479522549953e54b952a5509536553953a551954a555955e5569562554956655b956a55c957a45d87b5f8e7475aaa60ed5ca4d650e839dcc06265472412cc242fffe55d958255f9586562959e56395a256695aa56495a656d95ba57095c656f95ae56c95ca57495ce57895d657995ea576fffe57795fe57b95f257d960258296125819616583961a588963a587962658b962a58c963658f964e590964a59496565919662442875df6673d5a84604d5a24cc50c0393cbde25b46fc122c21a916bfff9676596966659b966a59c967e59e96825a1968a5a396925a596a65a696a25a796ae5ac96c65aa96b645b96cbfff96be5b396d25ae96d65b896da5b796e65ba96ee5be96f25bd96fe5c097065c3970a5c497165c797225c6972a5cc972e5cd974645c87b9f7f743da9e60b55bc4d2d0da39a4bf8261c716129423497425cf90fffff973a5d4974a5d397565d797625d9977a5d6976a5dc97925db97765df97825e1978e5e597b65e9918a5e6fffe5e8979e5eb97aa5ef97b25ee97c25f197ce5f497ca5f697e65f597ea5f797fe5f897f260098065fd97fa6039816604980a4408755f6473cda8260455a04cbd0be3934bdc25ac6fa1224218981e606fffe608982660b983660a9832611983e60e984e612985a615985e618986a610987661b9866622987261ffffe61e98826219896623989262798a662898aa62b98b262f989a63098ca63198d263398da63598fa63998ea63798e263b98f263f98f645e87c5f8f7479aad60f15cb4d690e939e0c07265872512d0243fffe644990264399226459906642991e64a992664b993264f993a650994a65799466549962655993665a9973fff995a6599976661997a662996e66099aa663999266799ae665999a66899a666d99c266c99ba66f99ca67199ce67799d667a99d267d99da45f87fdf8c7481aaf60f95cd4d710eb39e8c09266072712d8245fffe71099ee6809c4a7149c467139c567179c5a7189c6671a9c6e7209c7671f9c8671c9c7a7229c9a7259c927289caa723fffe7299cb67279cb272b9cbe7309cc672e9cd27339cda7329cde7399cd67389cee73e9cea73f9cf27429d027419d1273d9a0a4438759f6a73e5a88605d5a64cd50c4394cbe225c4700123c21e98bbfff99e667c99fa67f9a126819a0e6889a566859a1a6939a526969a5e69a9a1e6999a6269d9a7a69b9a73fff9a7e6a09ab26a69a26678997e64698b661497ee5e297265b0965e57e959654c94ce51a94064e8933e4b69d167479d0e7499d1a74b9a8646f87f1f8d7485ab060fd5ce4d750ec39ecc0a266472812dc2469abffff91866c8918e74c9d2a7489aba74d9d3e7509d3a7519d4e7529d5a7549d627559d6675a9d6e7579d726b0fffe75d91126a4907675e9d827619d7e7689d8a7639d966b19d9a7679daa7649dae7699db276e9db676f9dca7759dd27719dc27779a8a47c87f5f9274a5ab8611d5d64d950f43a0cc12268473012fc24efffe46d9dda6ad9dce7789de677a9df277b9df677e9dfe7809e0a7819e127839e167879e1a78a9e2678c9e2ffff9ad278e91167889e4a78d9e467949e4278f9e4e7959e627999e7a7969e6a79c9e5e79b9e7679f9e827a59e867a29e8e7a49e9e7a89b1a47287f9f90747daac60f55cc4d6d0ea39e4c08265c72612d42449a35cc7fffe68f9e9a7aa9eb27ab9a2a7ad9ea67b09eca7af9eba7b39eda7b49ec67b59ee27b79eea7b99eee6b29efe7bd73da6a9fffe7c09ef27be9f0a7c49f067c59f0e6b39f267c69f227c79f2a7cb9f3a7cc9f427cd9f527cf9f467d29f5a7d59a2e41f86b9f3d7331a5b5fa95794c210973898bb525106d311881f1fffe4709b1e7d79f4e7d89f667dc9f6e7da9f7e7dd9f7a7e19f827e29f927e39f9e7e99f9a7e59fa27ea9faffff9fb26cd911a7ed9fc27ee9fc67ef9fd67f29fe27f69fea7f39fd27f99fee7fca0027f79ffa7ff9ff6803a012805a006802a01a8089b2e46e8809f967495ab4610d5d24d850f039fcc0e267472c12ec24afffe80ea03e80ba05a809a03680aa056807a032810a046814a062817a066812a04e81aa07281ea076820a06ffffa07e821a08e822a092826a096827a0aa828a0ae82da0a682ca0ba832a0be830a0c6834a0ce835a0da837a0e6838a0ee83aa0fa8429b7e474880df917489aae61015cf4d790ed39f0c0b266872912e02479a961c8a0f3fffa0f6846a0fe841a102844a11e843a11684ca122849a12a84ba13e850a136853a13a852a1526c5a1461f2a15ffffa156856a16285ba17285aa17a859a17685fa182862a186863a1a2865a19a864a1ae86aa19e869a1b2871a1b686e9aa24348719f557391a7360095914c810af38f8bcd25706eb11e8209a1be870fffe872a1d2873a1da875a1de879a1e287da1ea87ca1fa87fa1ee883a202885a212882a206889a21bfffa22288ca22e88aa24a887a23a894a23688fa26e893a242895a246896a25e898a26689da27289ea28289fa26a8a1a2928a3a28a8a59b324718815f94748dab261055d04d7d0ee39f4c0c266c72a12e4248a29a8a7a2a3fffa2c68aca2aa8a9a2ae8ada2ba8b0a2be8b2a2ce8b4a2da8b5a2de8baa2ee8bda2e28bca2e7fffa2fa8c3a3028bfa3068c2a3168c6a3228c4a32a8c9a31e8cba3328cea3368d2a33e8d4a3568d6a3428d3a35e8daa3628d9a36e8dc9b264758805f937491ab361095d14d810ef39f8c0d267072b12e8249fffe8dda37a8e0a3868e2a37e8e3a3928e6a3968eaa39e8e8a3a68eca3ba8f0a3ae8efa3ca8f3a3b68f4a3d68f8a3dffffa3c68f6a3e68fca3ea8ffa402904a416908a41a909a42a90ba41e90ca44e90da446912a43a910a43e916a45e91da4569199b4646087bdf7e7435a9c60ad5ba4d250d8399cbf62614714128c232fffe91e9b7a91a6ac6920a46e921a48e924a49a91fa48a929a612982a606985a60e987a61a988a62a989a62e6cefffda9fa4de98ca63698ea642991a63e994a64e992a656996a662999a66a99ba6729a2a67e9a0a68e99da68699ea6929a7a6a29289b8a4768811f977499ab561115d34d890f13a00c0f267872d12f024bfffe6b9a6969a6a6a69aaa6ae9aca49e9aea6b69b3a6ca9afa6c69b6a6d69b4a6e29b7a6ea9bba6f29b9a6f66e0a4da9befffe9bfa70e9c2a7029c5a7069c4a72e9c6a7229c7a7329cda72a9d1a73e9cea7429d3a74a9d4a7569d7a75a9daa76692b9ada4488765f6873dda8660555a44ccd0c23944be025bc6fe123421cfffe9dc8801f95a77e9d8a76e9dda7869dea78e9e4a79e9e0a79a9e5a7a69eba7a29eaa7c69eea7b29eda7c3fff8819f80a7be9f5a7ca9f3a7e29f4a7de9f6a7e69fca7fa9faa7fe9fda802a04a806a03a816a08a81ea0ba80aa06a826a0aa8329389b86473882df9a74a9ab961215d74d990f53a10c132688731130024ffffea12a83aa0d9b2aa0fa846a10a856a13a85ea1aa866a18a86ea16a87aa1ca886a1da882a1fa88ea22a8a2a25a89bfff9aeaa24a89ea2aa8aea29a8b2a2ea8c6a35a8c2a2fa8d2a37a8cea32a8e6a3aa8daa38a8eea3ea8f2a3da902a3fa91293a9b4246587d1f837449aa160c15bf4d390dd39b0bfb262871912a0237911e68e91e2a41a90ea47a90aa45fffea4aa92ea4ca922a4ea926a50a94aa51a936a53a952a4fa95aa58a957fffa95ea5991264319aeea61a972a5da98ea64a96aa60a96ea6aa98aa5ea99aa65a99ea6ba9b6a68a9b2a6fa9a6a70a9baa71a9ca93f9b8e477881df9c74adaba61255d84d9d0f63a14c14268c7321304250fffea73a9daa74a9d6a79a9dea7aa9f2a7ba9faa80a9f6a7faa0aa81aa0ea84aa22a89aa1aa87aa16a8aaa33fffaa2ea90aa3ea93aa52a8eaa4aa8daa56a96aa5ea9aaa6ea98aa7aa99aa72a9faa76aa1aa82aa2aa8eaa4aa9aaa8aaa6aa5aa9e93b9b964798821f98749dab661155d44d8d0f23a04c10267c72e12f424cfffe6d2a4faaabaabeaacaab6ab0aac6aaeaaceab2aaf2ab4aadaab5aadeab9aaeeabaaafeabdaae2ac0aafa6e7ab07fffab12ac2a3eeac5ab1aaccab22ac7ab26acaab2eaceab36acfab42ad1ab4ead5ab66ad4ab4aad6ab5eadbab62adaab7e9399b3e46687d5f84744daa260c55c04d3d0de39b4bfc262c71a12a4238a3faaddab7aae0ab86ae2fffeae3ab92ae5aba2ae6ab9eaebaba6aeaabb6aecabbeaf0abc6aeeabceaf2abd2af6a542afaabe6af7fffeaf8abeeafcac02afdabfaaffac06b02ac12b08ac16b03ac1eb06ac26b0bac2ab0cac36b0fac42b11ac4e8fd9a3241b86a9f397321a575f995754c110933888bb125006cf11781edac4ab14fffeb15a4f2b19ac5ab1aac72b1dac62b17ac6eb1fac7ab22ac92b21ac8eb25ac82b2daca6b2bacabfffa53eb32acc2b2facbab35acb2b31acceb34acdeb38ace6b3aaceeb3facfab36ad0eb44ad16b46acf2b47ad2ab48ad36b49ad329429b9248c8825f9b74e5ac8615d5e64dd51043a4cc2226c4740133c25e90deb4bafcabf4afcebf5afdebfafffebf8afeebf9afdabfcaffabfdaffec02b002c03b006c05b012c0bb036c0791f6c0cb03ffffb03ab4eb046c10b04ac17b04ec15b066c16b052c1ab062c1bb072c1db082c28b07ac24b096c27b0a6c2aad3e9149a8e4328705f50737da6e5ff558c4c6d0aa38e4bc8255c6e611d4204876ffffad4ec269132c2bb0b2c2db0bac2fb0c2c32b0c6c33b0d2c35b0dec3eb0dac39b0f6c40b10ac43b11220db0fec41fffe439b126b5cb116c47b11ac48b12ac4bb136c4cb13ec4eb14ac56b162c57b152c3bb08ac09b166c50b176c5aad5292d9ad644a8769f6973e1a8760595a54cd10c33948be125c06ff123821db16ffffad42b55b17ac5cb182c5fa54ac66b186c63b18ac64b19ec65b1a6c6fb1a2c6bb1b6c70b1cac73b1dbfffa4f6b5db1d6c71ad82c78b1e6c77b1fac74b1eec7cb1eac7db1fec84b206c80b20ac89b21ac8ab222c8db22ec8cb23ac92ad7a9539b9a47a8831fa474cdac261455e04dbd0fe3a34c1c26ac73a1324258fffec8f9baa954b246c95b242c96b24ec94b25ec98b276c9ab266ca5b27ec9bb2a2ca1b292ca2b28eca6b29ffffa5466d3b2aaca9b2aecadb2b2cb1b2bacafb2cacb3b2c2cb4b2dacbbb2e2cbab2f2cbdb2facbfb302cc1b30ecc5b30acc8ad929569ba2488885dfa674d5ac4614d5e24dc51003a3cc1e26b473c132c25afffeb61b312ccab31ecc9b336cd3b32ecc6b346cccb33ecd5b35acd4b35ecd8b36ecd9b36acdcb376cdfb37ace0fffece2b38eb5fb396ce4b39ace1b3b6ce8b3bacefb3c2ceab3b2cf1b3cecf2b3d6cf4b3f2cf7b3e30d5b3dacf9b3f6cffad8a9559ba647e8845fa074bdabe61355dc4dad0fa3a24c18269c7361314254b3ebfffb3fad03b3eed01b41ad08b416d07b426d0bb43ed0ab432d10b44ad0db456d0ec36b0edb4470d4c3bad13b452d17fffed18b45ad1ab47ad1cb482d23b47ed24b49ad21b4a2d22b49f0d7c47ed29b4af106c3c30d8b4ab109b496d2ead8e92c9ae244e8775f6c73eda8a60655a84cdd0c63954be425cc7021244220ad96482b4ded31b4b2d38fffed3bb4e6d35b502d3cb4ead3fb4f6d41b50ae63b516d46b992e66b50ee7db99ed3efffeb68912ed44b51ed50b546d48b54ad49b54ed54b55ad55b55ed58ba5ad5bb56ad5cb9aae83b9fae65b577107ba02d5ead9a9579bae47f8839f9d74b1abb61295d94da10f73a18c1526907331308251fffe17dacf68d1ad0ad2db4ceb41b566d84b4c2d5fb582653b586d2fb9a2e6bb9a6e6cb9b6e6eb9c2e71b9d26eda5a2b6afffeb6db5a6b5185fae73b5aad62b9d6e78b5c2e6fb9dae7cb9cae81b9fee87ba0ae85ba12e88ba5710cba66d63ada69259af644d8771f6b73e9a8960615a74cd90c53950be325c8701124021fadd6d4efffed4aaddad67b5aed6db5b2d6eb5bed72b5c6d83b5e6d73b60ad74b616d8bb622d89b61ad8db633fffb63ad93b61eb7ab62ab56b642d94b5dad66b532d34b46ed02b3a6cd0b2dec9eb216c6cb14ec3ab086c08ba1b120ba26d8fadae9589bba4868855fa874ddac661555e44dcd1023a44c2026bc73e133425cfffee8aaddee8bba36e8cba3ae8fba5ee9bba46e98ba6ae9cba76e9eba96ea0c36eea1c42b122bac3125c49bfffade2ea3ba8ae9fba92ea8ba9aeaaba9eeaebac6eb3bacaeb4babeeb7bae7151c54aeb5c48f10bc3c70d9bae3155bb82d91adee9599bbe4898861fa774d9ac561515e34dc91013a40c1f26b873d133025bfffed92b5ded65922ad75b5eed95b65ed78b662d9db672da0b66ed9fb67ada2b686da4b68eda7b6a2da9b697fffb6badaab69a438b6aedacb6c6d99b5ead68b536d36b476d04b3aecd2b2e6ca0b21ec6eb156c3cb08ec0abaeb124baf6db4adfe95b9bc248b8869fa974e1ac761595e54dd11033a48c2126c073f133825dae3e6d6a507fffaca2d9abaeeeb6bafaebfbb02ec1baf2ec9bb1eecbbb2310dbb870f3c4f313bbb33139c4e29609bcffffade6db7bb0eecdbb3eb26bb42ecabb46ed3bb4aee2bb52ee7c5af16cc54eee5c487108c3bf0d6bb5713abb8edb6aea29409b5646487cdf827445aa060bd5be4d350dc39acbfa2624718129c236fffe95ca4aaeceb6d6ed8bb92ed6bb5eed9bb72edabc4aee6bbaaeedbba2eebbbb2ef9bbeaef2bbeeefdbc4ffffbbf2945a4badbebbceeeebba6efebbbeef0bbfef05bc52f5dbc56f2bbc62f00bbd6eddbb12eabba4ae79bbc70f2bd12dbfadfa96b9bde48e8875faa74edaca61655e84ddd1063a54c2426cc7421344260fffeb52adf2930ae06dadb53edbabc06ef6b6e2f02bc126b7bc0ef07bc1af08bc26f0bbc2af0cbc5ef0ebc666f9a5aab7dfffeb82b6eeb57b6f2f16b6e6e33bc6af1bbc3ef20bc72f22bc76f24bc7af21bc96f23bc7ef27bca313ebcc6dbdae4a9339afa4518781f6f73f9a8d60715ab4ce90c93960be725d87051250223fffedc0a406dc4adb2dc5bcb6f2ebcb2f2fbccef32bcd6f30bcdaf37bcef0f4c55b186c55f16dc5c31e8c61296cae3adc3b70af38fffedc6bcd2f3abcf2f39bcf6f3ebd16f40bd1ef41c61713dc563141c4a310fc3db0ddbd1b1e9bd22dcdadbe9039a4a42186c1f3f7339a5d5fb157b4c2909938a0bb725186d511901f3fffe92f9af2d7eae0ef4cae42dc7bd26f4abd42f4ebd2ef4dbd46f4fbd4af60bd5af5ebd86f54bd7f345be3e6fabd8a96dfffeba9ae46dcabd4ef55b746f63bd66f57bddaf64bd96f6bbda2f67bdb2f69bddf347bdab34bbdb71e7bde2dceae4e9359afe4538789f717401a8f60795ad4cf10cb3968be925e07071258225fffef79bdeaf7bbdf2f7dbdfaf82bdfef81c56b16fc672f86be17183c68b1a3cdf719dc5bb19ecddf379ce43fffbe02f83be12f92be1ef88be42f93be26f91bea2f94c7af0dcc43b127c61f172c553140ce4f346c3d7348cdeb1a4be5edd0af069729bee490886dfae74f5acc616d5ea4de51083a5cc2626d4744134c262a57adcffffeb97b74edd2b756b94bd9af6ebdcef70bdcadd4be76f6fbe56f98cd92f9fbe5b361cd8335fcd7bfffa57eb95aebad7fb75add7b7fef99b802f9abe7afa9be72faace46f9bbe82fa1be8afadce4b378bec734ccd971ecbeaee34af029699be24878859fa574d1ac361495e14dc10ff3a38c1d26b073b1328259b767fffae9ebc4b862fb2beb313fc567188c5ab1a0c626faebed319fc68737ece5b1b6c6df3decf773dccf6ffffae5ae02b8c6fb0adbb0f8c15efc1c16312ac4470dfc7c318ad09f1a7cfd3171c573143ce6337fcd9b34dcf8b1b5bf0ae32af0a9709bfe4948865fb27505ad0617d5ee4df510c3a6cc2a26e4748135c266fffe6fc887edb0aeb2f5ab726e19be2ef8cbf170debf0ebabc382fc4cec73b0cebf0e1c38f3acceaf3aacea7fffaf0eb849b0a1c7b76efafb87afb5b806fc6bf1efccbf22fc9cf8efcacfd73e4bf2efdbce5f380cd9f34ececb1b8bf36e35aeaa96f9bf648d8871fab74e9ac961615e74dd91053a50c2326c8741134025ffffed7cb812b85b81afb6bf3abadbf3efd1bf42fdcbf7edd8bf833fcd09b3f7d0a30f7c16b429d29742dd28ffffb8dab8aae62ddab86afb8bf4afdeb77afddc166fdabf870f9d0ab0facfdb3dfbf8b3adce5337bcd8b349d29f1eac042e4baebe9719c0248f8879fac74f1acb61695e94de11073a58c2526d07431348261fffe6feaf1efd3ae6ae03bfceff4bfdb025c09b129c4af18ec50b18bc6eb1bbc7531b9c74b1bcc7431cfc73bfffad6e6d4aed2e37bf52fe3bf9300cc7471d3c7bb202c7b70a7c7071a5c633176c577144c4bb112c3f30e6d0b31d6c0aae39af169759c064938889fad7501acf61795ed4df110b3a68c2926e07471358265fffe944adc2dc1ae6efb9b776fbabefafb7c5170ffbef6fb3c583399cf2b3c9cf2315bcf1b3c5cf133c3cf0bfffc292946aec305cadc6e07c09efbbb8874a6c86f00ebfd71d5d0bb234cfe33e7c9373b5ce73383cdab351cf3b204c102e4caf3296e9c0e4928885fb074fdace61755ec4ded10a3a64c2826dc7461354264fffee05b92b163ae1b173c6a31f2c7cf1efc86b21ccfeb219c8773cbd0573fbd04f21ed047410d03f40ed037fffaf2b110b8231a6b77f18dc57b1d7c5d34a4c6f71d8c7c7201d0bf1dad00b3e1cf433b7ce7b385cdb3353d053223c28ae4dae229769c1e496888dfb1750dad261855f04dfd10e3a74c2c26ec74a1364268b6cedb2b7f2de2fffede0b72edf7b7dadf5b7d2df3b7cadf1b7c2defb7badedb7b2debb7aade9b7a2de7b79ae38b8eee1cb827fffb786dc8b6bed96b5f6d64b52ed32b466d00b39ecceb2d6c9cb20ec6ab146c38b07ec06d0cb233bfe2df8ae1e9189a9e4368715f54738da7260055904c7d0ae38f4bcc256c6ea11e42089b5ffffae76d81b772fa4bf5afe8bf9efe6d067113d002fe5c457434d18345fd17b118d17345bd16b459d162704c28ffffaf2705bb83300dc0a300fb6034a8c4b2febbfdf14ad0af412cfe73e0cf1f3aece5737ccd8f34ad1771bfc0fee1baec69479b6246787c1f817451aa360c95c14d410df39b8bfd263071b12a8239fffdfb4bfeafeab93efe9bfb2ff9c072ffcc06b019c063017c05b015c053013c04b011c06f05ec2f70a6c077fffc2a1f85b82f060c0fb02bc07affbbfb6fd9bf02fa5be3af75bd72f43bcaaf11bbe2edfbb1aeadba52e7bd2ab24fc2eee4eaf2e9749c164958891fb37509ad161815ef4df910d3a70c2b26e87491360267b943fffa5df02ead630bcc4c70bec2ff147c303190c63f175c82b209c823207c81b205c87f203cac724cc803fffa592bb3c07ee40c17702dc1130a5c92f232c88720fc7db1d9c6fb1abc64b179c587148c4bf116c3f70e4d05b2afc306e51ad6a9789c1a4978895fb57511ad361895f14e0110f3a78c2d26f074b1368269bfcbfffc00b008b876ffdbfff004c00f041c007000c12affec123047c11b045c23f043c10b08cc22f08ac2270c2c2abfffb83705fc12f029c08b006bfc2fd7befefa6be36f74bd6ef42bca6f10bbdeedebb16eacba4ee7acff72b3c236e20aeca9489b6e46a87e5f88745daa660d55c44d4d0e239c4c00263c71e12b423cb94bfff9c23222c77720cc897228c883236cfa7237d25b20bc8e3493d24b491d24348fd23b48dd23348bd22bfffb8f31f4c7030ab9a431a9c5df1dbc89b4a9c8e720dd193250d0cf41ad0073e8cf3f3b6ce77384cdaf352d25f2b0c316e53ae7a9799c2e49a8899fb8751dad661955f44e0d1123a84c3026fc74e137426cc02afd8c0bf03affff023c0df036c0d7034c0cf032c0c7030c18703bc1e302cc1db075c1d3073c1cb071c1c30c3c2bb08effff062c133038c083005bfbafd5bef2fa3be2af71bd62f3fbc9af0dbbd2edbbb0aea9ba42e77d26323ac1dee0eae729319b0244f8779f6d73f1a8b60695a94ce10c73958be525d07031248221fffe6aaae26dfbb7eb009c197024c18f195d187465d2aeb67c6b34acd3774dcd2bf4dad3674d8d35f4d6d356b74af1ae1f9b13fffb95b1c4c13b0c4c1e74b0d26b090d1a3251d0db41bd0133ebcf4b3b9ce83387cdbb355d36f2b4c19adf9ae3691c9aae43a8725f58739da7660155944c8d0b23904bd0257c6ee11f420ca586b8cb78ee3abe9f04dc14304fd0771c7d1ff47ed1f7fffc64f47ad1e7478d1df476d1d7474d1cf472d1c7fffa56ae23ae670a9b82b23dc1274e0c1eb4aed257091d18f252d0c7418cfff3e6cf373b4ce6f382cda7350d1f32b6c31ae55ae029739c0a4918881faf74f9acd61715eb4de91093a60c2726d87451350263fffee3dc70b23fc8ef235c893253d13f23cd13744cd12f44ac93b448d11f446d117444d10f442d107440d0ff17affff1f7c717210b7972b7c8fb4dec8a74add25347bd18b1ded0c3417cffb3e5cf333b3ce6b381cda334fd127254c2b6e3eaf229629bc6480883df9e74b5abc612d5da4da50f83a1cc162694734130c252fffedfdc193069b907007c783067c90b255c1a3271c9c326fc9bb26dc9b326bc9ab269c9a3267c99b265c9930c7fffee22c1eedfecae303dc24b00bc95b240c89f20ec7d71dcc70f1aac647178c57f146c4b7114c3ef0e2d2c7272c2b2e3faf3a95d9bb247b8829f9974a1ab761195d54d910f33a08c11268072f12f824dfffee25a526e28b893039c8af03cc95f273c9d328aca27288ca1f286ca17284ca0f282ca07280c9ff27ec9f697cb91bfffb84307ccaeadccc2bf276c963244c8bb212c7e71e3c72b1aec66317cc59b14dc4d311bc40b0e9d2cf28fc252e26aeda9439b6646887d9f867455aa460cd5c24d450e039bcbfe263471c12ac23afffee43b952229c2c30b1c2df0b4d20717fd19b4dfd38f58fd38758dd63358bd62b589d623587d61b585d613fffb9121f7b83f0b2c14b28bc24f4e5c1f74b4d26f482d1a7450d0df41ed0173eccf4f3bace87388cdbf356d6472b5c32ee57ae7e97f9c3a49d88b1fbb7529ad961a15f74e191153a90c332708751138026fc203fffc2071b1af3706ac9670b3c96f2a5ca932a3ca332a1ca8329fca7b29dca7329bca6b299ca63297ca5b0c8fffebb5c1fb06bcaef095ca3b275c96b243c8ab211c7e31dfc71b1adc65317bc58b149c4c3117c3fb0e5d6432a2c2d6e42af469669bd6484884dfa274c5ac0613d5de4db50fc3a2cc1a26a4738131c256fffebb7b8ab053b8a7054c1474e6d45f279d4574e2d44f512d447510d43f50ed43750cd42f50ad427508d41ee58d63bfffae870c9b84b2b2c15b4e4c20b4b2d267480d19f44ed0d741cd00f3eacf473b8ce7f386cdb7354d45328dc25ee2eaee694a9b7646c87edf8a7465aa860dd5c64d550e439ccc02264472012bc23efffee2caeeb021c1b3096ca4b4ffd3fb4fdd3f34fbd3eb4f9d3e34f7d3db4f5d3d34f3d3cb4f1d3c34efd3bbfffd64abb8b85706dca9b518c2634e7c21b4b5d273483d1ab451d0e341fd01b3edcf533bbce8b389cdc3357d4032b9c332e59af4297a9c26498889dfb67515ad4618d5f24e051103a7cc2e26f474c136c26aae9bfffc7f2e13bfbf083d33b4cdd3334cbd32b4c9d3234c7d31b4c5d3134c3d30b4c1d3034bfd2fb4bdd2f2bcfd64ee27ffff0cac907516d4074e8bfc74b6d277484d1af452d0e7420d01f3eecf573bcce8f38acdc7358d33f2bec1fee11ae8e9329b06450877df6e73f5a8c606d5aa4ce50c8395cbe625d4704124c222a53ae14ffff215ae8b06eca9f2d9cb632d7cb5b2d5cb532d3cb4b2d1cb432cfcb3b2cdcb332cbcb2b2c9cb22e5cfffe94cae8309fcaf32abca4f27ac973247c8bf216c7f71e4c72f1b2c667180c59f14ec4d711cc40f0ead6572dac2e2e47af4a9659bd24838849fa174c1abf61395dd4db10fb3a28c1926a07371318255fffee5ac92325db96f0cdcaa333dccf333bcaf7339cce3337ccdb335ccd3333cccb331ccc332fccbb32dccb3fffb922e2bc26b2dbcb032a9ca43277c97b245c8b3213c7eb1e1c7231afc65b17dc59314bc4cb119c4030e7d46733ac33ae5daf4e97b9c2a49988a1fb77519ad561915f34e091113a80c2f26f874d137026bcafffffc9832c1cb0b51ad4cb531d4c352fd4bb52dd4b352bd4ab529d4a3527d49b525d493523d48b521d48333fd65b2acc9872deffff51dd4134ebd34b4b9d283487d1bb455d0f3423d02b3f1cf633bfce9b38dcdd335bd4db2c5c156de4adce9029a4642086bdf3e7335a5c5fad57a4c25098389cbb625146d4118c1f2b8c3099d53ffffc1bf54cd52f54ad527548d51f546d517544d50f542d507540d4ff53ed4f753cd4ef53ad4e6e5ed653fffc2130cfd4d351bd40b4e9d3434b7d27b485d1b3453d0eb421d0233efcf5b3bdce9338bcdcb359d5372ddc272e2daef294b9b6a46987e1f877459aa560d15c34d490e139c0bff263871d12b023bc26ffffcbdf2c4c2772f4cbcf2f2cbc72f0cbbf2eecbb72eccbaf2eacba72e8cb9f2e6cb972e4cb8f2e2cb8733ec2e7fffc2172dfcb1b2adca5327bc98b249c8c3217c7fb1e5c7331b3c66b181c5a314fc4db11dc4130ebd4cf2f6c282e2faefa94d9b7246b87e9f897461aa760d95c54d510e339c8c01264071f12b823daf5ebf0fffebd5afb6becafaebeaafa6be8af9ebe6af96be4af8ebe2af86be0af7ebdeaf76bdcaf6ebdaaf67fffaf5abbdae92b8badcab59ad02b27ac3aaf5ab72ac3aaaaa91a9e2a5fa91aa2da8529fba78a9c9a6c2997d66b342c346e60afbe97e9c3649c88adfba7525ad8619d5f64e151143a8cc322704750137c26eaeff311cc4330fffff30dcc3330bcc2b309cc23307cc1b305cc13303cc0b301cc032ffcbfb2fdcbf32fbcbeb340fffebbbcbd72dccb0f2aaca47278c97f246c8b7214c7ef1e2c7271b0c65f17ec59714cc4cf11ac4070e8d66330ec2dae45af529639bca4818841f9f74b9abd61315db4da90f93a20c1726987351310253ffff0d2d60709ed5ff57ed5f757cd5ef57ad5e7578d5df576d5d7574d5cf572d5c7570d5bf56ed5b756cd5affffd6670a1c22354ed4d751cd40f4ead3474b8d27f486d1b7454d0ef422d0273f0cf5f3bece9738ccdcf35ad603341c342e5fafba97d9c3249b88a9fb97521ad761995f54e111133a88c31270074f137826dfffee61d6cf5b2d6c75b0d6bf5aed6b75acd6af5aad6a75a8d69f5a6d6975a4d68f5a2d6875a0d67f59ed677fffd65f583b85f551d4e351fd41b4edd3534bbd28b489d1c3457d0fb425d0333f3cf6b3c1cea338fcddb35dd6d7343c34ee62afc69809c3e49e88b5fbc752dada61a55f84e1d1163a94c34270c7521384270ffff32acca7328cc9f326cc97324cc8f322cc87320cc7f31ecc7731ccc6f31acc67318cc5f316cc57314cc4f344ffff312cbe72e0cb1f2aeca5727cc98f24ac8c7218c7ff1e6c7371b4c66f182c5a7150c4df11ec4170ecd67332bc2eae49af629679bda4858851fa374c9ac161415df4db90fd3a30c1b26a87391320257d5abfffd5a3567d59b565d593563d58b561d58355fd57b55dd57355bd56b559d563557d55b555d553553d54b5b4d66f582ffff550d4df51ed4174ecd34f4bad287488d1bf456d0f7424d02f3f2cf673c0ce9f38ecdd735cd5a72f8c21ee16ae969349b0e4528785f7073fda8e60755ac4ced0ca3964be825dc7061254224
open Friedland.Binary.PivotSteps
def mask := geometric 13750 14184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n110 := eval% (catRows 13750 (row 22 25 25 P) 110 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n110eq : catRows 13750 (row 22 25 25 P) 110 0 = block0n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block110n111 := eval% (catRows 13750 (row 22 25 25 P) 111 110)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block110n111eq : catRows 13750 (row 22 25 25 P) 111 110 = block110n111 := by decide +kernel
def block0n221 := block0n110 + (block110n111 <<< 1512500)
theorem block0n221eq : catRows 13750 (row 22 25 25 P) 221 0 = block0n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 0 block0n110 block110n111 block0n110eq block110n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block221n111 := eval% (catRows 13750 (row 22 25 25 P) 111 221)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block221n111eq : catRows 13750 (row 22 25 25 P) 111 221 = block221n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block332n111 := eval% (catRows 13750 (row 22 25 25 P) 111 332)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block332n111eq : catRows 13750 (row 22 25 25 P) 111 332 = block332n111 := by decide +kernel
def block221n222 := block221n111 + (block332n111 <<< 1526250)
theorem block221n222eq : catRows 13750 (row 22 25 25 P) 222 221 = block221n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 221 block221n111 block332n111 block221n111eq block332n111eq
def block0n443 := block0n221 + (block221n222 <<< 3038750)
theorem block0n443eq : catRows 13750 (row 22 25 25 P) 443 0 = block0n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 0 block0n221 block221n222 block0n221eq block221n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block443n110 := eval% (catRows 13750 (row 22 25 25 P) 110 443)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block443n110eq : catRows 13750 (row 22 25 25 P) 110 443 = block443n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block553n111 := eval% (catRows 13750 (row 22 25 25 P) 111 553)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block553n111eq : catRows 13750 (row 22 25 25 P) 111 553 = block553n111 := by decide +kernel
def block443n221 := block443n110 + (block553n111 <<< 1512500)
theorem block443n221eq : catRows 13750 (row 22 25 25 P) 221 443 = block443n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 443 block443n110 block553n111 block443n110eq block553n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block664n111 := eval% (catRows 13750 (row 22 25 25 P) 111 664)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block664n111eq : catRows 13750 (row 22 25 25 P) 111 664 = block664n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block775n111 := eval% (catRows 13750 (row 22 25 25 P) 111 775)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block775n111eq : catRows 13750 (row 22 25 25 P) 111 775 = block775n111 := by decide +kernel
def block664n222 := block664n111 + (block775n111 <<< 1526250)
theorem block664n222eq : catRows 13750 (row 22 25 25 P) 222 664 = block664n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 664 block664n111 block775n111 block664n111eq block775n111eq
def block443n443 := block443n221 + (block664n222 <<< 3038750)
theorem block443n443eq : catRows 13750 (row 22 25 25 P) 443 443 = block443n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 443 block443n221 block664n222 block443n221eq block664n222eq
def block0n886 := block0n443 + (block443n443 <<< 6091250)
theorem block0n886eq : catRows 13750 (row 22 25 25 P) 886 0 = block0n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 0 block0n443 block443n443 block0n443eq block443n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block886n110 := eval% (catRows 13750 (row 22 25 25 P) 110 886)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block886n110eq : catRows 13750 (row 22 25 25 P) 110 886 = block886n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block996n111 := eval% (catRows 13750 (row 22 25 25 P) 111 996)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block996n111eq : catRows 13750 (row 22 25 25 P) 111 996 = block996n111 := by decide +kernel
def block886n221 := block886n110 + (block996n111 <<< 1512500)
theorem block886n221eq : catRows 13750 (row 22 25 25 P) 221 886 = block886n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 886 block886n110 block996n111 block886n110eq block996n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1107n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1107)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1107n111eq : catRows 13750 (row 22 25 25 P) 111 1107 = block1107n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1218n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1218n111eq : catRows 13750 (row 22 25 25 P) 111 1218 = block1218n111 := by decide +kernel
def block1107n222 := block1107n111 + (block1218n111 <<< 1526250)
theorem block1107n222eq : catRows 13750 (row 22 25 25 P) 222 1107 = block1107n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 1107 block1107n111 block1218n111 block1107n111eq block1218n111eq
def block886n443 := block886n221 + (block1107n222 <<< 3038750)
theorem block886n443eq : catRows 13750 (row 22 25 25 P) 443 886 = block886n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 886 block886n221 block1107n222 block886n221eq block1107n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1329n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1329)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1329n111eq : catRows 13750 (row 22 25 25 P) 111 1329 = block1329n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1440n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1440)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1440n111eq : catRows 13750 (row 22 25 25 P) 111 1440 = block1440n111 := by decide +kernel
def block1329n222 := block1329n111 + (block1440n111 <<< 1526250)
theorem block1329n222eq : catRows 13750 (row 22 25 25 P) 222 1329 = block1329n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 1329 block1329n111 block1440n111 block1329n111eq block1440n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1551n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1551n111eq : catRows 13750 (row 22 25 25 P) 111 1551 = block1551n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1662n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1662)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1662n111eq : catRows 13750 (row 22 25 25 P) 111 1662 = block1662n111 := by decide +kernel
def block1551n222 := block1551n111 + (block1662n111 <<< 1526250)
theorem block1551n222eq : catRows 13750 (row 22 25 25 P) 222 1551 = block1551n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 1551 block1551n111 block1662n111 block1551n111eq block1662n111eq
def block1329n444 := block1329n222 + (block1551n222 <<< 3052500)
theorem block1329n444eq : catRows 13750 (row 22 25 25 P) 444 1329 = block1329n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 1329 block1329n222 block1551n222 block1329n222eq block1551n222eq
def block886n887 := block886n443 + (block1329n444 <<< 6091250)
theorem block886n887eq : catRows 13750 (row 22 25 25 P) 887 886 = block886n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 886 block886n443 block1329n444 block886n443eq block1329n444eq
def block0n1773 := block0n886 + (block886n887 <<< 12182500)
theorem block0n1773eq : catRows 13750 (row 22 25 25 P) 1773 0 = block0n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 0 block0n886 block886n887 block0n886eq block886n887eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1773n110 := eval% (catRows 13750 (row 22 25 25 P) 110 1773)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1773n110eq : catRows 13750 (row 22 25 25 P) 110 1773 = block1773n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1883n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1883)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1883n111eq : catRows 13750 (row 22 25 25 P) 111 1883 = block1883n111 := by decide +kernel
def block1773n221 := block1773n110 + (block1883n111 <<< 1512500)
theorem block1773n221eq : catRows 13750 (row 22 25 25 P) 221 1773 = block1773n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 1773 block1773n110 block1883n111 block1773n110eq block1883n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1994n111 := eval% (catRows 13750 (row 22 25 25 P) 111 1994)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1994n111eq : catRows 13750 (row 22 25 25 P) 111 1994 = block1994n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2105n111 := eval% (catRows 13750 (row 22 25 25 P) 111 2105)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2105n111eq : catRows 13750 (row 22 25 25 P) 111 2105 = block2105n111 := by decide +kernel
def block1994n222 := block1994n111 + (block2105n111 <<< 1526250)
theorem block1994n222eq : catRows 13750 (row 22 25 25 P) 222 1994 = block1994n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 1994 block1994n111 block2105n111 block1994n111eq block2105n111eq
def block1773n443 := block1773n221 + (block1994n222 <<< 3038750)
theorem block1773n443eq : catRows 13750 (row 22 25 25 P) 443 1773 = block1773n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 1773 block1773n221 block1994n222 block1773n221eq block1994n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2216n110 := eval% (catRows 13750 (row 22 25 25 P) 110 2216)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2216n110eq : catRows 13750 (row 22 25 25 P) 110 2216 = block2216n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2326n111 := eval% (catRows 13750 (row 22 25 25 P) 111 2326)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2326n111eq : catRows 13750 (row 22 25 25 P) 111 2326 = block2326n111 := by decide +kernel
def block2216n221 := block2216n110 + (block2326n111 <<< 1512500)
theorem block2216n221eq : catRows 13750 (row 22 25 25 P) 221 2216 = block2216n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 2216 block2216n110 block2326n111 block2216n110eq block2326n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2437n111 := eval% (catRows 13750 (row 22 25 25 P) 111 2437)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2437n111eq : catRows 13750 (row 22 25 25 P) 111 2437 = block2437n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2548n111 := eval% (catRows 13750 (row 22 25 25 P) 111 2548)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2548n111eq : catRows 13750 (row 22 25 25 P) 111 2548 = block2548n111 := by decide +kernel
def block2437n222 := block2437n111 + (block2548n111 <<< 1526250)
theorem block2437n222eq : catRows 13750 (row 22 25 25 P) 222 2437 = block2437n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 2437 block2437n111 block2548n111 block2437n111eq block2548n111eq
def block2216n443 := block2216n221 + (block2437n222 <<< 3038750)
theorem block2216n443eq : catRows 13750 (row 22 25 25 P) 443 2216 = block2216n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 2216 block2216n221 block2437n222 block2216n221eq block2437n222eq
def block1773n886 := block1773n443 + (block2216n443 <<< 6091250)
theorem block1773n886eq : catRows 13750 (row 22 25 25 P) 886 1773 = block1773n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 1773 block1773n443 block2216n443 block1773n443eq block2216n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2659n110 := eval% (catRows 13750 (row 22 25 25 P) 110 2659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2659n110eq : catRows 13750 (row 22 25 25 P) 110 2659 = block2659n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2769n111 := eval% (catRows 13750 (row 22 25 25 P) 111 2769)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2769n111eq : catRows 13750 (row 22 25 25 P) 111 2769 = block2769n111 := by decide +kernel
def block2659n221 := block2659n110 + (block2769n111 <<< 1512500)
theorem block2659n221eq : catRows 13750 (row 22 25 25 P) 221 2659 = block2659n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 2659 block2659n110 block2769n111 block2659n110eq block2769n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2880n111 := eval% (catRows 13750 (row 22 25 25 P) 111 2880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2880n111eq : catRows 13750 (row 22 25 25 P) 111 2880 = block2880n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2991n111 := eval% (catRows 13750 (row 22 25 25 P) 111 2991)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2991n111eq : catRows 13750 (row 22 25 25 P) 111 2991 = block2991n111 := by decide +kernel
def block2880n222 := block2880n111 + (block2991n111 <<< 1526250)
theorem block2880n222eq : catRows 13750 (row 22 25 25 P) 222 2880 = block2880n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 2880 block2880n111 block2991n111 block2880n111eq block2991n111eq
def block2659n443 := block2659n221 + (block2880n222 <<< 3038750)
theorem block2659n443eq : catRows 13750 (row 22 25 25 P) 443 2659 = block2659n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 2659 block2659n221 block2880n222 block2659n221eq block2880n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3102n111 := eval% (catRows 13750 (row 22 25 25 P) 111 3102)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3102n111eq : catRows 13750 (row 22 25 25 P) 111 3102 = block3102n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3213n111 := eval% (catRows 13750 (row 22 25 25 P) 111 3213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3213n111eq : catRows 13750 (row 22 25 25 P) 111 3213 = block3213n111 := by decide +kernel
def block3102n222 := block3102n111 + (block3213n111 <<< 1526250)
theorem block3102n222eq : catRows 13750 (row 22 25 25 P) 222 3102 = block3102n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 3102 block3102n111 block3213n111 block3102n111eq block3213n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3324n111 := eval% (catRows 13750 (row 22 25 25 P) 111 3324)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3324n111eq : catRows 13750 (row 22 25 25 P) 111 3324 = block3324n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3435n111 := eval% (catRows 13750 (row 22 25 25 P) 111 3435)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3435n111eq : catRows 13750 (row 22 25 25 P) 111 3435 = block3435n111 := by decide +kernel
def block3324n222 := block3324n111 + (block3435n111 <<< 1526250)
theorem block3324n222eq : catRows 13750 (row 22 25 25 P) 222 3324 = block3324n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 3324 block3324n111 block3435n111 block3324n111eq block3435n111eq
def block3102n444 := block3102n222 + (block3324n222 <<< 3052500)
theorem block3102n444eq : catRows 13750 (row 22 25 25 P) 444 3102 = block3102n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 3102 block3102n222 block3324n222 block3102n222eq block3324n222eq
def block2659n887 := block2659n443 + (block3102n444 <<< 6091250)
theorem block2659n887eq : catRows 13750 (row 22 25 25 P) 887 2659 = block2659n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 2659 block2659n443 block3102n444 block2659n443eq block3102n444eq
def block1773n1773 := block1773n886 + (block2659n887 <<< 12182500)
theorem block1773n1773eq : catRows 13750 (row 22 25 25 P) 1773 1773 = block1773n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 1773 block1773n886 block2659n887 block1773n886eq block2659n887eq
def block0n3546 := block0n1773 + (block1773n1773 <<< 24378750)
theorem block0n3546eq : catRows 13750 (row 22 25 25 P) 3546 0 = block0n3546 :=
  PivotSteps.join 13750 (row 22 25 25 P) 1773 1773 0 block0n1773 block1773n1773 block0n1773eq block1773n1773eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3546n110 := eval% (catRows 13750 (row 22 25 25 P) 110 3546)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3546n110eq : catRows 13750 (row 22 25 25 P) 110 3546 = block3546n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3656n111 := eval% (catRows 13750 (row 22 25 25 P) 111 3656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3656n111eq : catRows 13750 (row 22 25 25 P) 111 3656 = block3656n111 := by decide +kernel
def block3546n221 := block3546n110 + (block3656n111 <<< 1512500)
theorem block3546n221eq : catRows 13750 (row 22 25 25 P) 221 3546 = block3546n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 3546 block3546n110 block3656n111 block3546n110eq block3656n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3767n111 := eval% (catRows 13750 (row 22 25 25 P) 111 3767)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3767n111eq : catRows 13750 (row 22 25 25 P) 111 3767 = block3767n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3878n111 := eval% (catRows 13750 (row 22 25 25 P) 111 3878)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3878n111eq : catRows 13750 (row 22 25 25 P) 111 3878 = block3878n111 := by decide +kernel
def block3767n222 := block3767n111 + (block3878n111 <<< 1526250)
theorem block3767n222eq : catRows 13750 (row 22 25 25 P) 222 3767 = block3767n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 3767 block3767n111 block3878n111 block3767n111eq block3878n111eq
def block3546n443 := block3546n221 + (block3767n222 <<< 3038750)
theorem block3546n443eq : catRows 13750 (row 22 25 25 P) 443 3546 = block3546n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 3546 block3546n221 block3767n222 block3546n221eq block3767n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3989n110 := eval% (catRows 13750 (row 22 25 25 P) 110 3989)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3989n110eq : catRows 13750 (row 22 25 25 P) 110 3989 = block3989n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4099n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4099)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4099n111eq : catRows 13750 (row 22 25 25 P) 111 4099 = block4099n111 := by decide +kernel
def block3989n221 := block3989n110 + (block4099n111 <<< 1512500)
theorem block3989n221eq : catRows 13750 (row 22 25 25 P) 221 3989 = block3989n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 3989 block3989n110 block4099n111 block3989n110eq block4099n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4210n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4210n111eq : catRows 13750 (row 22 25 25 P) 111 4210 = block4210n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4321n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4321)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4321n111eq : catRows 13750 (row 22 25 25 P) 111 4321 = block4321n111 := by decide +kernel
def block4210n222 := block4210n111 + (block4321n111 <<< 1526250)
theorem block4210n222eq : catRows 13750 (row 22 25 25 P) 222 4210 = block4210n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 4210 block4210n111 block4321n111 block4210n111eq block4321n111eq
def block3989n443 := block3989n221 + (block4210n222 <<< 3038750)
theorem block3989n443eq : catRows 13750 (row 22 25 25 P) 443 3989 = block3989n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 3989 block3989n221 block4210n222 block3989n221eq block4210n222eq
def block3546n886 := block3546n443 + (block3989n443 <<< 6091250)
theorem block3546n886eq : catRows 13750 (row 22 25 25 P) 886 3546 = block3546n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 3546 block3546n443 block3989n443 block3546n443eq block3989n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4432n110 := eval% (catRows 13750 (row 22 25 25 P) 110 4432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4432n110eq : catRows 13750 (row 22 25 25 P) 110 4432 = block4432n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4542n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4542)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4542n111eq : catRows 13750 (row 22 25 25 P) 111 4542 = block4542n111 := by decide +kernel
def block4432n221 := block4432n110 + (block4542n111 <<< 1512500)
theorem block4432n221eq : catRows 13750 (row 22 25 25 P) 221 4432 = block4432n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 4432 block4432n110 block4542n111 block4432n110eq block4542n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4653n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4653)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4653n111eq : catRows 13750 (row 22 25 25 P) 111 4653 = block4653n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4764n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4764)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4764n111eq : catRows 13750 (row 22 25 25 P) 111 4764 = block4764n111 := by decide +kernel
def block4653n222 := block4653n111 + (block4764n111 <<< 1526250)
theorem block4653n222eq : catRows 13750 (row 22 25 25 P) 222 4653 = block4653n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 4653 block4653n111 block4764n111 block4653n111eq block4764n111eq
def block4432n443 := block4432n221 + (block4653n222 <<< 3038750)
theorem block4432n443eq : catRows 13750 (row 22 25 25 P) 443 4432 = block4432n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 4432 block4432n221 block4653n222 block4432n221eq block4653n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4875n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4875)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4875n111eq : catRows 13750 (row 22 25 25 P) 111 4875 = block4875n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4986n111 := eval% (catRows 13750 (row 22 25 25 P) 111 4986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4986n111eq : catRows 13750 (row 22 25 25 P) 111 4986 = block4986n111 := by decide +kernel
def block4875n222 := block4875n111 + (block4986n111 <<< 1526250)
theorem block4875n222eq : catRows 13750 (row 22 25 25 P) 222 4875 = block4875n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 4875 block4875n111 block4986n111 block4875n111eq block4986n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5097n111 := eval% (catRows 13750 (row 22 25 25 P) 111 5097)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5097n111eq : catRows 13750 (row 22 25 25 P) 111 5097 = block5097n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5208n111 := eval% (catRows 13750 (row 22 25 25 P) 111 5208)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5208n111eq : catRows 13750 (row 22 25 25 P) 111 5208 = block5208n111 := by decide +kernel
def block5097n222 := block5097n111 + (block5208n111 <<< 1526250)
theorem block5097n222eq : catRows 13750 (row 22 25 25 P) 222 5097 = block5097n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 5097 block5097n111 block5208n111 block5097n111eq block5208n111eq
def block4875n444 := block4875n222 + (block5097n222 <<< 3052500)
theorem block4875n444eq : catRows 13750 (row 22 25 25 P) 444 4875 = block4875n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 4875 block4875n222 block5097n222 block4875n222eq block5097n222eq
def block4432n887 := block4432n443 + (block4875n444 <<< 6091250)
theorem block4432n887eq : catRows 13750 (row 22 25 25 P) 887 4432 = block4432n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 4432 block4432n443 block4875n444 block4432n443eq block4875n444eq
def block3546n1773 := block3546n886 + (block4432n887 <<< 12182500)
theorem block3546n1773eq : catRows 13750 (row 22 25 25 P) 1773 3546 = block3546n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 3546 block3546n886 block4432n887 block3546n886eq block4432n887eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5319n110 := eval% (catRows 13750 (row 22 25 25 P) 110 5319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5319n110eq : catRows 13750 (row 22 25 25 P) 110 5319 = block5319n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5429n111 := eval% (catRows 13750 (row 22 25 25 P) 111 5429)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5429n111eq : catRows 13750 (row 22 25 25 P) 111 5429 = block5429n111 := by decide +kernel
def block5319n221 := block5319n110 + (block5429n111 <<< 1512500)
theorem block5319n221eq : catRows 13750 (row 22 25 25 P) 221 5319 = block5319n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 5319 block5319n110 block5429n111 block5319n110eq block5429n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5540n111 := eval% (catRows 13750 (row 22 25 25 P) 111 5540)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5540n111eq : catRows 13750 (row 22 25 25 P) 111 5540 = block5540n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5651n111 := eval% (catRows 13750 (row 22 25 25 P) 111 5651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5651n111eq : catRows 13750 (row 22 25 25 P) 111 5651 = block5651n111 := by decide +kernel
def block5540n222 := block5540n111 + (block5651n111 <<< 1526250)
theorem block5540n222eq : catRows 13750 (row 22 25 25 P) 222 5540 = block5540n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 5540 block5540n111 block5651n111 block5540n111eq block5651n111eq
def block5319n443 := block5319n221 + (block5540n222 <<< 3038750)
theorem block5319n443eq : catRows 13750 (row 22 25 25 P) 443 5319 = block5319n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 5319 block5319n221 block5540n222 block5319n221eq block5540n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5762n110 := eval% (catRows 13750 (row 22 25 25 P) 110 5762)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5762n110eq : catRows 13750 (row 22 25 25 P) 110 5762 = block5762n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5872n111 := eval% (catRows 13750 (row 22 25 25 P) 111 5872)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5872n111eq : catRows 13750 (row 22 25 25 P) 111 5872 = block5872n111 := by decide +kernel
def block5762n221 := block5762n110 + (block5872n111 <<< 1512500)
theorem block5762n221eq : catRows 13750 (row 22 25 25 P) 221 5762 = block5762n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 5762 block5762n110 block5872n111 block5762n110eq block5872n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5983n111 := eval% (catRows 13750 (row 22 25 25 P) 111 5983)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5983n111eq : catRows 13750 (row 22 25 25 P) 111 5983 = block5983n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6094n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6094)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6094n111eq : catRows 13750 (row 22 25 25 P) 111 6094 = block6094n111 := by decide +kernel
def block5983n222 := block5983n111 + (block6094n111 <<< 1526250)
theorem block5983n222eq : catRows 13750 (row 22 25 25 P) 222 5983 = block5983n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 5983 block5983n111 block6094n111 block5983n111eq block6094n111eq
def block5762n443 := block5762n221 + (block5983n222 <<< 3038750)
theorem block5762n443eq : catRows 13750 (row 22 25 25 P) 443 5762 = block5762n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 5762 block5762n221 block5983n222 block5762n221eq block5983n222eq
def block5319n886 := block5319n443 + (block5762n443 <<< 6091250)
theorem block5319n886eq : catRows 13750 (row 22 25 25 P) 886 5319 = block5319n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 5319 block5319n443 block5762n443 block5319n443eq block5762n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6205n110 := eval% (catRows 13750 (row 22 25 25 P) 110 6205)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6205n110eq : catRows 13750 (row 22 25 25 P) 110 6205 = block6205n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6315n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6315)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6315n111eq : catRows 13750 (row 22 25 25 P) 111 6315 = block6315n111 := by decide +kernel
def block6205n221 := block6205n110 + (block6315n111 <<< 1512500)
theorem block6205n221eq : catRows 13750 (row 22 25 25 P) 221 6205 = block6205n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 6205 block6205n110 block6315n111 block6205n110eq block6315n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6426n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6426)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6426n111eq : catRows 13750 (row 22 25 25 P) 111 6426 = block6426n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6537n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6537n111eq : catRows 13750 (row 22 25 25 P) 111 6537 = block6537n111 := by decide +kernel
def block6426n222 := block6426n111 + (block6537n111 <<< 1526250)
theorem block6426n222eq : catRows 13750 (row 22 25 25 P) 222 6426 = block6426n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 6426 block6426n111 block6537n111 block6426n111eq block6537n111eq
def block6205n443 := block6205n221 + (block6426n222 <<< 3038750)
theorem block6205n443eq : catRows 13750 (row 22 25 25 P) 443 6205 = block6205n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 6205 block6205n221 block6426n222 block6205n221eq block6426n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6648n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6648)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6648n111eq : catRows 13750 (row 22 25 25 P) 111 6648 = block6648n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6759n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6759)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6759n111eq : catRows 13750 (row 22 25 25 P) 111 6759 = block6759n111 := by decide +kernel
def block6648n222 := block6648n111 + (block6759n111 <<< 1526250)
theorem block6648n222eq : catRows 13750 (row 22 25 25 P) 222 6648 = block6648n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 6648 block6648n111 block6759n111 block6648n111eq block6759n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6870n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6870n111eq : catRows 13750 (row 22 25 25 P) 111 6870 = block6870n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6981n111 := eval% (catRows 13750 (row 22 25 25 P) 111 6981)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6981n111eq : catRows 13750 (row 22 25 25 P) 111 6981 = block6981n111 := by decide +kernel
def block6870n222 := block6870n111 + (block6981n111 <<< 1526250)
theorem block6870n222eq : catRows 13750 (row 22 25 25 P) 222 6870 = block6870n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 6870 block6870n111 block6981n111 block6870n111eq block6981n111eq
def block6648n444 := block6648n222 + (block6870n222 <<< 3052500)
theorem block6648n444eq : catRows 13750 (row 22 25 25 P) 444 6648 = block6648n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 6648 block6648n222 block6870n222 block6648n222eq block6870n222eq
def block6205n887 := block6205n443 + (block6648n444 <<< 6091250)
theorem block6205n887eq : catRows 13750 (row 22 25 25 P) 887 6205 = block6205n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 6205 block6205n443 block6648n444 block6205n443eq block6648n444eq
def block5319n1773 := block5319n886 + (block6205n887 <<< 12182500)
theorem block5319n1773eq : catRows 13750 (row 22 25 25 P) 1773 5319 = block5319n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 5319 block5319n886 block6205n887 block5319n886eq block6205n887eq
def block3546n3546 := block3546n1773 + (block5319n1773 <<< 24378750)
theorem block3546n3546eq : catRows 13750 (row 22 25 25 P) 3546 3546 = block3546n3546 :=
  PivotSteps.join 13750 (row 22 25 25 P) 1773 1773 3546 block3546n1773 block5319n1773 block3546n1773eq block5319n1773eq
def block0n7092 := block0n3546 + (block3546n3546 <<< 48757500)
theorem block0n7092eq : catRows 13750 (row 22 25 25 P) 7092 0 = block0n7092 :=
  PivotSteps.join 13750 (row 22 25 25 P) 3546 3546 0 block0n3546 block3546n3546 block0n3546eq block3546n3546eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7092n110 := eval% (catRows 13750 (row 22 25 25 P) 110 7092)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7092n110eq : catRows 13750 (row 22 25 25 P) 110 7092 = block7092n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7202n111 := eval% (catRows 13750 (row 22 25 25 P) 111 7202)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7202n111eq : catRows 13750 (row 22 25 25 P) 111 7202 = block7202n111 := by decide +kernel
def block7092n221 := block7092n110 + (block7202n111 <<< 1512500)
theorem block7092n221eq : catRows 13750 (row 22 25 25 P) 221 7092 = block7092n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 7092 block7092n110 block7202n111 block7092n110eq block7202n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7313n111 := eval% (catRows 13750 (row 22 25 25 P) 111 7313)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7313n111eq : catRows 13750 (row 22 25 25 P) 111 7313 = block7313n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7424n111 := eval% (catRows 13750 (row 22 25 25 P) 111 7424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7424n111eq : catRows 13750 (row 22 25 25 P) 111 7424 = block7424n111 := by decide +kernel
def block7313n222 := block7313n111 + (block7424n111 <<< 1526250)
theorem block7313n222eq : catRows 13750 (row 22 25 25 P) 222 7313 = block7313n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 7313 block7313n111 block7424n111 block7313n111eq block7424n111eq
def block7092n443 := block7092n221 + (block7313n222 <<< 3038750)
theorem block7092n443eq : catRows 13750 (row 22 25 25 P) 443 7092 = block7092n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 7092 block7092n221 block7313n222 block7092n221eq block7313n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7535n110 := eval% (catRows 13750 (row 22 25 25 P) 110 7535)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7535n110eq : catRows 13750 (row 22 25 25 P) 110 7535 = block7535n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7645n111 := eval% (catRows 13750 (row 22 25 25 P) 111 7645)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7645n111eq : catRows 13750 (row 22 25 25 P) 111 7645 = block7645n111 := by decide +kernel
def block7535n221 := block7535n110 + (block7645n111 <<< 1512500)
theorem block7535n221eq : catRows 13750 (row 22 25 25 P) 221 7535 = block7535n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 7535 block7535n110 block7645n111 block7535n110eq block7645n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7756n111 := eval% (catRows 13750 (row 22 25 25 P) 111 7756)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7756n111eq : catRows 13750 (row 22 25 25 P) 111 7756 = block7756n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7867n111 := eval% (catRows 13750 (row 22 25 25 P) 111 7867)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7867n111eq : catRows 13750 (row 22 25 25 P) 111 7867 = block7867n111 := by decide +kernel
def block7756n222 := block7756n111 + (block7867n111 <<< 1526250)
theorem block7756n222eq : catRows 13750 (row 22 25 25 P) 222 7756 = block7756n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 7756 block7756n111 block7867n111 block7756n111eq block7867n111eq
def block7535n443 := block7535n221 + (block7756n222 <<< 3038750)
theorem block7535n443eq : catRows 13750 (row 22 25 25 P) 443 7535 = block7535n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 7535 block7535n221 block7756n222 block7535n221eq block7756n222eq
def block7092n886 := block7092n443 + (block7535n443 <<< 6091250)
theorem block7092n886eq : catRows 13750 (row 22 25 25 P) 886 7092 = block7092n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 7092 block7092n443 block7535n443 block7092n443eq block7535n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7978n110 := eval% (catRows 13750 (row 22 25 25 P) 110 7978)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7978n110eq : catRows 13750 (row 22 25 25 P) 110 7978 = block7978n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8088n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8088)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8088n111eq : catRows 13750 (row 22 25 25 P) 111 8088 = block8088n111 := by decide +kernel
def block7978n221 := block7978n110 + (block8088n111 <<< 1512500)
theorem block7978n221eq : catRows 13750 (row 22 25 25 P) 221 7978 = block7978n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 7978 block7978n110 block8088n111 block7978n110eq block8088n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8199n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8199)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8199n111eq : catRows 13750 (row 22 25 25 P) 111 8199 = block8199n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8310n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8310)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8310n111eq : catRows 13750 (row 22 25 25 P) 111 8310 = block8310n111 := by decide +kernel
def block8199n222 := block8199n111 + (block8310n111 <<< 1526250)
theorem block8199n222eq : catRows 13750 (row 22 25 25 P) 222 8199 = block8199n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 8199 block8199n111 block8310n111 block8199n111eq block8310n111eq
def block7978n443 := block7978n221 + (block8199n222 <<< 3038750)
theorem block7978n443eq : catRows 13750 (row 22 25 25 P) 443 7978 = block7978n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 7978 block7978n221 block8199n222 block7978n221eq block8199n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8421n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8421)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8421n111eq : catRows 13750 (row 22 25 25 P) 111 8421 = block8421n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8532n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8532)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8532n111eq : catRows 13750 (row 22 25 25 P) 111 8532 = block8532n111 := by decide +kernel
def block8421n222 := block8421n111 + (block8532n111 <<< 1526250)
theorem block8421n222eq : catRows 13750 (row 22 25 25 P) 222 8421 = block8421n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 8421 block8421n111 block8532n111 block8421n111eq block8532n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8643n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8643)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8643n111eq : catRows 13750 (row 22 25 25 P) 111 8643 = block8643n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8754n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8754)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8754n111eq : catRows 13750 (row 22 25 25 P) 111 8754 = block8754n111 := by decide +kernel
def block8643n222 := block8643n111 + (block8754n111 <<< 1526250)
theorem block8643n222eq : catRows 13750 (row 22 25 25 P) 222 8643 = block8643n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 8643 block8643n111 block8754n111 block8643n111eq block8754n111eq
def block8421n444 := block8421n222 + (block8643n222 <<< 3052500)
theorem block8421n444eq : catRows 13750 (row 22 25 25 P) 444 8421 = block8421n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 8421 block8421n222 block8643n222 block8421n222eq block8643n222eq
def block7978n887 := block7978n443 + (block8421n444 <<< 6091250)
theorem block7978n887eq : catRows 13750 (row 22 25 25 P) 887 7978 = block7978n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 7978 block7978n443 block8421n444 block7978n443eq block8421n444eq
def block7092n1773 := block7092n886 + (block7978n887 <<< 12182500)
theorem block7092n1773eq : catRows 13750 (row 22 25 25 P) 1773 7092 = block7092n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 7092 block7092n886 block7978n887 block7092n886eq block7978n887eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8865n110 := eval% (catRows 13750 (row 22 25 25 P) 110 8865)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8865n110eq : catRows 13750 (row 22 25 25 P) 110 8865 = block8865n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8975n111 := eval% (catRows 13750 (row 22 25 25 P) 111 8975)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8975n111eq : catRows 13750 (row 22 25 25 P) 111 8975 = block8975n111 := by decide +kernel
def block8865n221 := block8865n110 + (block8975n111 <<< 1512500)
theorem block8865n221eq : catRows 13750 (row 22 25 25 P) 221 8865 = block8865n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 8865 block8865n110 block8975n111 block8865n110eq block8975n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9086n111 := eval% (catRows 13750 (row 22 25 25 P) 111 9086)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9086n111eq : catRows 13750 (row 22 25 25 P) 111 9086 = block9086n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9197n111 := eval% (catRows 13750 (row 22 25 25 P) 111 9197)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9197n111eq : catRows 13750 (row 22 25 25 P) 111 9197 = block9197n111 := by decide +kernel
def block9086n222 := block9086n111 + (block9197n111 <<< 1526250)
theorem block9086n222eq : catRows 13750 (row 22 25 25 P) 222 9086 = block9086n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 9086 block9086n111 block9197n111 block9086n111eq block9197n111eq
def block8865n443 := block8865n221 + (block9086n222 <<< 3038750)
theorem block8865n443eq : catRows 13750 (row 22 25 25 P) 443 8865 = block8865n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 8865 block8865n221 block9086n222 block8865n221eq block9086n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9308n110 := eval% (catRows 13750 (row 22 25 25 P) 110 9308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9308n110eq : catRows 13750 (row 22 25 25 P) 110 9308 = block9308n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9418n111 := eval% (catRows 13750 (row 22 25 25 P) 111 9418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9418n111eq : catRows 13750 (row 22 25 25 P) 111 9418 = block9418n111 := by decide +kernel
def block9308n221 := block9308n110 + (block9418n111 <<< 1512500)
theorem block9308n221eq : catRows 13750 (row 22 25 25 P) 221 9308 = block9308n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 9308 block9308n110 block9418n111 block9308n110eq block9418n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9529n111 := eval% (catRows 13750 (row 22 25 25 P) 111 9529)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9529n111eq : catRows 13750 (row 22 25 25 P) 111 9529 = block9529n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9640n111 := eval% (catRows 13750 (row 22 25 25 P) 111 9640)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9640n111eq : catRows 13750 (row 22 25 25 P) 111 9640 = block9640n111 := by decide +kernel
def block9529n222 := block9529n111 + (block9640n111 <<< 1526250)
theorem block9529n222eq : catRows 13750 (row 22 25 25 P) 222 9529 = block9529n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 9529 block9529n111 block9640n111 block9529n111eq block9640n111eq
def block9308n443 := block9308n221 + (block9529n222 <<< 3038750)
theorem block9308n443eq : catRows 13750 (row 22 25 25 P) 443 9308 = block9308n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 9308 block9308n221 block9529n222 block9308n221eq block9529n222eq
def block8865n886 := block8865n443 + (block9308n443 <<< 6091250)
theorem block8865n886eq : catRows 13750 (row 22 25 25 P) 886 8865 = block8865n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 8865 block8865n443 block9308n443 block8865n443eq block9308n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9751n110 := eval% (catRows 13750 (row 22 25 25 P) 110 9751)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9751n110eq : catRows 13750 (row 22 25 25 P) 110 9751 = block9751n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9861n111 := eval% (catRows 13750 (row 22 25 25 P) 111 9861)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9861n111eq : catRows 13750 (row 22 25 25 P) 111 9861 = block9861n111 := by decide +kernel
def block9751n221 := block9751n110 + (block9861n111 <<< 1512500)
theorem block9751n221eq : catRows 13750 (row 22 25 25 P) 221 9751 = block9751n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 9751 block9751n110 block9861n111 block9751n110eq block9861n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9972n111 := eval% (catRows 13750 (row 22 25 25 P) 111 9972)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9972n111eq : catRows 13750 (row 22 25 25 P) 111 9972 = block9972n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10083n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10083)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10083n111eq : catRows 13750 (row 22 25 25 P) 111 10083 = block10083n111 := by decide +kernel
def block9972n222 := block9972n111 + (block10083n111 <<< 1526250)
theorem block9972n222eq : catRows 13750 (row 22 25 25 P) 222 9972 = block9972n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 9972 block9972n111 block10083n111 block9972n111eq block10083n111eq
def block9751n443 := block9751n221 + (block9972n222 <<< 3038750)
theorem block9751n443eq : catRows 13750 (row 22 25 25 P) 443 9751 = block9751n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 9751 block9751n221 block9972n222 block9751n221eq block9972n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10194n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10194)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10194n111eq : catRows 13750 (row 22 25 25 P) 111 10194 = block10194n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10305n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10305n111eq : catRows 13750 (row 22 25 25 P) 111 10305 = block10305n111 := by decide +kernel
def block10194n222 := block10194n111 + (block10305n111 <<< 1526250)
theorem block10194n222eq : catRows 13750 (row 22 25 25 P) 222 10194 = block10194n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 10194 block10194n111 block10305n111 block10194n111eq block10305n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10416n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10416n111eq : catRows 13750 (row 22 25 25 P) 111 10416 = block10416n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10527n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10527)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10527n111eq : catRows 13750 (row 22 25 25 P) 111 10527 = block10527n111 := by decide +kernel
def block10416n222 := block10416n111 + (block10527n111 <<< 1526250)
theorem block10416n222eq : catRows 13750 (row 22 25 25 P) 222 10416 = block10416n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 10416 block10416n111 block10527n111 block10416n111eq block10527n111eq
def block10194n444 := block10194n222 + (block10416n222 <<< 3052500)
theorem block10194n444eq : catRows 13750 (row 22 25 25 P) 444 10194 = block10194n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 10194 block10194n222 block10416n222 block10194n222eq block10416n222eq
def block9751n887 := block9751n443 + (block10194n444 <<< 6091250)
theorem block9751n887eq : catRows 13750 (row 22 25 25 P) 887 9751 = block9751n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 9751 block9751n443 block10194n444 block9751n443eq block10194n444eq
def block8865n1773 := block8865n886 + (block9751n887 <<< 12182500)
theorem block8865n1773eq : catRows 13750 (row 22 25 25 P) 1773 8865 = block8865n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 8865 block8865n886 block9751n887 block8865n886eq block9751n887eq
def block7092n3546 := block7092n1773 + (block8865n1773 <<< 24378750)
theorem block7092n3546eq : catRows 13750 (row 22 25 25 P) 3546 7092 = block7092n3546 :=
  PivotSteps.join 13750 (row 22 25 25 P) 1773 1773 7092 block7092n1773 block8865n1773 block7092n1773eq block8865n1773eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10638n110 := eval% (catRows 13750 (row 22 25 25 P) 110 10638)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10638n110eq : catRows 13750 (row 22 25 25 P) 110 10638 = block10638n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10748n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10748)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10748n111eq : catRows 13750 (row 22 25 25 P) 111 10748 = block10748n111 := by decide +kernel
def block10638n221 := block10638n110 + (block10748n111 <<< 1512500)
theorem block10638n221eq : catRows 13750 (row 22 25 25 P) 221 10638 = block10638n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 10638 block10638n110 block10748n111 block10638n110eq block10748n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10859n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10859)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10859n111eq : catRows 13750 (row 22 25 25 P) 111 10859 = block10859n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10970n111 := eval% (catRows 13750 (row 22 25 25 P) 111 10970)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10970n111eq : catRows 13750 (row 22 25 25 P) 111 10970 = block10970n111 := by decide +kernel
def block10859n222 := block10859n111 + (block10970n111 <<< 1526250)
theorem block10859n222eq : catRows 13750 (row 22 25 25 P) 222 10859 = block10859n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 10859 block10859n111 block10970n111 block10859n111eq block10970n111eq
def block10638n443 := block10638n221 + (block10859n222 <<< 3038750)
theorem block10638n443eq : catRows 13750 (row 22 25 25 P) 443 10638 = block10638n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 10638 block10638n221 block10859n222 block10638n221eq block10859n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11081n110 := eval% (catRows 13750 (row 22 25 25 P) 110 11081)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11081n110eq : catRows 13750 (row 22 25 25 P) 110 11081 = block11081n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11191n111 := eval% (catRows 13750 (row 22 25 25 P) 111 11191)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11191n111eq : catRows 13750 (row 22 25 25 P) 111 11191 = block11191n111 := by decide +kernel
def block11081n221 := block11081n110 + (block11191n111 <<< 1512500)
theorem block11081n221eq : catRows 13750 (row 22 25 25 P) 221 11081 = block11081n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 11081 block11081n110 block11191n111 block11081n110eq block11191n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11302n111 := eval% (catRows 13750 (row 22 25 25 P) 111 11302)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11302n111eq : catRows 13750 (row 22 25 25 P) 111 11302 = block11302n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11413n111 := eval% (catRows 13750 (row 22 25 25 P) 111 11413)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11413n111eq : catRows 13750 (row 22 25 25 P) 111 11413 = block11413n111 := by decide +kernel
def block11302n222 := block11302n111 + (block11413n111 <<< 1526250)
theorem block11302n222eq : catRows 13750 (row 22 25 25 P) 222 11302 = block11302n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 11302 block11302n111 block11413n111 block11302n111eq block11413n111eq
def block11081n443 := block11081n221 + (block11302n222 <<< 3038750)
theorem block11081n443eq : catRows 13750 (row 22 25 25 P) 443 11081 = block11081n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 11081 block11081n221 block11302n222 block11081n221eq block11302n222eq
def block10638n886 := block10638n443 + (block11081n443 <<< 6091250)
theorem block10638n886eq : catRows 13750 (row 22 25 25 P) 886 10638 = block10638n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 10638 block10638n443 block11081n443 block10638n443eq block11081n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11524n110 := eval% (catRows 13750 (row 22 25 25 P) 110 11524)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11524n110eq : catRows 13750 (row 22 25 25 P) 110 11524 = block11524n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11634n111 := eval% (catRows 13750 (row 22 25 25 P) 111 11634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11634n111eq : catRows 13750 (row 22 25 25 P) 111 11634 = block11634n111 := by decide +kernel
def block11524n221 := block11524n110 + (block11634n111 <<< 1512500)
theorem block11524n221eq : catRows 13750 (row 22 25 25 P) 221 11524 = block11524n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 11524 block11524n110 block11634n111 block11524n110eq block11634n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11745n111 := eval% (catRows 13750 (row 22 25 25 P) 111 11745)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11745n111eq : catRows 13750 (row 22 25 25 P) 111 11745 = block11745n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11856n111 := eval% (catRows 13750 (row 22 25 25 P) 111 11856)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11856n111eq : catRows 13750 (row 22 25 25 P) 111 11856 = block11856n111 := by decide +kernel
def block11745n222 := block11745n111 + (block11856n111 <<< 1526250)
theorem block11745n222eq : catRows 13750 (row 22 25 25 P) 222 11745 = block11745n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 11745 block11745n111 block11856n111 block11745n111eq block11856n111eq
def block11524n443 := block11524n221 + (block11745n222 <<< 3038750)
theorem block11524n443eq : catRows 13750 (row 22 25 25 P) 443 11524 = block11524n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 11524 block11524n221 block11745n222 block11524n221eq block11745n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11967n111 := eval% (catRows 13750 (row 22 25 25 P) 111 11967)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11967n111eq : catRows 13750 (row 22 25 25 P) 111 11967 = block11967n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12078n111 := eval% (catRows 13750 (row 22 25 25 P) 111 12078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12078n111eq : catRows 13750 (row 22 25 25 P) 111 12078 = block12078n111 := by decide +kernel
def block11967n222 := block11967n111 + (block12078n111 <<< 1526250)
theorem block11967n222eq : catRows 13750 (row 22 25 25 P) 222 11967 = block11967n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 11967 block11967n111 block12078n111 block11967n111eq block12078n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12189n111 := eval% (catRows 13750 (row 22 25 25 P) 111 12189)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12189n111eq : catRows 13750 (row 22 25 25 P) 111 12189 = block12189n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12300n111 := eval% (catRows 13750 (row 22 25 25 P) 111 12300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12300n111eq : catRows 13750 (row 22 25 25 P) 111 12300 = block12300n111 := by decide +kernel
def block12189n222 := block12189n111 + (block12300n111 <<< 1526250)
theorem block12189n222eq : catRows 13750 (row 22 25 25 P) 222 12189 = block12189n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 12189 block12189n111 block12300n111 block12189n111eq block12300n111eq
def block11967n444 := block11967n222 + (block12189n222 <<< 3052500)
theorem block11967n444eq : catRows 13750 (row 22 25 25 P) 444 11967 = block11967n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 11967 block11967n222 block12189n222 block11967n222eq block12189n222eq
def block11524n887 := block11524n443 + (block11967n444 <<< 6091250)
theorem block11524n887eq : catRows 13750 (row 22 25 25 P) 887 11524 = block11524n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 11524 block11524n443 block11967n444 block11524n443eq block11967n444eq
def block10638n1773 := block10638n886 + (block11524n887 <<< 12182500)
theorem block10638n1773eq : catRows 13750 (row 22 25 25 P) 1773 10638 = block10638n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 10638 block10638n886 block11524n887 block10638n886eq block11524n887eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12411n110 := eval% (catRows 13750 (row 22 25 25 P) 110 12411)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12411n110eq : catRows 13750 (row 22 25 25 P) 110 12411 = block12411n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12521n111 := eval% (catRows 13750 (row 22 25 25 P) 111 12521)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12521n111eq : catRows 13750 (row 22 25 25 P) 111 12521 = block12521n111 := by decide +kernel
def block12411n221 := block12411n110 + (block12521n111 <<< 1512500)
theorem block12411n221eq : catRows 13750 (row 22 25 25 P) 221 12411 = block12411n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 12411 block12411n110 block12521n111 block12411n110eq block12521n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12632n111 := eval% (catRows 13750 (row 22 25 25 P) 111 12632)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12632n111eq : catRows 13750 (row 22 25 25 P) 111 12632 = block12632n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12743n111 := eval% (catRows 13750 (row 22 25 25 P) 111 12743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12743n111eq : catRows 13750 (row 22 25 25 P) 111 12743 = block12743n111 := by decide +kernel
def block12632n222 := block12632n111 + (block12743n111 <<< 1526250)
theorem block12632n222eq : catRows 13750 (row 22 25 25 P) 222 12632 = block12632n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 12632 block12632n111 block12743n111 block12632n111eq block12743n111eq
def block12411n443 := block12411n221 + (block12632n222 <<< 3038750)
theorem block12411n443eq : catRows 13750 (row 22 25 25 P) 443 12411 = block12411n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 12411 block12411n221 block12632n222 block12411n221eq block12632n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12854n110 := eval% (catRows 13750 (row 22 25 25 P) 110 12854)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12854n110eq : catRows 13750 (row 22 25 25 P) 110 12854 = block12854n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12964n111 := eval% (catRows 13750 (row 22 25 25 P) 111 12964)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12964n111eq : catRows 13750 (row 22 25 25 P) 111 12964 = block12964n111 := by decide +kernel
def block12854n221 := block12854n110 + (block12964n111 <<< 1512500)
theorem block12854n221eq : catRows 13750 (row 22 25 25 P) 221 12854 = block12854n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 12854 block12854n110 block12964n111 block12854n110eq block12964n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13075n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13075)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13075n111eq : catRows 13750 (row 22 25 25 P) 111 13075 = block13075n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13186n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13186)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13186n111eq : catRows 13750 (row 22 25 25 P) 111 13186 = block13186n111 := by decide +kernel
def block13075n222 := block13075n111 + (block13186n111 <<< 1526250)
theorem block13075n222eq : catRows 13750 (row 22 25 25 P) 222 13075 = block13075n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 13075 block13075n111 block13186n111 block13075n111eq block13186n111eq
def block12854n443 := block12854n221 + (block13075n222 <<< 3038750)
theorem block12854n443eq : catRows 13750 (row 22 25 25 P) 443 12854 = block12854n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 12854 block12854n221 block13075n222 block12854n221eq block13075n222eq
def block12411n886 := block12411n443 + (block12854n443 <<< 6091250)
theorem block12411n886eq : catRows 13750 (row 22 25 25 P) 886 12411 = block12411n886 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 443 12411 block12411n443 block12854n443 block12411n443eq block12854n443eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13297n110 := eval% (catRows 13750 (row 22 25 25 P) 110 13297)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13297n110eq : catRows 13750 (row 22 25 25 P) 110 13297 = block13297n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13407n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13407)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13407n111eq : catRows 13750 (row 22 25 25 P) 111 13407 = block13407n111 := by decide +kernel
def block13297n221 := block13297n110 + (block13407n111 <<< 1512500)
theorem block13297n221eq : catRows 13750 (row 22 25 25 P) 221 13297 = block13297n221 :=
  PivotSteps.join 13750 (row 22 25 25 P) 110 111 13297 block13297n110 block13407n111 block13297n110eq block13407n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13518n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13518)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13518n111eq : catRows 13750 (row 22 25 25 P) 111 13518 = block13518n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13629n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13629)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13629n111eq : catRows 13750 (row 22 25 25 P) 111 13629 = block13629n111 := by decide +kernel
def block13518n222 := block13518n111 + (block13629n111 <<< 1526250)
theorem block13518n222eq : catRows 13750 (row 22 25 25 P) 222 13518 = block13518n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 13518 block13518n111 block13629n111 block13518n111eq block13629n111eq
def block13297n443 := block13297n221 + (block13518n222 <<< 3038750)
theorem block13297n443eq : catRows 13750 (row 22 25 25 P) 443 13297 = block13297n443 :=
  PivotSteps.join 13750 (row 22 25 25 P) 221 222 13297 block13297n221 block13518n222 block13297n221eq block13518n222eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13740n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13740n111eq : catRows 13750 (row 22 25 25 P) 111 13740 = block13740n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13851n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13851)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13851n111eq : catRows 13750 (row 22 25 25 P) 111 13851 = block13851n111 := by decide +kernel
def block13740n222 := block13740n111 + (block13851n111 <<< 1526250)
theorem block13740n222eq : catRows 13750 (row 22 25 25 P) 222 13740 = block13740n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 13740 block13740n111 block13851n111 block13740n111eq block13851n111eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13962n111 := eval% (catRows 13750 (row 22 25 25 P) 111 13962)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13962n111eq : catRows 13750 (row 22 25 25 P) 111 13962 = block13962n111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block14073n111 := eval% (catRows 13750 (row 22 25 25 P) 111 14073)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14073n111eq : catRows 13750 (row 22 25 25 P) 111 14073 = block14073n111 := by decide +kernel
def block13962n222 := block13962n111 + (block14073n111 <<< 1526250)
theorem block13962n222eq : catRows 13750 (row 22 25 25 P) 222 13962 = block13962n222 :=
  PivotSteps.join 13750 (row 22 25 25 P) 111 111 13962 block13962n111 block14073n111 block13962n111eq block14073n111eq
def block13740n444 := block13740n222 + (block13962n222 <<< 3052500)
theorem block13740n444eq : catRows 13750 (row 22 25 25 P) 444 13740 = block13740n444 :=
  PivotSteps.join 13750 (row 22 25 25 P) 222 222 13740 block13740n222 block13962n222 block13740n222eq block13962n222eq
def block13297n887 := block13297n443 + (block13740n444 <<< 6091250)
theorem block13297n887eq : catRows 13750 (row 22 25 25 P) 887 13297 = block13297n887 :=
  PivotSteps.join 13750 (row 22 25 25 P) 443 444 13297 block13297n443 block13740n444 block13297n443eq block13740n444eq
def block12411n1773 := block12411n886 + (block13297n887 <<< 12182500)
theorem block12411n1773eq : catRows 13750 (row 22 25 25 P) 1773 12411 = block12411n1773 :=
  PivotSteps.join 13750 (row 22 25 25 P) 886 887 12411 block12411n886 block13297n887 block12411n886eq block13297n887eq
def block10638n3546 := block10638n1773 + (block12411n1773 <<< 24378750)
theorem block10638n3546eq : catRows 13750 (row 22 25 25 P) 3546 10638 = block10638n3546 :=
  PivotSteps.join 13750 (row 22 25 25 P) 1773 1773 10638 block10638n1773 block12411n1773 block10638n1773eq block12411n1773eq
def block7092n7092 := block7092n3546 + (block10638n3546 <<< 48757500)
theorem block7092n7092eq : catRows 13750 (row 22 25 25 P) 7092 7092 = block7092n7092 :=
  PivotSteps.join 13750 (row 22 25 25 P) 3546 3546 7092 block7092n3546 block10638n3546 block7092n3546eq block10638n3546eq
def block0n14184 := block0n7092 + (block7092n7092 <<< 97515000)
theorem block0n14184eq : catRows 13750 (row 22 25 25 P) 14184 0 = block0n14184 :=
  PivotSteps.join 13750 (row 22 25 25 P) 7092 7092 0 block0n7092 block7092n7092 block0n7092eq block7092n7092eq
def initialWord := block0n14184
theorem initialEq : catRows 13750 (row 22 25 25 P) 14184 0 = initialWord := block0n14184eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 13750 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 13750 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 13750 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 13750 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 13750 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 13750 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 13750 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 13750 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 13750 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 13750 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 13750 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 13750 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 13750 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 13750 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 13750 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 13750 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 13750 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 13750 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 13750 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 13750 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 13750 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 13750 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 13750 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 13750 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 13750 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 13750 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 13750 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 13750 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 13750 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 13750 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 13750 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 13750 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 13750 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 13750 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 13750 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 13750 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 13750 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 13750 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 13750 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 13750 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 13750 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 13750 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 13750 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 13750 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 13750 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 13750 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 13750 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 13750 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 13750 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 13750 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 13750 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 13750 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 13750 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 13750 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 13750 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 13750 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 13750 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 13750 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 13750 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 13750 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 13750 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 13750 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 13750 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 13750 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 13750 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 13750 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 13750 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 13750 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 13750 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 13750 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 13750 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 13750 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 13750 mask 10 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 13750 mask 10 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 13750 mask 10 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 13750 mask 10 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 13750 mask 10 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 13750 mask 10 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 13750 mask 10 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 13750 mask 10 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 13750 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 13750 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 13750 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 13750 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 13750 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 13750 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 13750 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 13750 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 13750 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 13750 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 13750 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 13750 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 13750 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 13750 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 13750 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 13750 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 13750 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 13750 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 13750 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 13750 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 13750 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 13750 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 13750 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 13750 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 13750 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 13750 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 13750 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 13750 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 13750 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 13750 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 13750 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 13750 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 13750 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 13750 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 13750 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 13750 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 13750 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 13750 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 13750 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 13750 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 13750 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 13750 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 13750 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 13750 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 13750 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 13750 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 13750 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 13750 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 13750 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 13750 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 13750 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 13750 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 13750 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 13750 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 13750 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 13750 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 13750 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 13750 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 13750 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 13750 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 13750 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 13750 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 13750 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 13750 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 13750 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 13750 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 13750 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 13750 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 13750 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 13750 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 13750 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 13750 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 13750 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 13750 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 13750 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 13750 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 13750 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 13750 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 13750 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 13750 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 13750 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 13750 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 13750 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 13750 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 13750 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 13750 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 13750 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 13750 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 13750 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 13750 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 13750 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 13750 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 13750 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 13750 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 13750 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 13750 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 13750 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 13750 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 13750 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 13750 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 13750 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 13750 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 13750 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 13750 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 13750 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 13750 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 13750 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 13750 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 13750 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 13750 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 13750 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 13750 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 13750 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 13750 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 13750 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 13750 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 13750 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 13750 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 13750 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 13750 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 13750 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 13750 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 13750 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 13750 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 13750 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 13750 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 13750 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 13750 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 13750 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 13750 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 13750 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 13750 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 13750 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 13750 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 13750 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 13750 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 13750 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 13750 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 13750 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 13750 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 13750 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 13750 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 13750 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 13750 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 13750 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 13750 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 13750 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 13750 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 13750 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 13750 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 13750 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 13750 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 13750 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 13750 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 13750 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 13750 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 13750 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 13750 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 13750 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 13750 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 13750 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 13750 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 13750 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 13750 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 13750 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 13750 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 13750 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 13750 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 13750 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 13750 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 13750 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 13750 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 13750 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 13750 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 13750 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 13750 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 13750 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 13750 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 13750 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 13750 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 13750 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 13750 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 13750 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 13750 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 13750 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 13750 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 13750 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 13750 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 13750 mask 11 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 13750 mask 11 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 13750 mask 11 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 13750 mask 11 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 13750 mask 11 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 13750 mask 11 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 13750 mask 11 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 13750 mask 11 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 13750 mask 11 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 13750 mask 11 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 13750 mask 11 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 13750 mask 11 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 13750 mask 11 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 13750 mask 11 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 13750 mask 11 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 13750 mask 11 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 13750 mask 11 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 13750 mask 11 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 13750 mask 11 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 13750 mask 11 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 13750 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 13750 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 13750 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 13750 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 13750 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 13750 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 13750 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 13750 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 13750 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 13750 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 13750 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 13750 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 13750 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 13750 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 13750 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 13750 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 13750 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 13750 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 13750 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 13750 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 13750 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 13750 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 13750 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 13750 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 13750 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 13750 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 13750 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 13750 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 13750 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 13750 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 13750 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 13750 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 13750 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 13750 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 13750 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 13750 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 13750 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 13750 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 13750 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 13750 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 13750 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 13750 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 13750 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 13750 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 13750 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 13750 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 13750 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 13750 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 13750 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 13750 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 13750 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 13750 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 13750 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 13750 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 13750 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 13750 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 13750 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 13750 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 13750 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 13750 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 13750 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 13750 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 13750 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 13750 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 13750 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 13750 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 13750 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 13750 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 13750 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 13750 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 13750 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 13750 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 13750 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 13750 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 13750 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 13750 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 13750 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 13750 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 13750 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 13750 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 13750 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 13750 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 13750 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 13750 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 13750 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 13750 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 13750 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 13750 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 13750 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 13750 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 13750 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 13750 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 13750 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 13750 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 13750 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 13750 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 13750 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 13750 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 13750 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 13750 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 13750 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 13750 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 13750 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 13750 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 13750 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 13750 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 13750 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 13750 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 13750 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 13750 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 13750 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 13750 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 13750 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 13750 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 13750 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 13750 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 13750 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 13750 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 13750 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 13750 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 13750 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 13750 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 13750 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 13750 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 13750 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 13750 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 13750 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 13750 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 13750 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 13750 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 13750 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 13750 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 13750 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 13750 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 13750 mask 12 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 13750 mask 12 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 13750 mask 12 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 13750 mask 12 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 13750 mask 12 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 13750 mask 12 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 13750 mask 12 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 13750 mask 12 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 13750 mask 12 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 13750 mask 12 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 13750 mask 12 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 13750 mask 12 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 13750 mask 12 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 13750 mask 12 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 13750 mask 12 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 13750 mask 12 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 13750 mask 12 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 13750 mask 12 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 13750 mask 12 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 13750 mask 12 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 13750 mask 12 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 13750 mask 12 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 13750 mask 12 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 13750 mask 12 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 13750 mask 12 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 13750 mask 12 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 13750 mask 12 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 13750 mask 12 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 13750 mask 13 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 13750 mask 13 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 13750 mask 13 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 13750 mask 13 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 13750 mask 13 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 13750 mask 13 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 13750 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 13750 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 13750 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 13750 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 13750 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 13750 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 13750 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 13750 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 13750 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 13750 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 13750 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 13750 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 13750 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 13750 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 13750 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 13750 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 13750 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 13750 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 13750 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 13750 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 13750 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 13750 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 13750 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 13750 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 13750 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 13750 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 13750 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 13750 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 13750 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 13750 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 13750 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 13750 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 13750 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 13750 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 13750 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 13750 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 13750 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 13750 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 13750 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 13750 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 13750 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 13750 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 13750 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 13750 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 13750 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 13750 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 13750 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 13750 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 13750 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 13750 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 13750 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 13750 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 13750 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 13750 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 13750 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 13750 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 13750 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 13750 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 13750 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 13750 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 13750 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 13750 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 13750 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 13750 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 13750 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 13750 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 13750 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 13750 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 13750 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 13750 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 13750 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 13750 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 13750 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 13750 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 13750 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 13750 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 13750 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 13750 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 13750 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 13750 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 13750 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 13750 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 13750 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 13750 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 13750 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 13750 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 13750 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 13750 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 13750 mask 13 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 13750 mask 13 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 13750 mask 13 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 13750 mask 13 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 13750 mask 13 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 13750 mask 13 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 13750 mask 13 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 13750 mask 13 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 13750 mask 13 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 13750 mask 13 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 13750 mask 13 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 13750 mask 13 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 13750 mask 13 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 13750 mask 13 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 13750 mask 13 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 13750 mask 13 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 13750 mask 13 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 13750 mask 13 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 13750 mask 13 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 13750 mask 13 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 13750 mask 13 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 13750 mask 13 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 13750 mask 13 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 13750 mask 13 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 13750 mask 13 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 13750 mask 13 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 13750 mask 13 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 13750 mask 13 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 13750 mask 13 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 13750 mask 13 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 13750 mask 13 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 13750 mask 13 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 13750 mask 13 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 13750 mask 13 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 13750 mask 14 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 13750 mask 14 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 13750 mask 14 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 13750 mask 14 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 13750 mask 14 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 13750 mask 14 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 13750 mask 14 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 13750 mask 14 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 13750 mask 14 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 13750 mask 14 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 13750 mask 14 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 13750 mask 14 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 13750 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 13750 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 13750 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 13750 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 13750 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 13750 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 13750 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 13750 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 13750 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 13750 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 13750 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 13750 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 13750 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 13750 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 13750 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 13750 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 13750 mask 14 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 13750 mask 14 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 13750 mask 14 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 13750 mask 14 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 13750 mask 14 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 13750 mask 14 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 13750 mask 14 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 13750 mask 14 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 13750 mask 14 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 13750 mask 14 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 13750 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 13750 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 13750 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 13750 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 13750 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 13750 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 13750 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 13750 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 13750 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 13750 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 13750 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 13750 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 13750 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 13750 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 13750 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 13750 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 13750 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 13750 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 13750 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 13750 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 13750 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 13750 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 13750 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 13750 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 13750 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 13750 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 13750 mask 14 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 13750 mask 14 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 13750 mask 14 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 13750 mask 14 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 13750 mask 14 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 13750 mask 14 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 13750 mask 14 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 13750 mask 14 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 13750 mask 14 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 13750 mask 14 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 13750 mask 14 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 13750 mask 14 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 13750 mask 14 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 13750 mask 14 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 13750 mask 14 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 13750 mask 14 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 13750 mask 14 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 13750 mask 14 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 13750 mask 14 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 13750 mask 14 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 13750 mask 14 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 13750 mask 14 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 13750 mask 14 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 13750 mask 14 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 13750 mask 14 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 13750 mask 14 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 13750 mask 14 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 13750 mask 14 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 13750 mask 14 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 13750 mask 14 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 13750 mask 14 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 13750 mask 14 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 13750 mask 14 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 13750 mask 14 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 13750 mask 14 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 13750 mask 14 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 13750 mask 14 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 13750 mask 14 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 13750 mask 15 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 13750 mask 15 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 13750 mask 15 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 13750 mask 15 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 13750 mask 15 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 13750 mask 15 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 13750 mask 15 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 13750 mask 15 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 13750 mask 15 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 13750 mask 15 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 13750 mask 15 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 13750 mask 15 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 13750 mask 15 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 13750 mask 15 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 13750 mask 15 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 13750 mask 15 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 13750 mask 15 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 13750 mask 15 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 13750 mask 15 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 13750 mask 15 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 13750 mask 15 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 13750 mask 15 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 13750 mask 15 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 13750 mask 15 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 13750 mask 15 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 13750 mask 15 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 13750 mask 15 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 13750 mask 15 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 13750 mask 15 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 13750 mask 15 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 13750 mask 15 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 13750 mask 15 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 13750 mask 15 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 13750 mask 15 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 13750 mask 15 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 13750 mask 15 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 13750 mask 15 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 13750 mask 15 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 13750 mask 15 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 13750 mask 15 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 13750 mask 15 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 13750 mask 15 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 13750 mask 15 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 13750 mask 15 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 13750 mask 15 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 13750 mask 15 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 13750 mask 15 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 13750 mask 15 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 13750 mask 15 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 13750 mask 15 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 13750 mask 15 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 13750 mask 15 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 13750 mask 15 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 13750 mask 15 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 13750 mask 15 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 13750 mask 15 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 13750 mask 15 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 13750 mask 15 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 13750 mask 15 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 13750 mask 15 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 13750 mask 15 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 13750 mask 15 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 13750 mask 15 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 13750 mask 15 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 13750 mask 15 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 13750 mask 15 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 13750 mask 15 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 13750 mask 15 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 13750 mask 15 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 13750 mask 15 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 13750 mask 15 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 13750 mask 15 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 13750 mask 15 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 13750 mask 15 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 13750 mask 15 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 13750 mask 15 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 13750 mask 15 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 13750 mask 15 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 13750 mask 15 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 13750 mask 15 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 13750 mask 15 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 13750 mask 15 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 13750 mask 15 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 13750 mask 15 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 13750 mask 16 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 13750 mask 16 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 13750 mask 16 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 13750 mask 16 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 13750 mask 16 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 13750 mask 16 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 13750 mask 16 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 13750 mask 16 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 13750 mask 16 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 13750 mask 16 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 13750 mask 16 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 13750 mask 16 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 13750 mask 16 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 13750 mask 16 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 13750 mask 16 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 13750 mask 16 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 13750 mask 16 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 13750 mask 16 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 13750 mask 16 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 13750 mask 16 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 13750 mask 16 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 13750 mask 16 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 13750 mask 16 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 13750 mask 16 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 13750 mask 16 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 13750 mask 16 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 13750 mask 16 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 13750 mask 16 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 13750 mask 16 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 13750 mask 16 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 13750 mask 16 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 13750 mask 16 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 13750 mask 16 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 13750 mask 16 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 13750 mask 16 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 13750 mask 16 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 13750 mask 16 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 13750 mask 16 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 13750 mask 16 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 13750 mask 16 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 13750 mask 16 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 13750 mask 16 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 13750 mask 16 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 13750 mask 16 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 13750 mask 16 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 13750 mask 16 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 13750 mask 16 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 13750 mask 16 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 13750 mask 16 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 13750 mask 16 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 13750 mask 16 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 13750 mask 16 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 13750 mask 16 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 13750 mask 16 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 13750 mask 16 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 13750 mask 16 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 13750 mask 16 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 13750 mask 16 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 13750 mask 16 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 13750 mask 16 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 13750 mask 16 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 13750 mask 16 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 13750 mask 16 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 13750 mask 16 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 13750 mask 16 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 13750 mask 16 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 13750 mask 16 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 13750 mask 16 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 13750 mask 16 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 13750 mask 16 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 13750 mask 17 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 13750 mask 17 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 13750 mask 17 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 13750 mask 17 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 13750 mask 17 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 13750 mask 17 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 13750 mask 17 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 13750 mask 17 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 13750 mask 17 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 13750 mask 17 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 13750 mask 17 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 13750 mask 17 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 13750 mask 17 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 13750 mask 17 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 13750 mask 17 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 13750 mask 17 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 13750 mask 17 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 13750 mask 17 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 13750 mask 17 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 13750 mask 17 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 13750 mask 17 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 13750 mask 17 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 13750 mask 17 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 13750 mask 17 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 13750 mask 17 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 13750 mask 17 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 13750 mask 17 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 13750 mask 17 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 13750 mask 17 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 13750 mask 17 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 13750 mask 17 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 13750 mask 17 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 13750 mask 17 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 13750 mask 17 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 13750 mask 17 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 13750 mask 17 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 13750 mask 17 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 13750 mask 17 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 13750 mask 17 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 13750 mask 17 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 13750 mask 17 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 13750 mask 17 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 13750 mask 17 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 13750 mask 17 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 13750 mask 17 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 13750 mask 17 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 13750 mask 17 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 13750 mask 17 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 13750 mask 17 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 13750 mask 17 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 13750 mask 17 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 13750 mask 17 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 13750 mask 17 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 13750 mask 17 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 13750 mask 17 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 13750 mask 17 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 13750 mask 17 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 13750 mask 17 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 13750 mask 18 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 13750 mask 18 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 13750 mask 18 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 13750 mask 18 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 13750 mask 18 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 13750 mask 18 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 13750 mask 18 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 13750 mask 18 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 13750 mask 18 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 13750 mask 18 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 13750 mask 18 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 13750 mask 18 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 13750 mask 18 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 13750 mask 18 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 13750 mask 18 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 13750 mask 18 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 13750 mask 18 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 13750 mask 18 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 13750 mask 18 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 13750 mask 18 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 13750 mask 18 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 13750 mask 18 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 13750 mask 18 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 13750 mask 18 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 13750 mask 18 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 13750 mask 18 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 13750 mask 18 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 13750 mask 18 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 13750 mask 18 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 13750 mask 18 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 13750 mask 18 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 13750 mask 18 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 13750 mask 18 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 13750 mask 18 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 13750 mask 18 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 13750 mask 18 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 13750 mask 18 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 13750 mask 18 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 13750 mask 18 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 13750 mask 18 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 13750 mask 18 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 13750 mask 18 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 13750 mask 18 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 13750 mask 18 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 13750 mask 18 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 13750 mask 18 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 13750 mask 18 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 13750 mask 18 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 13750 mask 18 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 13750 mask 18 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 13750 mask 19 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 13750 mask 19 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 13750 mask 19 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 13750 mask 19 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 13750 mask 19 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 13750 mask 19 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 13750 mask 19 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 13750 mask 19 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 13750 mask 19 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 13750 mask 19 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 13750 mask 19 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 13750 mask 19 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 13750 mask 19 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 13750 mask 19 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 13750 mask 19 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 13750 mask 19 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 13750 mask 19 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 13750 mask 19 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 13750 mask 19 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 13750 mask 19 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 13750 mask 19 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 13750 mask 19 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 13750 mask 19 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 13750 mask 19 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 13750 mask 19 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 13750 mask 19 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 13750 mask 19 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 13750 mask 19 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 13750 mask 19 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 13750 mask 19 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 13750 mask 19 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 13750 mask 19 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 13750 mask 19 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 13750 mask 19 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 13750 mask 19 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 13750 mask 19 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 13750 mask 19 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 13750 mask 19 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 13750 mask 19 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 13750 mask 19 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 13750 mask 19 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 13750 mask 19 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 13750 mask 20 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 13750 mask 20 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 13750 mask 20 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 13750 mask 20 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 13750 mask 20 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 13750 mask 20 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 13750 mask 20 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 13750 mask 20 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 13750 mask 20 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 13750 mask 20 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 13750 mask 20 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 13750 mask 20 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 13750 mask 20 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 13750 mask 20 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 13750 mask 20 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 13750 mask 20 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 13750 mask 20 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 13750 mask 20 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 13750 mask 20 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 13750 mask 20 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 13750 mask 20 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 13750 mask 20 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 13750 mask 20 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 13750 mask 20 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 13750 mask 20 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 13750 mask 20 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 13750 mask 20 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 13750 mask 20 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 13750 mask 20 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 13750 mask 20 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 13750 mask 20 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 13750 mask 20 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 13750 mask 20 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 13750 mask 20 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 13750 mask 20 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 13750 mask 20 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 13750 mask 21 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 13750 mask 21 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 13750 mask 21 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 13750 mask 21 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 13750 mask 21 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 13750 mask 21 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 13750 mask 21 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 13750 mask 21 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 13750 mask 21 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 13750 mask 21 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 13750 mask 21 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 13750 mask 21 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 13750 mask 21 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 13750 mask 21 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 13750 mask 21 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 13750 mask 21 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 13750 mask 21 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 13750 mask 21 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 13750 mask 21 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 13750 mask 21 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 13750 mask 21 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 13750 mask 21 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 13750 mask 21 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 13750 mask 21 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 13750 mask 21 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 13750 mask 21 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 13750 mask 21 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 13750 mask 21 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 13750 mask 21 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 13750 mask 21 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 13750 mask 22 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 13750 mask 22 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 13750 mask 22 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 13750 mask 22 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 13750 mask 22 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 13750 mask 22 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 13750 mask 22 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 13750 mask 22 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 13750 mask 22 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 13750 mask 22 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 13750 mask 22 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 13750 mask 22 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 13750 mask 22 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 13750 mask 22 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 13750 mask 22 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 13750 mask 22 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 13750 mask 22 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 13750 mask 22 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 13750 mask 22 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 13750 mask 22 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 13750 mask 22 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 13750 mask 22 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 13750 mask 22 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 13750 mask 22 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 13750 mask 22 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 13750 mask 22 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 13750 mask 22 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 13750 mask 22 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 13750 mask 23 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 13750 mask 23 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 13750 mask 23 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 13750 mask 23 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 13750 mask 23 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 13750 mask 23 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 13750 mask 23 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 13750 mask 23 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 13750 mask 23 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 13750 mask 23 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 13750 mask 23 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 13750 mask 23 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 13750 mask 23 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 13750 mask 23 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 13750 mask 23 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 13750 mask 23 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 13750 mask 23 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 13750 mask 23 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 13750 mask 23 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 13750 mask 23 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 13750 mask 23 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 13750 mask 23 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 13750 mask 23 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 13750 mask 23 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 13750 mask 24 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 13750 mask 24 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 13750 mask 24 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 13750 mask 24 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 13750 mask 24 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 13750 mask 24 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 13750 mask 24 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 13750 mask 24 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 13750 mask 24 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 13750 mask 24 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 13750 mask 24 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 13750 mask 24 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 13750 mask 24 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 13750 mask 24 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 13750 mask 24 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 13750 mask 24 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 13750 mask 24 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 13750 mask 24 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 13750 mask 24 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 13750 mask 24 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 13750 mask 25 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 13750 mask 25 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 13750 mask 25 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 13750 mask 25 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 13750 mask 25 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 13750 mask 25 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 13750 mask 25 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 13750 mask 25 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 13750 mask 25 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 13750 mask 25 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 13750 mask 25 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 13750 mask 25 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 13750 mask 25 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 13750 mask 25 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 13750 mask 25 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 13750 mask 25 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 13750 mask 25 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 13750 mask 25 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 13750 mask 25 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 13750 mask 25 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 13750 mask 26 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 13750 mask 26 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 13750 mask 26 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 13750 mask 26 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 13750 mask 26 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 13750 mask 26 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 13750 mask 26 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 13750 mask 26 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 13750 mask 26 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 13750 mask 26 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 13750 mask 26 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 13750 mask 26 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 13750 mask 26 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 13750 mask 26 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 13750 mask 26 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 13750 mask 26 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 13750 mask 27 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 13750 mask 27 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 13750 mask 27 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 13750 mask 27 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 13750 mask 27 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 13750 mask 27 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 13750 mask 27 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 13750 mask 27 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 13750 mask 27 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 13750 mask 27 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 13750 mask 27 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 13750 mask 27 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 13750 mask 27 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 13750 mask 27 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 13750 mask 27 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 13750 mask 27 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 13750 mask 28 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 13750 mask 28 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 13750 mask 28 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 13750 mask 28 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 13750 mask 28 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 13750 mask 28 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 13750 mask 28 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 13750 mask 28 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 13750 mask 28 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 13750 mask 28 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 13750 mask 28 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 13750 mask 28 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 13750 mask 29 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 13750 mask 29 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 13750 mask 29 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 13750 mask 29 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 13750 mask 29 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 13750 mask 29 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 13750 mask 29 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 13750 mask 29 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 13750 mask 29 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 13750 mask 29 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 13750 mask 29 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 13750 mask 29 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 13750 mask 30 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 13750 mask 30 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 13750 mask 30 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 13750 mask 30 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 13750 mask 30 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 13750 mask 30 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 13750 mask 30 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 13750 mask 30 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 13750 mask 30 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 13750 mask 30 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 13750 mask 30 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 13750 mask 30 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 13750 mask 31 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 13750 mask 31 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 13750 mask 31 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 13750 mask 31 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 13750 mask 31 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 13750 mask 31 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 13750 mask 31 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 13750 mask 31 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 13750 mask 31 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 13750 mask 31 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 13750 mask 32 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 13750 mask 32 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 13750 mask 32 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 13750 mask 32 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 13750 mask 32 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 13750 mask 32 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 13750 mask 32 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 13750 mask 32 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 13750 mask 33 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 13750 mask 33 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 13750 mask 33 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 13750 mask 33 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 13750 mask 33 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 13750 mask 33 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 13750 mask 33 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 13750 mask 33 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 13750 mask 34 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 13750 mask 34 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 13750 mask 34 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 13750 mask 34 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 13750 mask 34 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 13750 mask 34 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 13750 mask 34 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 13750 mask 34 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 13750 mask 35 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 13750 mask 35 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 13750 mask 35 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 13750 mask 35 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 13750 mask 35 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 13750 mask 35 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 13750 mask 36 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 13750 mask 36 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 13750 mask 36 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 13750 mask 36 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 13750 mask 36 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 13750 mask 36 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 13750 mask 36 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 13750 mask 36 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 13750 mask 37 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 13750 mask 37 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 13750 mask 37 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 13750 mask 37 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 13750 mask 38 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 13750 mask 38 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 13750 mask 38 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 13750 mask 38 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 13750 mask 38 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 13750 mask 38 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 13750 mask 39 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 13750 mask 39 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 13750 mask 39 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 13750 mask 39 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 13750 mask 39 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 13750 mask 39 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 13750 mask 40 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 13750 mask 40 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 13750 mask 40 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 13750 mask 40 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 13750 mask 41 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 13750 mask 41 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 13750 mask 41 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 13750 mask 41 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 13750 mask 42 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 13750 mask 42 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 13750 mask 42 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 13750 mask 42 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 13750 mask 43 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 13750 mask 43 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 13750 mask 43 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 13750 mask 43 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 13750 mask 44 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 13750 mask 44 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 13750 mask 44 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 13750 mask 44 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 13750 mask 45 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 13750 mask 45 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 13750 mask 46 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 13750 mask 46 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z650 : State := eval% ((advance 13750 mask 46 z649).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step649 : advance 13750 mask 46 z649 = some z650 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z651 : State := eval% ((advance 13750 mask 47 z650).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step650 : advance 13750 mask 47 z650 = some z651 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z652 : State := eval% ((advance 13750 mask 48 z651).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step651 : advance 13750 mask 48 z651 = some z652 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z653 : State := eval% ((advance 13750 mask 48 z652).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step652 : advance 13750 mask 48 z652 = some z653 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z654 : State := eval% ((advance 13750 mask 49 z653).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step653 : advance 13750 mask 49 z653 = some z654 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z655 : State := eval% ((advance 13750 mask 50 z654).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step654 : advance 13750 mask 50 z654 = some z655 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z656 : State := eval% ((advance 13750 mask 51 z655).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step655 : advance 13750 mask 51 z655 = some z656 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 : State := eval% ((advance 13750 mask 52 z656).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step656 : advance 13750 mask 52 z656 = some z657 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z658 : State := eval% ((advance 13750 mask 53 z657).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step657 : advance 13750 mask 53 z657 = some z658 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z659 : State := eval% ((advance 13750 mask 54 z658).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step658 : advance 13750 mask 54 z658 = some z659 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z660 : State := eval% ((advance 13750 mask 55 z659).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step659 : advance 13750 mask 55 z659 = some z660 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z661 : State := eval% ((advance 13750 mask 56 z660).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step660 : advance 13750 mask 56 z660 = some z661 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z662 : State := eval% ((advance 13750 mask 57 z661).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step661 : advance 13750 mask 57 z661 = some z662 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 : State := eval% ((advance 13750 mask 58 z662).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step662 : advance 13750 mask 58 z662 = some z663 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z664 : State := eval% ((advance 13750 mask 60 z663).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step663 : advance 13750 mask 60 z663 = some z664 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z665 : State := eval% ((advance 13750 mask 61 z664).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step664 : advance 13750 mask 61 z664 = some z665 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z666 : State := eval% ((advance 13750 mask 63 z665).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step665 : advance 13750 mask 63 z665 = some z666 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z667 : State := eval% ((advance 13750 mask 64 z666).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step666 : advance 13750 mask 64 z666 = some z667 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z668 : State := eval% ((advance 13750 mask 66 z667).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step667 : advance 13750 mask 66 z667 = some z668 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z669 : State := eval% ((advance 13750 mask 68 z668).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step668 : advance 13750 mask 68 z668 = some z669 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 : State := eval% ((advance 13750 mask 70 z669).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step669 : advance 13750 mask 70 z669 = some z670 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z671 : State := eval% ((advance 13750 mask 73 z670).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step670 : advance 13750 mask 73 z670 = some z671 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z672 : State := eval% ((advance 13750 mask 76 z671).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step671 : advance 13750 mask 76 z671 = some z672 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z673 : State := eval% ((advance 13750 mask 79 z672).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step672 : advance 13750 mask 79 z672 = some z673 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z674 : State := eval% ((advance 13750 mask 82 z673).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step673 : advance 13750 mask 82 z673 = some z674 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z675 : State := eval% ((advance 13750 mask 86 z674).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step674 : advance 13750 mask 86 z674 = some z675 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z676 : State := eval% ((advance 13750 mask 90 z675).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step675 : advance 13750 mask 90 z675 = some z676 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z677 : State := eval% ((advance 13750 mask 96 z676).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step676 : advance 13750 mask 96 z676 = some z677 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z678 : State := eval% ((advance 13750 mask 102 z677).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step677 : advance 13750 mask 102 z677 = some z678 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z679 : State := eval% ((advance 13750 mask 109 z678).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step678 : advance 13750 mask 109 z678 = some z679 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z680 : State := eval% ((advance 13750 mask 119 z679).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step679 : advance 13750 mask 119 z679 = some z680 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z681 : State := eval% ((advance 13750 mask 131 z680).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step680 : advance 13750 mask 131 z680 = some z681 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 : State := eval% ((advance 13750 mask 148 z681).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step681 : advance 13750 mask 148 z681 = some z682 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z683 : State := eval% ((advance 13750 mask 173 z682).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step682 : advance 13750 mask 173 z682 = some z683 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z684 : State := eval% ((advance 13750 mask 217 z683).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step683 : advance 13750 mask 217 z683 = some z684 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z685 : State := eval% ((advance 13750 mask 315 z684).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step684 : advance 13750 mask 315 z684 = some z685 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z686 : State := eval% ((advance 13750 mask 164 z685).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step685 : advance 13750 mask 164 z685 = some z686 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 13750 mask 1 z686 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 22 25 25 197 P 14142 ops=true :=
  PivotSteps.verify_of_pass 22 25 25 197 P 14142 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 13750 mask 10 14132 z0 z1 step0 (PivotSteps.append 13750 mask 10 14122 z1 z2 step1 (PivotSteps.append 13750 mask 10 14112 z2 z3 step2 (PivotSteps.append 13750 mask 10 14102 z3 z4 step3 (PivotSteps.append 13750 mask 10 14092 z4 z5 step4 (PivotSteps.append 13750 mask 10 14082 z5 z6 step5 (PivotSteps.append 13750 mask 10 14072 z6 z7 step6 (PivotSteps.append 13750 mask 10 14062 z7 z8 step7 (PivotSteps.append 13750 mask 10 14052 z8 z9 step8 (PivotSteps.append 13750 mask 10 14042 z9 z10 step9 (PivotSteps.append 13750 mask 10 14032 z10 z11 step10 (PivotSteps.append 13750 mask 10 14022 z11 z12 step11 (PivotSteps.append 13750 mask 10 14012 z12 z13 step12 (PivotSteps.append 13750 mask 10 14002 z13 z14 step13 (PivotSteps.append 13750 mask 10 13992 z14 z15 step14 (PivotSteps.append 13750 mask 10 13982 z15 z16 step15 (PivotSteps.append 13750 mask 10 13972 z16 z17 step16 (PivotSteps.append 13750 mask 10 13962 z17 z18 step17 (PivotSteps.append 13750 mask 10 13952 z18 z19 step18 (PivotSteps.append 13750 mask 10 13942 z19 z20 step19 (PivotSteps.append 13750 mask 10 13932 z20 z21 step20 (PivotSteps.append 13750 mask 10 13922 z21 z22 step21 (PivotSteps.append 13750 mask 10 13912 z22 z23 step22 (PivotSteps.append 13750 mask 10 13902 z23 z24 step23 (PivotSteps.append 13750 mask 10 13892 z24 z25 step24 (PivotSteps.append 13750 mask 10 13882 z25 z26 step25 (PivotSteps.append 13750 mask 10 13872 z26 z27 step26 (PivotSteps.append 13750 mask 10 13862 z27 z28 step27 (PivotSteps.append 13750 mask 10 13852 z28 z29 step28 (PivotSteps.append 13750 mask 10 13842 z29 z30 step29 (PivotSteps.append 13750 mask 10 13832 z30 z31 step30 (PivotSteps.append 13750 mask 10 13822 z31 z32 step31 (PivotSteps.append 13750 mask 10 13812 z32 z33 step32 (PivotSteps.append 13750 mask 10 13802 z33 z34 step33 (PivotSteps.append 13750 mask 10 13792 z34 z35 step34 (PivotSteps.append 13750 mask 10 13782 z35 z36 step35 (PivotSteps.append 13750 mask 10 13772 z36 z37 step36 (PivotSteps.append 13750 mask 10 13762 z37 z38 step37 (PivotSteps.append 13750 mask 10 13752 z38 z39 step38 (PivotSteps.append 13750 mask 10 13742 z39 z40 step39 (PivotSteps.append 13750 mask 11 13731 z40 z41 step40 (PivotSteps.append 13750 mask 11 13720 z41 z42 step41 (PivotSteps.append 13750 mask 11 13709 z42 z43 step42 (PivotSteps.append 13750 mask 11 13698 z43 z44 step43 (PivotSteps.append 13750 mask 11 13687 z44 z45 step44 (PivotSteps.append 13750 mask 11 13676 z45 z46 step45 (PivotSteps.append 13750 mask 11 13665 z46 z47 step46 (PivotSteps.append 13750 mask 11 13654 z47 z48 step47 (PivotSteps.append 13750 mask 11 13643 z48 z49 step48 (PivotSteps.append 13750 mask 11 13632 z49 z50 step49 (PivotSteps.append 13750 mask 11 13621 z50 z51 step50 (PivotSteps.append 13750 mask 11 13610 z51 z52 step51 (PivotSteps.append 13750 mask 11 13599 z52 z53 step52 (PivotSteps.append 13750 mask 11 13588 z53 z54 step53 (PivotSteps.append 13750 mask 11 13577 z54 z55 step54 (PivotSteps.append 13750 mask 11 13566 z55 z56 step55 (PivotSteps.append 13750 mask 11 13555 z56 z57 step56 (PivotSteps.append 13750 mask 11 13544 z57 z58 step57 (PivotSteps.append 13750 mask 11 13533 z58 z59 step58 (PivotSteps.append 13750 mask 11 13522 z59 z60 step59 (PivotSteps.append 13750 mask 11 13511 z60 z61 step60 (PivotSteps.append 13750 mask 11 13500 z61 z62 step61 (PivotSteps.append 13750 mask 11 13489 z62 z63 step62 (PivotSteps.append 13750 mask 11 13478 z63 z64 step63 (PivotSteps.append 13750 mask 11 13467 z64 z65 step64 (PivotSteps.append 13750 mask 11 13456 z65 z66 step65 (PivotSteps.append 13750 mask 11 13445 z66 z67 step66 (PivotSteps.append 13750 mask 11 13434 z67 z68 step67 (PivotSteps.append 13750 mask 11 13423 z68 z69 step68 (PivotSteps.append 13750 mask 11 13412 z69 z70 step69 (PivotSteps.append 13750 mask 11 13401 z70 z71 step70 (PivotSteps.append 13750 mask 11 13390 z71 z72 step71 (PivotSteps.append 13750 mask 11 13379 z72 z73 step72 (PivotSteps.append 13750 mask 11 13368 z73 z74 step73 (PivotSteps.append 13750 mask 11 13357 z74 z75 step74 (PivotSteps.append 13750 mask 11 13346 z75 z76 step75 (PivotSteps.append 13750 mask 11 13335 z76 z77 step76 (PivotSteps.append 13750 mask 11 13324 z77 z78 step77 (PivotSteps.append 13750 mask 11 13313 z78 z79 step78 (PivotSteps.append 13750 mask 11 13302 z79 z80 step79 (PivotSteps.append 13750 mask 11 13291 z80 z81 step80 (PivotSteps.append 13750 mask 11 13280 z81 z82 step81 (PivotSteps.append 13750 mask 11 13269 z82 z83 step82 (PivotSteps.append 13750 mask 11 13258 z83 z84 step83 (PivotSteps.append 13750 mask 11 13247 z84 z85 step84 (PivotSteps.append 13750 mask 11 13236 z85 z86 step85 (PivotSteps.append 13750 mask 11 13225 z86 z87 step86 (PivotSteps.append 13750 mask 11 13214 z87 z88 step87 (PivotSteps.append 13750 mask 11 13203 z88 z89 step88 (PivotSteps.append 13750 mask 11 13192 z89 z90 step89 (PivotSteps.append 13750 mask 11 13181 z90 z91 step90 (PivotSteps.append 13750 mask 11 13170 z91 z92 step91 (PivotSteps.append 13750 mask 11 13159 z92 z93 step92 (PivotSteps.append 13750 mask 11 13148 z93 z94 step93 (PivotSteps.append 13750 mask 11 13137 z94 z95 step94 (PivotSteps.append 13750 mask 11 13126 z95 z96 step95 (PivotSteps.append 13750 mask 11 13115 z96 z97 step96 (PivotSteps.append 13750 mask 11 13104 z97 z98 step97 (PivotSteps.append 13750 mask 11 13093 z98 z99 step98 (PivotSteps.append 13750 mask 11 13082 z99 z100 step99 (PivotSteps.append 13750 mask 11 13071 z100 z101 step100 (PivotSteps.append 13750 mask 11 13060 z101 z102 step101 (PivotSteps.append 13750 mask 11 13049 z102 z103 step102 (PivotSteps.append 13750 mask 11 13038 z103 z104 step103 (PivotSteps.append 13750 mask 11 13027 z104 z105 step104 (PivotSteps.append 13750 mask 11 13016 z105 z106 step105 (PivotSteps.append 13750 mask 11 13005 z106 z107 step106 (PivotSteps.append 13750 mask 11 12994 z107 z108 step107 (PivotSteps.append 13750 mask 11 12983 z108 z109 step108 (PivotSteps.append 13750 mask 11 12972 z109 z110 step109 (PivotSteps.append 13750 mask 11 12961 z110 z111 step110 (PivotSteps.append 13750 mask 11 12950 z111 z112 step111 (PivotSteps.append 13750 mask 11 12939 z112 z113 step112 (PivotSteps.append 13750 mask 11 12928 z113 z114 step113 (PivotSteps.append 13750 mask 11 12917 z114 z115 step114 (PivotSteps.append 13750 mask 11 12906 z115 z116 step115 (PivotSteps.append 13750 mask 11 12895 z116 z117 step116 (PivotSteps.append 13750 mask 11 12884 z117 z118 step117 (PivotSteps.append 13750 mask 11 12873 z118 z119 step118 (PivotSteps.append 13750 mask 11 12862 z119 z120 step119 (PivotSteps.append 13750 mask 11 12851 z120 z121 step120 (PivotSteps.append 13750 mask 11 12840 z121 z122 step121 (PivotSteps.append 13750 mask 11 12829 z122 z123 step122 (PivotSteps.append 13750 mask 11 12818 z123 z124 step123 (PivotSteps.append 13750 mask 11 12807 z124 z125 step124 (PivotSteps.append 13750 mask 11 12796 z125 z126 step125 (PivotSteps.append 13750 mask 11 12785 z126 z127 step126 (PivotSteps.append 13750 mask 11 12774 z127 z128 step127 (PivotSteps.append 13750 mask 11 12763 z128 z129 step128 (PivotSteps.append 13750 mask 11 12752 z129 z130 step129 (PivotSteps.append 13750 mask 11 12741 z130 z131 step130 (PivotSteps.append 13750 mask 11 12730 z131 z132 step131 (PivotSteps.append 13750 mask 11 12719 z132 z133 step132 (PivotSteps.append 13750 mask 11 12708 z133 z134 step133 (PivotSteps.append 13750 mask 11 12697 z134 z135 step134 (PivotSteps.append 13750 mask 11 12686 z135 z136 step135 (PivotSteps.append 13750 mask 11 12675 z136 z137 step136 (PivotSteps.append 13750 mask 11 12664 z137 z138 step137 (PivotSteps.append 13750 mask 11 12653 z138 z139 step138 (PivotSteps.append 13750 mask 11 12642 z139 z140 step139 (PivotSteps.append 13750 mask 11 12631 z140 z141 step140 (PivotSteps.append 13750 mask 11 12620 z141 z142 step141 (PivotSteps.append 13750 mask 11 12609 z142 z143 step142 (PivotSteps.append 13750 mask 11 12598 z143 z144 step143 (PivotSteps.append 13750 mask 12 12586 z144 z145 step144 (PivotSteps.append 13750 mask 12 12574 z145 z146 step145 (PivotSteps.append 13750 mask 12 12562 z146 z147 step146 (PivotSteps.append 13750 mask 12 12550 z147 z148 step147 (PivotSteps.append 13750 mask 12 12538 z148 z149 step148 (PivotSteps.append 13750 mask 12 12526 z149 z150 step149 (PivotSteps.append 13750 mask 12 12514 z150 z151 step150 (PivotSteps.append 13750 mask 12 12502 z151 z152 step151 (PivotSteps.append 13750 mask 12 12490 z152 z153 step152 (PivotSteps.append 13750 mask 12 12478 z153 z154 step153 (PivotSteps.append 13750 mask 12 12466 z154 z155 step154 (PivotSteps.append 13750 mask 12 12454 z155 z156 step155 (PivotSteps.append 13750 mask 12 12442 z156 z157 step156 (PivotSteps.append 13750 mask 12 12430 z157 z158 step157 (PivotSteps.append 13750 mask 12 12418 z158 z159 step158 (PivotSteps.append 13750 mask 12 12406 z159 z160 step159 (PivotSteps.append 13750 mask 12 12394 z160 z161 step160 (PivotSteps.append 13750 mask 12 12382 z161 z162 step161 (PivotSteps.append 13750 mask 12 12370 z162 z163 step162 (PivotSteps.append 13750 mask 12 12358 z163 z164 step163 (PivotSteps.append 13750 mask 12 12346 z164 z165 step164 (PivotSteps.append 13750 mask 12 12334 z165 z166 step165 (PivotSteps.append 13750 mask 12 12322 z166 z167 step166 (PivotSteps.append 13750 mask 12 12310 z167 z168 step167 (PivotSteps.append 13750 mask 12 12298 z168 z169 step168 (PivotSteps.append 13750 mask 12 12286 z169 z170 step169 (PivotSteps.append 13750 mask 12 12274 z170 z171 step170 (PivotSteps.append 13750 mask 12 12262 z171 z172 step171 (PivotSteps.append 13750 mask 12 12250 z172 z173 step172 (PivotSteps.append 13750 mask 12 12238 z173 z174 step173 (PivotSteps.append 13750 mask 12 12226 z174 z175 step174 (PivotSteps.append 13750 mask 12 12214 z175 z176 step175 (PivotSteps.append 13750 mask 12 12202 z176 z177 step176 (PivotSteps.append 13750 mask 12 12190 z177 z178 step177 (PivotSteps.append 13750 mask 12 12178 z178 z179 step178 (PivotSteps.append 13750 mask 12 12166 z179 z180 step179 (PivotSteps.append 13750 mask 12 12154 z180 z181 step180 (PivotSteps.append 13750 mask 12 12142 z181 z182 step181 (PivotSteps.append 13750 mask 12 12130 z182 z183 step182 (PivotSteps.append 13750 mask 12 12118 z183 z184 step183 (PivotSteps.append 13750 mask 12 12106 z184 z185 step184 (PivotSteps.append 13750 mask 12 12094 z185 z186 step185 (PivotSteps.append 13750 mask 12 12082 z186 z187 step186 (PivotSteps.append 13750 mask 12 12070 z187 z188 step187 (PivotSteps.append 13750 mask 12 12058 z188 z189 step188 (PivotSteps.append 13750 mask 12 12046 z189 z190 step189 (PivotSteps.append 13750 mask 12 12034 z190 z191 step190 (PivotSteps.append 13750 mask 12 12022 z191 z192 step191 (PivotSteps.append 13750 mask 12 12010 z192 z193 step192 (PivotSteps.append 13750 mask 12 11998 z193 z194 step193 (PivotSteps.append 13750 mask 12 11986 z194 z195 step194 (PivotSteps.append 13750 mask 12 11974 z195 z196 step195 (PivotSteps.append 13750 mask 12 11962 z196 z197 step196 (PivotSteps.append 13750 mask 12 11950 z197 z198 step197 (PivotSteps.append 13750 mask 12 11938 z198 z199 step198 (PivotSteps.append 13750 mask 12 11926 z199 z200 step199 (PivotSteps.append 13750 mask 12 11914 z200 z201 step200 (PivotSteps.append 13750 mask 12 11902 z201 z202 step201 (PivotSteps.append 13750 mask 12 11890 z202 z203 step202 (PivotSteps.append 13750 mask 12 11878 z203 z204 step203 (PivotSteps.append 13750 mask 12 11866 z204 z205 step204 (PivotSteps.append 13750 mask 12 11854 z205 z206 step205 (PivotSteps.append 13750 mask 12 11842 z206 z207 step206 (PivotSteps.append 13750 mask 12 11830 z207 z208 step207 (PivotSteps.append 13750 mask 12 11818 z208 z209 step208 (PivotSteps.append 13750 mask 12 11806 z209 z210 step209 (PivotSteps.append 13750 mask 12 11794 z210 z211 step210 (PivotSteps.append 13750 mask 12 11782 z211 z212 step211 (PivotSteps.append 13750 mask 12 11770 z212 z213 step212 (PivotSteps.append 13750 mask 12 11758 z213 z214 step213 (PivotSteps.append 13750 mask 12 11746 z214 z215 step214 (PivotSteps.append 13750 mask 12 11734 z215 z216 step215 (PivotSteps.append 13750 mask 12 11722 z216 z217 step216 (PivotSteps.append 13750 mask 12 11710 z217 z218 step217 (PivotSteps.append 13750 mask 12 11698 z218 z219 step218 (PivotSteps.append 13750 mask 12 11686 z219 z220 step219 (PivotSteps.append 13750 mask 12 11674 z220 z221 step220 (PivotSteps.append 13750 mask 12 11662 z221 z222 step221 (PivotSteps.append 13750 mask 12 11650 z222 z223 step222 (PivotSteps.append 13750 mask 12 11638 z223 z224 step223 (PivotSteps.append 13750 mask 12 11626 z224 z225 step224 (PivotSteps.append 13750 mask 13 11613 z225 z226 step225 (PivotSteps.append 13750 mask 13 11600 z226 z227 step226 (PivotSteps.append 13750 mask 13 11587 z227 z228 step227 (PivotSteps.append 13750 mask 13 11574 z228 z229 step228 (PivotSteps.append 13750 mask 13 11561 z229 z230 step229 (PivotSteps.append 13750 mask 13 11548 z230 z231 step230 (PivotSteps.append 13750 mask 13 11535 z231 z232 step231 (PivotSteps.append 13750 mask 13 11522 z232 z233 step232 (PivotSteps.append 13750 mask 13 11509 z233 z234 step233 (PivotSteps.append 13750 mask 13 11496 z234 z235 step234 (PivotSteps.append 13750 mask 13 11483 z235 z236 step235 (PivotSteps.append 13750 mask 13 11470 z236 z237 step236 (PivotSteps.append 13750 mask 13 11457 z237 z238 step237 (PivotSteps.append 13750 mask 13 11444 z238 z239 step238 (PivotSteps.append 13750 mask 13 11431 z239 z240 step239 (PivotSteps.append 13750 mask 13 11418 z240 z241 step240 (PivotSteps.append 13750 mask 13 11405 z241 z242 step241 (PivotSteps.append 13750 mask 13 11392 z242 z243 step242 (PivotSteps.append 13750 mask 13 11379 z243 z244 step243 (PivotSteps.append 13750 mask 13 11366 z244 z245 step244 (PivotSteps.append 13750 mask 13 11353 z245 z246 step245 (PivotSteps.append 13750 mask 13 11340 z246 z247 step246 (PivotSteps.append 13750 mask 13 11327 z247 z248 step247 (PivotSteps.append 13750 mask 13 11314 z248 z249 step248 (PivotSteps.append 13750 mask 13 11301 z249 z250 step249 (PivotSteps.append 13750 mask 13 11288 z250 z251 step250 (PivotSteps.append 13750 mask 13 11275 z251 z252 step251 (PivotSteps.append 13750 mask 13 11262 z252 z253 step252 (PivotSteps.append 13750 mask 13 11249 z253 z254 step253 (PivotSteps.append 13750 mask 13 11236 z254 z255 step254 (PivotSteps.append 13750 mask 13 11223 z255 z256 step255 (PivotSteps.append 13750 mask 13 11210 z256 z257 step256 (PivotSteps.append 13750 mask 13 11197 z257 z258 step257 (PivotSteps.append 13750 mask 13 11184 z258 z259 step258 (PivotSteps.append 13750 mask 13 11171 z259 z260 step259 (PivotSteps.append 13750 mask 13 11158 z260 z261 step260 (PivotSteps.append 13750 mask 13 11145 z261 z262 step261 (PivotSteps.append 13750 mask 13 11132 z262 z263 step262 (PivotSteps.append 13750 mask 13 11119 z263 z264 step263 (PivotSteps.append 13750 mask 13 11106 z264 z265 step264 (PivotSteps.append 13750 mask 13 11093 z265 z266 step265 (PivotSteps.append 13750 mask 13 11080 z266 z267 step266 (PivotSteps.append 13750 mask 13 11067 z267 z268 step267 (PivotSteps.append 13750 mask 13 11054 z268 z269 step268 (PivotSteps.append 13750 mask 13 11041 z269 z270 step269 (PivotSteps.append 13750 mask 13 11028 z270 z271 step270 (PivotSteps.append 13750 mask 13 11015 z271 z272 step271 (PivotSteps.append 13750 mask 13 11002 z272 z273 step272 (PivotSteps.append 13750 mask 13 10989 z273 z274 step273 (PivotSteps.append 13750 mask 13 10976 z274 z275 step274 (PivotSteps.append 13750 mask 13 10963 z275 z276 step275 (PivotSteps.append 13750 mask 13 10950 z276 z277 step276 (PivotSteps.append 13750 mask 13 10937 z277 z278 step277 (PivotSteps.append 13750 mask 13 10924 z278 z279 step278 (PivotSteps.append 13750 mask 13 10911 z279 z280 step279 (PivotSteps.append 13750 mask 13 10898 z280 z281 step280 (PivotSteps.append 13750 mask 13 10885 z281 z282 step281 (PivotSteps.append 13750 mask 13 10872 z282 z283 step282 (PivotSteps.append 13750 mask 13 10859 z283 z284 step283 (PivotSteps.append 13750 mask 13 10846 z284 z285 step284 (PivotSteps.append 13750 mask 13 10833 z285 z286 step285 (PivotSteps.append 13750 mask 13 10820 z286 z287 step286 (PivotSteps.append 13750 mask 13 10807 z287 z288 step287 (PivotSteps.append 13750 mask 13 10794 z288 z289 step288 (PivotSteps.append 13750 mask 14 10780 z289 z290 step289 (PivotSteps.append 13750 mask 14 10766 z290 z291 step290 (PivotSteps.append 13750 mask 14 10752 z291 z292 step291 (PivotSteps.append 13750 mask 14 10738 z292 z293 step292 (PivotSteps.append 13750 mask 14 10724 z293 z294 step293 (PivotSteps.append 13750 mask 14 10710 z294 z295 step294 (PivotSteps.append 13750 mask 14 10696 z295 z296 step295 (PivotSteps.append 13750 mask 14 10682 z296 z297 step296 (PivotSteps.append 13750 mask 14 10668 z297 z298 step297 (PivotSteps.append 13750 mask 14 10654 z298 z299 step298 (PivotSteps.append 13750 mask 14 10640 z299 z300 step299 (PivotSteps.append 13750 mask 14 10626 z300 z301 step300 (PivotSteps.append 13750 mask 14 10612 z301 z302 step301 (PivotSteps.append 13750 mask 14 10598 z302 z303 step302 (PivotSteps.append 13750 mask 14 10584 z303 z304 step303 (PivotSteps.append 13750 mask 14 10570 z304 z305 step304 (PivotSteps.append 13750 mask 14 10556 z305 z306 step305 (PivotSteps.append 13750 mask 14 10542 z306 z307 step306 (PivotSteps.append 13750 mask 14 10528 z307 z308 step307 (PivotSteps.append 13750 mask 14 10514 z308 z309 step308 (PivotSteps.append 13750 mask 14 10500 z309 z310 step309 (PivotSteps.append 13750 mask 14 10486 z310 z311 step310 (PivotSteps.append 13750 mask 14 10472 z311 z312 step311 (PivotSteps.append 13750 mask 14 10458 z312 z313 step312 (PivotSteps.append 13750 mask 14 10444 z313 z314 step313 (PivotSteps.append 13750 mask 14 10430 z314 z315 step314 (PivotSteps.append 13750 mask 14 10416 z315 z316 step315 (PivotSteps.append 13750 mask 14 10402 z316 z317 step316 (PivotSteps.append 13750 mask 14 10388 z317 z318 step317 (PivotSteps.append 13750 mask 14 10374 z318 z319 step318 (PivotSteps.append 13750 mask 14 10360 z319 z320 step319 (PivotSteps.append 13750 mask 14 10346 z320 z321 step320 (PivotSteps.append 13750 mask 14 10332 z321 z322 step321 (PivotSteps.append 13750 mask 14 10318 z322 z323 step322 (PivotSteps.append 13750 mask 14 10304 z323 z324 step323 (PivotSteps.append 13750 mask 14 10290 z324 z325 step324 (PivotSteps.append 13750 mask 14 10276 z325 z326 step325 (PivotSteps.append 13750 mask 14 10262 z326 z327 step326 (PivotSteps.append 13750 mask 14 10248 z327 z328 step327 (PivotSteps.append 13750 mask 14 10234 z328 z329 step328 (PivotSteps.append 13750 mask 14 10220 z329 z330 step329 (PivotSteps.append 13750 mask 14 10206 z330 z331 step330 (PivotSteps.append 13750 mask 14 10192 z331 z332 step331 (PivotSteps.append 13750 mask 14 10178 z332 z333 step332 (PivotSteps.append 13750 mask 14 10164 z333 z334 step333 (PivotSteps.append 13750 mask 14 10150 z334 z335 step334 (PivotSteps.append 13750 mask 14 10136 z335 z336 step335 (PivotSteps.append 13750 mask 14 10122 z336 z337 step336 (PivotSteps.append 13750 mask 14 10108 z337 z338 step337 (PivotSteps.append 13750 mask 14 10094 z338 z339 step338 (PivotSteps.append 13750 mask 14 10080 z339 z340 step339 (PivotSteps.append 13750 mask 15 10065 z340 z341 step340 (PivotSteps.append 13750 mask 15 10050 z341 z342 step341 (PivotSteps.append 13750 mask 15 10035 z342 z343 step342 (PivotSteps.append 13750 mask 15 10020 z343 z344 step343 (PivotSteps.append 13750 mask 15 10005 z344 z345 step344 (PivotSteps.append 13750 mask 15 9990 z345 z346 step345 (PivotSteps.append 13750 mask 15 9975 z346 z347 step346 (PivotSteps.append 13750 mask 15 9960 z347 z348 step347 (PivotSteps.append 13750 mask 15 9945 z348 z349 step348 (PivotSteps.append 13750 mask 15 9930 z349 z350 step349 (PivotSteps.append 13750 mask 15 9915 z350 z351 step350 (PivotSteps.append 13750 mask 15 9900 z351 z352 step351 (PivotSteps.append 13750 mask 15 9885 z352 z353 step352 (PivotSteps.append 13750 mask 15 9870 z353 z354 step353 (PivotSteps.append 13750 mask 15 9855 z354 z355 step354 (PivotSteps.append 13750 mask 15 9840 z355 z356 step355 (PivotSteps.append 13750 mask 15 9825 z356 z357 step356 (PivotSteps.append 13750 mask 15 9810 z357 z358 step357 (PivotSteps.append 13750 mask 15 9795 z358 z359 step358 (PivotSteps.append 13750 mask 15 9780 z359 z360 step359 (PivotSteps.append 13750 mask 15 9765 z360 z361 step360 (PivotSteps.append 13750 mask 15 9750 z361 z362 step361 (PivotSteps.append 13750 mask 15 9735 z362 z363 step362 (PivotSteps.append 13750 mask 15 9720 z363 z364 step363 (PivotSteps.append 13750 mask 15 9705 z364 z365 step364 (PivotSteps.append 13750 mask 15 9690 z365 z366 step365 (PivotSteps.append 13750 mask 15 9675 z366 z367 step366 (PivotSteps.append 13750 mask 15 9660 z367 z368 step367 (PivotSteps.append 13750 mask 15 9645 z368 z369 step368 (PivotSteps.append 13750 mask 15 9630 z369 z370 step369 (PivotSteps.append 13750 mask 15 9615 z370 z371 step370 (PivotSteps.append 13750 mask 15 9600 z371 z372 step371 (PivotSteps.append 13750 mask 15 9585 z372 z373 step372 (PivotSteps.append 13750 mask 15 9570 z373 z374 step373 (PivotSteps.append 13750 mask 15 9555 z374 z375 step374 (PivotSteps.append 13750 mask 15 9540 z375 z376 step375 (PivotSteps.append 13750 mask 15 9525 z376 z377 step376 (PivotSteps.append 13750 mask 15 9510 z377 z378 step377 (PivotSteps.append 13750 mask 15 9495 z378 z379 step378 (PivotSteps.append 13750 mask 15 9480 z379 z380 step379 (PivotSteps.append 13750 mask 15 9465 z380 z381 step380 (PivotSteps.append 13750 mask 15 9450 z381 z382 step381 (PivotSteps.append 13750 mask 16 9434 z382 z383 step382 (PivotSteps.append 13750 mask 16 9418 z383 z384 step383 (PivotSteps.append 13750 mask 16 9402 z384 z385 step384 (PivotSteps.append 13750 mask 16 9386 z385 z386 step385 (PivotSteps.append 13750 mask 16 9370 z386 z387 step386 (PivotSteps.append 13750 mask 16 9354 z387 z388 step387 (PivotSteps.append 13750 mask 16 9338 z388 z389 step388 (PivotSteps.append 13750 mask 16 9322 z389 z390 step389 (PivotSteps.append 13750 mask 16 9306 z390 z391 step390 (PivotSteps.append 13750 mask 16 9290 z391 z392 step391 (PivotSteps.append 13750 mask 16 9274 z392 z393 step392 (PivotSteps.append 13750 mask 16 9258 z393 z394 step393 (PivotSteps.append 13750 mask 16 9242 z394 z395 step394 (PivotSteps.append 13750 mask 16 9226 z395 z396 step395 (PivotSteps.append 13750 mask 16 9210 z396 z397 step396 (PivotSteps.append 13750 mask 16 9194 z397 z398 step397 (PivotSteps.append 13750 mask 16 9178 z398 z399 step398 (PivotSteps.append 13750 mask 16 9162 z399 z400 step399 (PivotSteps.append 13750 mask 16 9146 z400 z401 step400 (PivotSteps.append 13750 mask 16 9130 z401 z402 step401 (PivotSteps.append 13750 mask 16 9114 z402 z403 step402 (PivotSteps.append 13750 mask 16 9098 z403 z404 step403 (PivotSteps.append 13750 mask 16 9082 z404 z405 step404 (PivotSteps.append 13750 mask 16 9066 z405 z406 step405 (PivotSteps.append 13750 mask 16 9050 z406 z407 step406 (PivotSteps.append 13750 mask 16 9034 z407 z408 step407 (PivotSteps.append 13750 mask 16 9018 z408 z409 step408 (PivotSteps.append 13750 mask 16 9002 z409 z410 step409 (PivotSteps.append 13750 mask 16 8986 z410 z411 step410 (PivotSteps.append 13750 mask 16 8970 z411 z412 step411 (PivotSteps.append 13750 mask 16 8954 z412 z413 step412 (PivotSteps.append 13750 mask 16 8938 z413 z414 step413 (PivotSteps.append 13750 mask 16 8922 z414 z415 step414 (PivotSteps.append 13750 mask 16 8906 z415 z416 step415 (PivotSteps.append 13750 mask 16 8890 z416 z417 step416 (PivotSteps.append 13750 mask 17 8873 z417 z418 step417 (PivotSteps.append 13750 mask 17 8856 z418 z419 step418 (PivotSteps.append 13750 mask 17 8839 z419 z420 step419 (PivotSteps.append 13750 mask 17 8822 z420 z421 step420 (PivotSteps.append 13750 mask 17 8805 z421 z422 step421 (PivotSteps.append 13750 mask 17 8788 z422 z423 step422 (PivotSteps.append 13750 mask 17 8771 z423 z424 step423 (PivotSteps.append 13750 mask 17 8754 z424 z425 step424 (PivotSteps.append 13750 mask 17 8737 z425 z426 step425 (PivotSteps.append 13750 mask 17 8720 z426 z427 step426 (PivotSteps.append 13750 mask 17 8703 z427 z428 step427 (PivotSteps.append 13750 mask 17 8686 z428 z429 step428 (PivotSteps.append 13750 mask 17 8669 z429 z430 step429 (PivotSteps.append 13750 mask 17 8652 z430 z431 step430 (PivotSteps.append 13750 mask 17 8635 z431 z432 step431 (PivotSteps.append 13750 mask 17 8618 z432 z433 step432 (PivotSteps.append 13750 mask 17 8601 z433 z434 step433 (PivotSteps.append 13750 mask 17 8584 z434 z435 step434 (PivotSteps.append 13750 mask 17 8567 z435 z436 step435 (PivotSteps.append 13750 mask 17 8550 z436 z437 step436 (PivotSteps.append 13750 mask 17 8533 z437 z438 step437 (PivotSteps.append 13750 mask 17 8516 z438 z439 step438 (PivotSteps.append 13750 mask 17 8499 z439 z440 step439 (PivotSteps.append 13750 mask 17 8482 z440 z441 step440 (PivotSteps.append 13750 mask 17 8465 z441 z442 step441 (PivotSteps.append 13750 mask 17 8448 z442 z443 step442 (PivotSteps.append 13750 mask 17 8431 z443 z444 step443 (PivotSteps.append 13750 mask 17 8414 z444 z445 step444 (PivotSteps.append 13750 mask 17 8397 z445 z446 step445 (PivotSteps.append 13750 mask 18 8379 z446 z447 step446 (PivotSteps.append 13750 mask 18 8361 z447 z448 step447 (PivotSteps.append 13750 mask 18 8343 z448 z449 step448 (PivotSteps.append 13750 mask 18 8325 z449 z450 step449 (PivotSteps.append 13750 mask 18 8307 z450 z451 step450 (PivotSteps.append 13750 mask 18 8289 z451 z452 step451 (PivotSteps.append 13750 mask 18 8271 z452 z453 step452 (PivotSteps.append 13750 mask 18 8253 z453 z454 step453 (PivotSteps.append 13750 mask 18 8235 z454 z455 step454 (PivotSteps.append 13750 mask 18 8217 z455 z456 step455 (PivotSteps.append 13750 mask 18 8199 z456 z457 step456 (PivotSteps.append 13750 mask 18 8181 z457 z458 step457 (PivotSteps.append 13750 mask 18 8163 z458 z459 step458 (PivotSteps.append 13750 mask 18 8145 z459 z460 step459 (PivotSteps.append 13750 mask 18 8127 z460 z461 step460 (PivotSteps.append 13750 mask 18 8109 z461 z462 step461 (PivotSteps.append 13750 mask 18 8091 z462 z463 step462 (PivotSteps.append 13750 mask 18 8073 z463 z464 step463 (PivotSteps.append 13750 mask 18 8055 z464 z465 step464 (PivotSteps.append 13750 mask 18 8037 z465 z466 step465 (PivotSteps.append 13750 mask 18 8019 z466 z467 step466 (PivotSteps.append 13750 mask 18 8001 z467 z468 step467 (PivotSteps.append 13750 mask 18 7983 z468 z469 step468 (PivotSteps.append 13750 mask 18 7965 z469 z470 step469 (PivotSteps.append 13750 mask 18 7947 z470 z471 step470 (PivotSteps.append 13750 mask 19 7928 z471 z472 step471 (PivotSteps.append 13750 mask 19 7909 z472 z473 step472 (PivotSteps.append 13750 mask 19 7890 z473 z474 step473 (PivotSteps.append 13750 mask 19 7871 z474 z475 step474 (PivotSteps.append 13750 mask 19 7852 z475 z476 step475 (PivotSteps.append 13750 mask 19 7833 z476 z477 step476 (PivotSteps.append 13750 mask 19 7814 z477 z478 step477 (PivotSteps.append 13750 mask 19 7795 z478 z479 step478 (PivotSteps.append 13750 mask 19 7776 z479 z480 step479 (PivotSteps.append 13750 mask 19 7757 z480 z481 step480 (PivotSteps.append 13750 mask 19 7738 z481 z482 step481 (PivotSteps.append 13750 mask 19 7719 z482 z483 step482 (PivotSteps.append 13750 mask 19 7700 z483 z484 step483 (PivotSteps.append 13750 mask 19 7681 z484 z485 step484 (PivotSteps.append 13750 mask 19 7662 z485 z486 step485 (PivotSteps.append 13750 mask 19 7643 z486 z487 step486 (PivotSteps.append 13750 mask 19 7624 z487 z488 step487 (PivotSteps.append 13750 mask 19 7605 z488 z489 step488 (PivotSteps.append 13750 mask 19 7586 z489 z490 step489 (PivotSteps.append 13750 mask 19 7567 z490 z491 step490 (PivotSteps.append 13750 mask 19 7548 z491 z492 step491 (PivotSteps.append 13750 mask 20 7528 z492 z493 step492 (PivotSteps.append 13750 mask 20 7508 z493 z494 step493 (PivotSteps.append 13750 mask 20 7488 z494 z495 step494 (PivotSteps.append 13750 mask 20 7468 z495 z496 step495 (PivotSteps.append 13750 mask 20 7448 z496 z497 step496 (PivotSteps.append 13750 mask 20 7428 z497 z498 step497 (PivotSteps.append 13750 mask 20 7408 z498 z499 step498 (PivotSteps.append 13750 mask 20 7388 z499 z500 step499 (PivotSteps.append 13750 mask 20 7368 z500 z501 step500 (PivotSteps.append 13750 mask 20 7348 z501 z502 step501 (PivotSteps.append 13750 mask 20 7328 z502 z503 step502 (PivotSteps.append 13750 mask 20 7308 z503 z504 step503 (PivotSteps.append 13750 mask 20 7288 z504 z505 step504 (PivotSteps.append 13750 mask 20 7268 z505 z506 step505 (PivotSteps.append 13750 mask 20 7248 z506 z507 step506 (PivotSteps.append 13750 mask 20 7228 z507 z508 step507 (PivotSteps.append 13750 mask 20 7208 z508 z509 step508 (PivotSteps.append 13750 mask 20 7188 z509 z510 step509 (PivotSteps.append 13750 mask 21 7167 z510 z511 step510 (PivotSteps.append 13750 mask 21 7146 z511 z512 step511 (PivotSteps.append 13750 mask 21 7125 z512 z513 step512 (PivotSteps.append 13750 mask 21 7104 z513 z514 step513 (PivotSteps.append 13750 mask 21 7083 z514 z515 step514 (PivotSteps.append 13750 mask 21 7062 z515 z516 step515 (PivotSteps.append 13750 mask 21 7041 z516 z517 step516 (PivotSteps.append 13750 mask 21 7020 z517 z518 step517 (PivotSteps.append 13750 mask 21 6999 z518 z519 step518 (PivotSteps.append 13750 mask 21 6978 z519 z520 step519 (PivotSteps.append 13750 mask 21 6957 z520 z521 step520 (PivotSteps.append 13750 mask 21 6936 z521 z522 step521 (PivotSteps.append 13750 mask 21 6915 z522 z523 step522 (PivotSteps.append 13750 mask 21 6894 z523 z524 step523 (PivotSteps.append 13750 mask 21 6873 z524 z525 step524 (PivotSteps.append 13750 mask 22 6851 z525 z526 step525 (PivotSteps.append 13750 mask 22 6829 z526 z527 step526 (PivotSteps.append 13750 mask 22 6807 z527 z528 step527 (PivotSteps.append 13750 mask 22 6785 z528 z529 step528 (PivotSteps.append 13750 mask 22 6763 z529 z530 step529 (PivotSteps.append 13750 mask 22 6741 z530 z531 step530 (PivotSteps.append 13750 mask 22 6719 z531 z532 step531 (PivotSteps.append 13750 mask 22 6697 z532 z533 step532 (PivotSteps.append 13750 mask 22 6675 z533 z534 step533 (PivotSteps.append 13750 mask 22 6653 z534 z535 step534 (PivotSteps.append 13750 mask 22 6631 z535 z536 step535 (PivotSteps.append 13750 mask 22 6609 z536 z537 step536 (PivotSteps.append 13750 mask 22 6587 z537 z538 step537 (PivotSteps.append 13750 mask 22 6565 z538 z539 step538 (PivotSteps.append 13750 mask 23 6542 z539 z540 step539 (PivotSteps.append 13750 mask 23 6519 z540 z541 step540 (PivotSteps.append 13750 mask 23 6496 z541 z542 step541 (PivotSteps.append 13750 mask 23 6473 z542 z543 step542 (PivotSteps.append 13750 mask 23 6450 z543 z544 step543 (PivotSteps.append 13750 mask 23 6427 z544 z545 step544 (PivotSteps.append 13750 mask 23 6404 z545 z546 step545 (PivotSteps.append 13750 mask 23 6381 z546 z547 step546 (PivotSteps.append 13750 mask 23 6358 z547 z548 step547 (PivotSteps.append 13750 mask 23 6335 z548 z549 step548 (PivotSteps.append 13750 mask 23 6312 z549 z550 step549 (PivotSteps.append 13750 mask 23 6289 z550 z551 step550 (PivotSteps.append 13750 mask 24 6265 z551 z552 step551 (PivotSteps.append 13750 mask 24 6241 z552 z553 step552 (PivotSteps.append 13750 mask 24 6217 z553 z554 step553 (PivotSteps.append 13750 mask 24 6193 z554 z555 step554 (PivotSteps.append 13750 mask 24 6169 z555 z556 step555 (PivotSteps.append 13750 mask 24 6145 z556 z557 step556 (PivotSteps.append 13750 mask 24 6121 z557 z558 step557 (PivotSteps.append 13750 mask 24 6097 z558 z559 step558 (PivotSteps.append 13750 mask 24 6073 z559 z560 step559 (PivotSteps.append 13750 mask 24 6049 z560 z561 step560 (PivotSteps.append 13750 mask 25 6024 z561 z562 step561 (PivotSteps.append 13750 mask 25 5999 z562 z563 step562 (PivotSteps.append 13750 mask 25 5974 z563 z564 step563 (PivotSteps.append 13750 mask 25 5949 z564 z565 step564 (PivotSteps.append 13750 mask 25 5924 z565 z566 step565 (PivotSteps.append 13750 mask 25 5899 z566 z567 step566 (PivotSteps.append 13750 mask 25 5874 z567 z568 step567 (PivotSteps.append 13750 mask 25 5849 z568 z569 step568 (PivotSteps.append 13750 mask 25 5824 z569 z570 step569 (PivotSteps.append 13750 mask 25 5799 z570 z571 step570 (PivotSteps.append 13750 mask 26 5773 z571 z572 step571 (PivotSteps.append 13750 mask 26 5747 z572 z573 step572 (PivotSteps.append 13750 mask 26 5721 z573 z574 step573 (PivotSteps.append 13750 mask 26 5695 z574 z575 step574 (PivotSteps.append 13750 mask 26 5669 z575 z576 step575 (PivotSteps.append 13750 mask 26 5643 z576 z577 step576 (PivotSteps.append 13750 mask 26 5617 z577 z578 step577 (PivotSteps.append 13750 mask 26 5591 z578 z579 step578 (PivotSteps.append 13750 mask 27 5564 z579 z580 step579 (PivotSteps.append 13750 mask 27 5537 z580 z581 step580 (PivotSteps.append 13750 mask 27 5510 z581 z582 step581 (PivotSteps.append 13750 mask 27 5483 z582 z583 step582 (PivotSteps.append 13750 mask 27 5456 z583 z584 step583 (PivotSteps.append 13750 mask 27 5429 z584 z585 step584 (PivotSteps.append 13750 mask 27 5402 z585 z586 step585 (PivotSteps.append 13750 mask 27 5375 z586 z587 step586 (PivotSteps.append 13750 mask 28 5347 z587 z588 step587 (PivotSteps.append 13750 mask 28 5319 z588 z589 step588 (PivotSteps.append 13750 mask 28 5291 z589 z590 step589 (PivotSteps.append 13750 mask 28 5263 z590 z591 step590 (PivotSteps.append 13750 mask 28 5235 z591 z592 step591 (PivotSteps.append 13750 mask 28 5207 z592 z593 step592 (PivotSteps.append 13750 mask 29 5178 z593 z594 step593 (PivotSteps.append 13750 mask 29 5149 z594 z595 step594 (PivotSteps.append 13750 mask 29 5120 z595 z596 step595 (PivotSteps.append 13750 mask 29 5091 z596 z597 step596 (PivotSteps.append 13750 mask 29 5062 z597 z598 step597 (PivotSteps.append 13750 mask 29 5033 z598 z599 step598 (PivotSteps.append 13750 mask 30 5003 z599 z600 step599 (PivotSteps.append 13750 mask 30 4973 z600 z601 step600 (PivotSteps.append 13750 mask 30 4943 z601 z602 step601 (PivotSteps.append 13750 mask 30 4913 z602 z603 step602 (PivotSteps.append 13750 mask 30 4883 z603 z604 step603 (PivotSteps.append 13750 mask 30 4853 z604 z605 step604 (PivotSteps.append 13750 mask 31 4822 z605 z606 step605 (PivotSteps.append 13750 mask 31 4791 z606 z607 step606 (PivotSteps.append 13750 mask 31 4760 z607 z608 step607 (PivotSteps.append 13750 mask 31 4729 z608 z609 step608 (PivotSteps.append 13750 mask 31 4698 z609 z610 step609 (PivotSteps.append 13750 mask 32 4666 z610 z611 step610 (PivotSteps.append 13750 mask 32 4634 z611 z612 step611 (PivotSteps.append 13750 mask 32 4602 z612 z613 step612 (PivotSteps.append 13750 mask 32 4570 z613 z614 step613 (PivotSteps.append 13750 mask 33 4537 z614 z615 step614 (PivotSteps.append 13750 mask 33 4504 z615 z616 step615 (PivotSteps.append 13750 mask 33 4471 z616 z617 step616 (PivotSteps.append 13750 mask 33 4438 z617 z618 step617 (PivotSteps.append 13750 mask 34 4404 z618 z619 step618 (PivotSteps.append 13750 mask 34 4370 z619 z620 step619 (PivotSteps.append 13750 mask 34 4336 z620 z621 step620 (PivotSteps.append 13750 mask 34 4302 z621 z622 step621 (PivotSteps.append 13750 mask 35 4267 z622 z623 step622 (PivotSteps.append 13750 mask 35 4232 z623 z624 step623 (PivotSteps.append 13750 mask 35 4197 z624 z625 step624 (PivotSteps.append 13750 mask 36 4161 z625 z626 step625 (PivotSteps.append 13750 mask 36 4125 z626 z627 step626 (PivotSteps.append 13750 mask 36 4089 z627 z628 step627 (PivotSteps.append 13750 mask 36 4053 z628 z629 step628 (PivotSteps.append 13750 mask 37 4016 z629 z630 step629 (PivotSteps.append 13750 mask 37 3979 z630 z631 step630 (PivotSteps.append 13750 mask 38 3941 z631 z632 step631 (PivotSteps.append 13750 mask 38 3903 z632 z633 step632 (PivotSteps.append 13750 mask 38 3865 z633 z634 step633 (PivotSteps.append 13750 mask 39 3826 z634 z635 step634 (PivotSteps.append 13750 mask 39 3787 z635 z636 step635 (PivotSteps.append 13750 mask 39 3748 z636 z637 step636 (PivotSteps.append 13750 mask 40 3708 z637 z638 step637 (PivotSteps.append 13750 mask 40 3668 z638 z639 step638 (PivotSteps.append 13750 mask 41 3627 z639 z640 step639 (PivotSteps.append 13750 mask 41 3586 z640 z641 step640 (PivotSteps.append 13750 mask 42 3544 z641 z642 step641 (PivotSteps.append 13750 mask 42 3502 z642 z643 step642 (PivotSteps.append 13750 mask 43 3459 z643 z644 step643 (PivotSteps.append 13750 mask 43 3416 z644 z645 step644 (PivotSteps.append 13750 mask 44 3372 z645 z646 step645 (PivotSteps.append 13750 mask 44 3328 z646 z647 step646 (PivotSteps.append 13750 mask 45 3283 z647 z648 step647 (PivotSteps.append 13750 mask 46 3237 z648 z649 step648 (PivotSteps.append 13750 mask 46 3191 z649 z650 step649 (PivotSteps.append 13750 mask 47 3144 z650 z651 step650 (PivotSteps.append 13750 mask 48 3096 z651 z652 step651 (PivotSteps.append 13750 mask 48 3048 z652 z653 step652 (PivotSteps.append 13750 mask 49 2999 z653 z654 step653 (PivotSteps.append 13750 mask 50 2949 z654 z655 step654 (PivotSteps.append 13750 mask 51 2898 z655 z656 step655 (PivotSteps.append 13750 mask 52 2846 z656 z657 step656 (PivotSteps.append 13750 mask 53 2793 z657 z658 step657 (PivotSteps.append 13750 mask 54 2739 z658 z659 step658 (PivotSteps.append 13750 mask 55 2684 z659 z660 step659 (PivotSteps.append 13750 mask 56 2628 z660 z661 step660 (PivotSteps.append 13750 mask 57 2571 z661 z662 step661 (PivotSteps.append 13750 mask 58 2513 z662 z663 step662 (PivotSteps.append 13750 mask 60 2453 z663 z664 step663 (PivotSteps.append 13750 mask 61 2392 z664 z665 step664 (PivotSteps.append 13750 mask 63 2329 z665 z666 step665 (PivotSteps.append 13750 mask 64 2265 z666 z667 step666 (PivotSteps.append 13750 mask 66 2199 z667 z668 step667 (PivotSteps.append 13750 mask 68 2131 z668 z669 step668 (PivotSteps.append 13750 mask 70 2061 z669 z670 step669 (PivotSteps.append 13750 mask 73 1988 z670 z671 step670 (PivotSteps.append 13750 mask 76 1912 z671 z672 step671 (PivotSteps.append 13750 mask 79 1833 z672 z673 step672 (PivotSteps.append 13750 mask 82 1751 z673 z674 step673 (PivotSteps.append 13750 mask 86 1665 z674 z675 step674 (PivotSteps.append 13750 mask 90 1575 z675 z676 step675 (PivotSteps.append 13750 mask 96 1479 z676 z677 step676 (PivotSteps.append 13750 mask 102 1377 z677 z678 step677 (PivotSteps.append 13750 mask 109 1268 z678 z679 step678 (PivotSteps.append 13750 mask 119 1149 z679 z680 step679 (PivotSteps.append 13750 mask 131 1018 z680 z681 step680 (PivotSteps.append 13750 mask 148 870 z681 z682 step681 (PivotSteps.append 13750 mask 173 697 z682 z683 step682 (PivotSteps.append 13750 mask 217 480 z683 z684 step683 (PivotSteps.append 13750 mask 315 165 z684 z685 step684 (PivotSteps.append 13750 mask 164 1 z685 z686 step685 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex13750

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness13750 : BoundedSquare 22 25 :=
  LiftTwo.bounded 22 25 Ex13750.P 14142 Ex13750.ops (by decide) (by decide) Ex13750.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness13750
