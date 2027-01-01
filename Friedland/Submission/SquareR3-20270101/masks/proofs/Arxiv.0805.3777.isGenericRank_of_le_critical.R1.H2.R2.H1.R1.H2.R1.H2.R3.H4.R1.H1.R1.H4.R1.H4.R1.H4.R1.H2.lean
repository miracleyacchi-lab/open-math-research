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
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c))) (mm : ℕ) (heq : geometric (a*(b*c)) (r*(a+(b+c))) = mm) (startWord : ℕ)
    (he : catRows (a*(b*c)) (row a b c P) (r*(a+(b+c))) 0 = startWord)
    (hp : pass (a*(b*c)) mm m
      (startWord,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  simp only [short,grouped,he,heq]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex13248
def P : Array Point := #[(2716507,6019182,3300182),(7951271,11454193,5666295),(1265415,14834295,3428817),(3312020,6382746,8097579),(5460435,16068064,10470097),(405056,3871368,16529736),(607640,2532033,15104668),(6889349,1392253,10238500),(4495305,2956443,14100169),(789621,2538366,32017),(3067621,3891591,8044230),(4888781,11048077,15253832),(486531,3914730,10955154),(7631151,202385,5771479),(4256680,8136325,13415796),(1801019,13943437,10789983),(314537,9883853,1422347),(720978,3059206,14003084),(3637684,4408157,11082789),(3507883,4730013,2011650),(585990,68680,15263528),(2018828,2444045,6518549),(760956,7028756,13124865),(4622520,8968949,11936872),(3561126,6195047,12585269),(495855,10230955,3344025),(6936139,9501630,8020059),(4743370,5345417,14915130),(1038527,15990330,2995098),(7947785,2105399,7280055),(1872665,11584562,13239496),(5290074,14415017,10667663),(5263292,8648512,5578713),(4890533,15942113,1455422),(7949959,10361487,13435590),(518937,10988514,15874021),(4841091,11344755,16301705),(4911878,12411529,12110210),(3327598,905851,6641068),(415986,7661211,7770545),(8189422,15091660,6734154),(1854569,14612612,12471389),(390764,13085717,15884618),(4669644,15970001,1424709),(7201356,14671897,12160104),(1117152,11418156,2665163),(2429419,13386090,2852189),(3515994,9383023,16661661),(1210100,6583026,2131351),(4535602,6678501,462194),(988113,6693755,2535888),(4789172,6612237,9912186),(2587734,1737065,15180900),(4699779,8078613,7807343),(6846165,10641614,13530858),(5721054,6718313,11003475),(1516043,1044346,2452398),(864494,3197898,10260498),(4878816,1129906,13866545),(4791610,16519982,9997044),(5359595,3502466,16446805),(1575977,7392493,7958389),(3123898,2722996,11027133),(817307,1844291,15728095),(4594814,5705154,5878863),(5973619,10078532,2615777),(526713,882073,9204989),(4734265,1717645,9198706),(499971,3914,2197545),(5192629,9509052,358977),(1727707,2537805,238957),(4164227,9002968,13410986),(5707609,1702290,16288835),(4460393,15920719,12186468),(3586905,6100363,10899733),(6519868,10296803,1724229),(2635258,427834,8834564),(3905752,1179700,12574461),(4912049,14668864,15663626),(7746388,3488868,2336240),(3801587,10302369,7278115),(3033173,6312082,16551553),(2514628,2492264,14625420),(2083954,10643627,3268293),(6663739,4232183,13860586),(1507993,16030094,14661725),(5863591,5828230,3540703),(6541686,10104569,469657),(2047630,6109649,4225088),(686650,7954942,3569853),(4818616,2060951,4915165),(2518673,1935311,8408102),(4405668,14242799,4035582),(4153338,8188424,12812421),(7341186,16661499,9838784),(2881283,16405148,5469194),(6119031,7818006,4351420),(3765095,8059693,9132724),(2415398,8117399,7029865),(5108319,5232014,13995470),(8222303,1440906,2199052),(614054,2417891,1021809),(990408,1714424,15267553),(4294404,12577442,12413833),(3507469,5748476,5935511),(1383803,12421033,15060974),(6351359,4441884,7686666),(2869373,8029944,11114484),(1274939,13905886,9786969),(7828838,11610786,13674221),(4101720,2708491,15171583),(3537463,8662656,8669809),(328895,387482,7056972),(8070001,3442937,13877102),(5605401,15954891,15396805),(651128,15972262,14733228),(6413686,8862689,8416273),(4681479,6069200,2193844),(4806890,2459583,8922543),(6619402,11577413,2547392),(7344041,9112922,8782984),(6864846,15336822,8565558),(2631905,453698,313816),(2853154,12719529,14643249),(5832561,8860207,7384071),(2937510,5001116,13027612),(4985936,16416527,3072041),(4166411,10786359,10209853),(4864514,14484191,65977),(6684815,1526904,13019774),(3826928,11680244,13407856),(576826,14184257,2513269),(7046161,4380787,2891499),(785141,8697257,2374966),(7924560,6152202,7943894),(2264415,15238050,10386796),(3977026,2802501,12166725),(5847213,5967592,2018914),(5571313,12950970,9336112),(545260,3737843,1036082),(508933,8935418,5469073),(6133410,9085989,11447621),(5884542,13070373,8696449),(2597175,8433857,8904111),(5428511,5530861,9318769),(4848165,10677724,8094789),(8330693,3742019,13157909),(5714632,10288263,13027343),(6894805,13614900,1780221),(3738306,13227145,14818104),(2387361,16524318,9400210),(6011510,12722540,953325),(3236254,14304738,4169043),(7441034,3274008,3209585),(5609066,13523755,4645898),(2910892,4016259,707980),(189272,13729349,12956392),(7890733,6722369,1639894),(3872981,12413010,8518028),(2981850,13477575,7586254),(1409692,3804058,9424256),(5124765,3354068,467510),(982271,8684537,12750570),(4141398,8267508,14999034),(494546,5965350,15309009),(1830460,12264212,1063153),(6444406,486207,7436475),(2411154,16602794,5462891),(1084985,468707,10276513),(6193841,13255916,16330276),(2077144,4687866,8481775),(3337808,7922874,10169303),(3279524,4348225,8592644),(7690812,3248824,3345431),(7310018,11618591,11622098),(4165001,10152549,4650402),(675965,16047661,7589104),(1395582,5776076,8525446),(3768058,7503236,8947045),(3369237,13565483,13545290),(4609037,15720608,8020119),(2330684,12132074,8518663),(7410361,16576528,15795768),(1148620,5863967,4154975),(6872618,16022252,11730930),(3611478,16349649,8778002),(7247628,6117576,14705826),(4615577,1351206,14696450),(2335566,3698745,15807168),(5925686,1713913,15566058),(3483760,3805842,4355236),(8275086,7886634,15481751)]
def ops : ℕ := 0x100080000018003001000700140080028009003000b003400e003c0150050010004c0110048019005ffff00680160070018006c020007401e0084025007c022009c023009002600a402800a802c00b402b00b802f00c803100c003500d003900dc03300d803a00e003c00ec03d010403e010004200fc0430110045fffc0480124047011804a012c04c013804d0140051014c04f0154052015005901580570170058016805b017bfff0174060018805f01940630184067019006601a406801b806b01b006a01c006f01c406d01c807301d407401d807701e007901e807b020407e01f0080021007f021c07d02080860220085020c089fffc08a022c08c023408e024808f02400970244094024c0950260096026409a02780a1026c0a2027009f029809d0283fff029c0a802900a302940a902a80ab02b00af02b40b002b80b102c80b502dc0b802d80b302e80b402ec0be02e40bc02f40c002fc0c103080c4030c0c503200c703280cb03340c603240d0033bfff03300cf03500d8034c0d103580d203640d5036c0da03700dd035c0de03880df03840e3039c0e003900e80397fff03ac0e603b80e903a80ed03bc0ec03c40f303e00f003d00f203d80f703d40f903ec0fa03f410003f80fc03fc1020404104040c106041c108041410a042c10e043410f043011004241110448113fffc1150458118045c11c0450119048411e046c11a047c120048c122049012504ac126049c12804b012904a812f04b7fff04b813104c013204cc13404d413904d813704e013a04f413b04f013e04fc14105001440508143051c1450518148052814e052c14c05241510534153053c15405401560554152055c158056bfff056c15f057415e057016005641610588165059016605a0163059c16905b016b05a816e05bc16d05c0171fffc17305d417205d817405dc17905f017a05e017b05f417e05fc1810600182060c1840900188090424309082440920249091c24a0914246093024b093424e093c2500944255094825409582570960185fffc25309682590970263096c261097825d099c25f098026509902690988268099826d09ac26a09b026efffc27009cc27109bc27409c827509ec27609e027709e427a09f027e09f42810a182800a0c27f0a102870a082890a2028d0a2828b0a402850a302940a442930a382990a3c2970a542920a602960a6829b061bfff0a7829d0a7029f0a802a20a842a40a8c2a60a9c2ab0ab02a90a942aa0ab42af0ac42ae0aa02b00ad7fff0ac82b60ad02b30ae02b90ae82bb0af02be0af42b70b002c10b082c50b0c2c40b202bf0b1c2ca0b242cd0b182cc0b382d00b502d20b2c2d10b3c2d70b582d90b4c2db0b602d50b682dc0b7c2e20b901870b782e0fffc2e50b8c2e60b742eb0ba02e10b9c2ea0bb42ee0bbc2ec0ba42f00bc82f40bcc2f50bc42f60bdffff0be42fc0be02fd0bfc2fa0bec3050bf83070c043040c203000c083060c0c3090c3030b0c2830d0c4030f0c503110c383120c583170c543130c603190c6c31a0c7031d0c7c3200c783210c883240627fff0c943260c8c32a0ca432b0c9c32d0cb83320cb03280cbc3310cd03330cd83300cec3380cd43370cebfff0cf03390cf433f0cf83400d043440d083450d0c3460d203470d3034b0d3834a0d2434d0d443500d4c3560d543520d5c34f0d643580d5035a0d7035b0d7835f0d843600d8c3620da03640d943660d9c18afffc36a0db43690dac36e0db03720dbc3700dc43730dd03770dd43760df43790de83780dec37c0df837ffffc3810e083800e103830e183850e1c38a0e203890e2c38d0e4438e0e3c3930e4838c0e403940e543980e583970e683990e6c39c0e7439e0e843a00e883a30e7c3a70ea03a40e983a90e943aa0eb03ab062c3affffc3b00eb83b10ec83b30ed03b50ed83b90eb43b70ee03ba0ef83bc0eec3bd0f003bf0f083c30f13fff0f143c70f203c10f183ca0f2c3c91200482120c485120448412204861228487122c489123048e1234493123c4911240495125c496126049a1248494127049b127449912784a0127c4a112884a60f3418dfffc4a312944a4129c4a812a44ab12b04ad12a84ae12bc4b012c44b212d44b412cc4b712d84ba12e04bdfffc4be12e44bf12ec4bc13004c113084c313104c513384c713244c613204ca132c4cc13344d013444d4133c4d313484da13584d813544db13644d713704dd13884de137c4e013904e5138c4e1139c3cc0633fff13984e813a84e913b04ed13c44eb13bc4f013c84ee13d84f313ec4f413d44f713e84f913f050113f84f8fffc4fd140050213fc504141850a140c508141c505142450b143050d1438511143c513144051214505181454517146c5161468519147851d1470520147c52114885231490525149852714ac5280f3818efffc52914a852c14b852d14bc53014d053614c453314dc53514c854014e453c14e853d14f853b14e053f150ffff151c545151054a1504549152c546152054c150854e153c54d1540552154c5541544555155855a156c559157055e155c55d158c55f15605641584562159856a1580567159456915a056b15b03cf063c56dfffc56e15c057515bc57115d057215d857315e057715ec57a15f057e15fc58115e458215f45831603fff1610588161c5891618585163058a162c58d164058f1638596164859316545971664591166059c167c594166c5a2168059a16905a616785a316945a716a45a116ac5a816b05aa16dc5ae16bc5b20f4019016cffff16c45ad16d45b816c05bc16d85b416ec5b916f45ba16f85c017045c616fc5c2170c5c417205c7fffc5c517245ca17385cc172c5cf17345d017485d317545d117605d417585da175c5d9176c5de17805dc17845e317745df17945e617885e417a45ea179c5eb17a05ec17b45f517b85f117bc5f317c83d10647fff17c05f417d85f817dc5f917f05ff17f85fb17f4600181460218045fa18106031818608182c609181ffff182860c18346c31838611183c6101b006c11b186c21b286c71b206c51b2c6c91b306c41b386d01b346d11b3c6d51b506d61b486d91b6c6d31b5c6e11b686d81b706df1b786dd1b8c6e01b906120f481921b946e6fffc6e81ba46e21b9c6ea1bac6ee1bb06ed1bc06f61bd06f21bbc6f51bc46f31bdc6f81be46fb1be86fcfffc7021c006fe1c0c6fd1c147011bfc7071c107091c1870b1c2870e1c2070c1c347101c3c7111c487151c507131c587181c5c7191c6c71d1c687201c7071e1c8c7221c7c7211c9072518543d50657fff1c9c7261ca47281cac72a1cb072d1cbc72e1cc07311cc87341ccc7361cdc7351cfc7391ce073b1cf073afffc73d1cf87441d007411d087431d147461d2074a1d1c74b1d2474c1d3474e1d4c74f1d407511d487541d587581d547571d6875b1d6475d1d7075e1d807631d8875f1d847641d947661d9c6130f4c193fffc7681da476a1dac76f1db076d1dd07701db87721dc47781dcc7761ddc77b1dd477c1de477f1de877d1e03fff1e107811df87881e0c7821e187871e2c7851e2478a1e3878c1e3c78d1e407921e447941e547931e587971e607991e6879b1e7079d1e787a31e8079f1e907a51e887a61e847aa1e9c7a918503d40653fff1eb47a81eac7ae1eb07af1ec07b11ec87b31ed07b61ed47bb1ee47b71ee87bc1ee07bd1f007be1f0c7bffffc7c41f047c21f147c61f1c7c91f287cb1f207ce1f307cf1f447cd1f407d21f4c7d41f547d61f707da1f5c7d81f647de1f7c7db1f8c7e41f807e51f847e61f887e81fa87ee1fa47eb1f9c6180f60198fffc7ef1fc07ed1fcc7f11fb07f21fd07f51fd87f71fe07fb1fe47fa1ff47ff1ff88002004803201c7fcfffc80420088052018808202880b202480c204880d203c80e2044810205c81320548142060816206481d206881b207081f207882020888232084829209082520a082a209882720ac82c20b482e18583d6065bfff20d083220c082f20cc83120d483620dc83820f083b20fc83920e884020f883d2104842210c8442118848211484a212c847fffc84d213084e212484f2148851214c850215485421609002404902215890324109062420905241c909242890b243490c243890f2440911245c91224549132450916216861a0f6819a246bfff2460919246c91e2470922248491d247c92324809242498928249c92c24a892b24a492524b492ffffc93024c892e24c493524d093324d893724e093924f093f24e894024f493e24ec941250894325109452518947252094b252494d253094a253c94e254095325449562554957255095b256085b186c3db066c952fffc959257495a2570960257895f25889612598964258c967259496825a496d25b896a25ac96c25bc97025c497225cc974fffc97625dc97525e097925ec97a260897c25f497e25fc9812614980261c986260c988261098c262498d2628990262c98e263c991265499326489942668996266499b217061c0f7019c265c99c2663fff268099e267499f26849a4269c9a326949a826a49af26989a226ac9aa26c49ac26b49b0fffc9ae26d09b226d89b726d49b326f49bb26e09b926f09bf26e89c126f89c0270c9c227149c427189c7272c9c8273c9c927349cc27449ca27409ce27489d327549d627509d727649da276c85d18743dd0677fff27709d827749de277c9e027849e227909e327949e6279c9e827a49ea27b09eb27c49ed27b89ef27c89f0fffc9f627cc9f427d49fd27dc9f827e89fb27e49fc27fc9fe2808a012800a052818a03281ca042820a092828a0d282ca0e283ca122840a132850a0c2854a112858a172860a19286ca2121846210f841a1fffca1a2878a1c287ca20288ca22289ca242898a2528a4a2828aca2c28b4a2e28a8a2f28c0a3228cca3128dffff28d0a3b28d4a3928e8a3628f0a4028fca3d28e0a3e2904a452908a432910a462924a482928a50292ca4c2938a4f291ca4d2944a522958a532950a592954a58295ca5c296ca5d297886018803e00683fff297ca622980a5a2984a632990a6529a0a6629a4a6729b4a6e29b0a6b29a8a7029bca7129c8a7329d3fff29d4a7629e8a7e29dca7929e0a7f2a04a7c29eca7d2a08a802a10a852a18a832a1ca892a28a8b2a20a8d2a30a8e2a3ca902a48a982a44a932a50a9a2a58a952d00a9b2a74a9c2a80a9f217c61f0f7c19f2a84b422d04b462d17fff2d10b432d1cb482d24b4a2d30b4b2d38b4d2d3cb502d44b522d4cb542d54b582d5cb56fffcb5b2d64b5a2d74b5f2d80b5e2d84b5c2d88b652d8cb642d98b692da8b672da0b6c2dacb6d2dc8b6e2dc0b6f2dc4b752dd0b772dccb792de0b7b2dd8b7a2df4b7f2df0b7e2a8886218883e2068bfff2e08b832e00b862e10b812e14b872e20b892e28b8b2e30b8d2e3cb902e38b932e48b942e44b952e58b972e63fff2e6cb9c2e64b9a2e74ba12e80b9e2e90ba52e98ba32e9cb9f2e88baa2eb0ba82eb4ba92ec0bab2eb8baf2ec8bb32ec4bb42edcbb52ed8bb92eecbb82ef4bba2f04bbc2f08a9921646190f641992efffff2ef8bc32f10bc02f14bc72f18bca2f20bcd2f24bcb2f38bd02f48bd12f30bcf2f4cbd42f58bd9fffcbd52f5cbd82f70bdd2f6cbda2f80bde2f7cbe22f8cbe12f90be62f94be72fa0bed2fa4bea2fb0bf02fb8beb2fd0bf12fccbf22fbcbf52fd8bf72fe0bf92fe8bfe2fecbfd2ffcbfc2a7885e18783de067bfff300cc013000c023010c073014c083018c09302cc0c3028c0d3038c11304cc19303cc103048c1a306ffff3050c153058c1c305cc1e3074c213060c1f3080c26308cc223094c24309cc2930a0c2a30b8c2d30b0c2b30c0c3230bcc3330c4c3430d8c3a30dcc3930d4c3830f4c3b30f0c4030fcaa3218c6230f8c1a33108c3e310ffff3104c463114c473130c483110c49312cc4d3138c4a3140c4f3144c553150c573148c53315bfff3164c5a3160c5c3178c60316cc5f3184c62318cc643194c6831a4c6631a8c6b319cc6c31b4c6e31c4c7031c8c7531bcc7331e0c7931d0c7631dcc7c31ecc7d31f8c7a3204c7f2a9486518943e50697fff3200c843208c833214c88321cc863228c8b3224c8c3240c8d323cc953238c91325cc92324cc94325bfff3260c9d3270c9b3268c9f3264c9e3280ca13290ca23294ca33298ca732a0ca932accb032b4cac32b8caa32cccaf32c8cb532c4cb732e0cbc32d8cb432e4cba32f4cbb32f8cbf3300aaa21a862a0fa81aa330ccc13310cc8fffccc23318cc7332ccc53324cca333cccd3330cd0334ccd23338cd43344cd63360cda336ccd5fffccd93370cdf3374ce33380cde3384ce53388cea3600d81360cd823618d843614d89362cd873620d8a3638d933634d903630d8f3654d913648d96365cd943660d993668ce42a9086418903e40690d9bfffcd9c367cd9e3674da33680da13690da53688da6369cda936a8da836b0dab36bcdae36c4dad36cffff36c0db236d0db636d4db836e8db736e4dbb36f8dc136fcdbc36f4dc03708dc33710dc5371cdc63720dca3730dcd3724dcb373cdd13740dd23738dd33750dd8375cdd63768dd93398aa621986260f981a6376cddcfffcddd3754dde377cde1378cde03788de53790de737b4de637a4de837a8deb37d4def37b8df137b0df0fffcdf437c8df937dcdf337e0df637e8dfe37f4dfb37f0dff3800e01380ce053818e023820e04381ce0b3824e0c3834e0f3840e113828e133848e143838e16385ce153868ce82aa086818a03e806a0e183867fff386ce1c3878e203874e1f3884e223890e27388ce2538a0e2b3898e2938b0e2a38c4e2e38b7fff38bce3038c8e3338d4e3838d0e3738e4e3638ece3d38e8e3c38f8e4038fce42390ce453904e463920e443924e4b391ce4a3930e4e3934e4f3940e523944e533950e553958e57339caa7219c6270f9c1a7396ce593970e5afffce5e3960e5f3980e643984e623974e6339a0e6639a8e65399ce6b39a4e6f39c8e6efffce6d39c0e7339b0e7439c4e7539d8e7839e4e7c3a04e8239dce7a39f4e7b39f8e8039fce883a18e853a0ce843a1ce893a34e8a3a2ce923a30e8e3a50e913a3ce903a4ce963a54ce92aa486918a43e906a7fff3a68e973a60e9b3a64e9c3a88e9f3a78ea13a98ea53a80ea33aa0ea73aa4ea43aa8ead3aaceb03ab3fff3ac4eb23ab8eaf3acceb63ad4eb43ae0eb73ae4eba3aecebd3afcebc3af8ec03b08ec13b0cec43b18ec53b20ecb3b1cec93b28ecc3b34ece3b40ed53b3ced33b44ed23b58ed433acaab21ac62b0fac1abfffced83b68ed73b64edb3b78edf3b70edd3b88ee03b94ee33b84ee43ba4ee63b9ceea3bacef03ba0ef1fffceec3bb4eee3bbcef23bd0ef73becef33bd4efd3bd8ef83bfcef93be8f003bf8efc3c08f033c14f043c1cf013c20f063c2cf093c30f103c28f0e3c3cf0d3c58f113c48f143c4ccef2abc86f18bc3ef06bcf1a3c60f1cfffcf153c74f193c7cf1e3c6cf213c80f243c88f253c9cf283c8cf263ca4f2a3cbcf2b3f07fff3f00fc23f14fc33f24fc73f10fc83f30fca3f18fcb3f3cfd03f44fcd3f48fce3f54fd43f58fd93f4cfd83f5cfdb3f68fe03f7cfdd3f70fde3f84fe23f94fe43fa0fe63f8cf2c33b0aac21b062c0fb01acfffcfe93f9cff23facfea3fb0fed3fb8fef3fccff03fc4ff43fd4ff63fdcff83fecff93fe8ffc4000ffdfffcfff3ff900440190024005003401d0054025008402d00c402900d4039010403d0114049013405d01c40510194055016406101a406d01d408101f4079024408502840950223cb4ced2ab486d18b43ed06b7fff409902740b102340a902940b902b40b503340bd03040c503240e503440d503640dd03b40e103a40f103d40fbfff410104240fd0434105046411104741210494115050412d04a413504c413d04e415105141490534159058415d055416505a416d05d417105e418105f418d0624198f3033c0ab021c06300fc01b04193fff419506741a906141a506841bd06b41b106d41b907041c507441c907341e507541dd07b41d9078fffd07a41f507c41f907f420108342110854205082421d08b422108c4219089423508a424108f424d0914249095425108e4259099425d098426909c427509b427d09e42850a23cd4cf52ad487518d43f506d7fff42950a342810a4429d0aa42990a842ad0ac42b50ae42c50a942cd0b442c90af42d50b842d90b042e90b7fffd0bb42f10bf42e50bd43010c142f90c2430d0c443190c543250c743290c8432d0cc43350cf43450d2434d0d043390d443550d643710d743610d943690df436d0de4380f3133c4ab121c46310fc41b1fffd0e143a10e243950e4438d0ea439d0e643ad0ed43a50ec43b90ef43c10f143d10f343c90f643d50fbfffd0f743e50f843f10fa43f50ff43f9101440110244151074411106440d10b4429108443d109443110e4441111444d1124451117445510d44591184471119446911d446d11e3cd0cf42ad087418d03f406d3fff447d12044851224491123449d125449912a44a112944ad12c44b913044b513244c513444bd13844cffff44d913b44d513744f113f44e513a450113e44f514145111464509149450d1454521147452d14a453514c454514e4541152453d154454d155456115a4559159456d15c4574f3233c8ab221c86320fc81b2fffd1604579162458d15f458516445a5165459916845ad16745bd16d45c116a45c916c48011744809201fffd204480d20548192074821209482920b483120d483920f484121448552114849216484d219485d21e486d218486921f4871220487522248952264885224488d228489d1713cd8cf62ad887618d83f606d9229fffd22b48a922d48b122f48c523048c923448b923348d523748d923848e523c48e923f48f523e490bfff490123b4905245490d244492d246491d249492924c492124e493524f4945252494125349552594951256495d258496925b497125e497d26149752604999264498d26245d4f3833e0ab821e06380fe01b8499526849a526afffd26c499d26b49b526e49c127149c926f49cd27749d527849d927b49e527d49d127c49fd27efffd27a4a052854a012824a212844a1d2834a292864a2d2894a352924a3128f4a392904a452934a512964a852954a5d2984a692994a6d29c4a7529e4a8929f4a811763cdccf72adc87718dc3f706dffff4a992a34a9d2a84a912aa4a952a94aad2ad4ab12af4ab92b54ac12b34ac52b24add2b44ad92ba4ae3fff4af12b94aed2bd4afd2c14af92c44b012c24b192c34b152ca4b212cc4b352d24b1d2ce4b412cb4b552cf4b252d64b452d34b512d94b5d2da4b612db4b752dc4b812df45e4f3933e4ab921e46390fe41b94b852e34b8bfff4b792e44ba12e54ba52e74b992ec4ba92ef4bad2f14bc12ed4bb92f24bd12f34be12f54bf7fff4bd92f94bed2fa4bdd2fc4bfd3014bf93054c013084c253064c0d3024c113074c3530a4c3130b4c3930f4c413114c493164c4d3144c653154c5d3184c6d31c4c791733ccccf32acc87318cc3f306cffff4c693214c8131f4c893264c913294ca13234c9d32c4ca932b4c9532e4cbd3304cc93314cd93374ccd32d4cf3fff4cd13354ce133b4ce533e4ce933d4d013414d0d33f4d093444d153464d2134a4d1d34d4d2534c4d4d34e4d4134f4d4534b4d493544d6d3554d593574d6136145e0f3c33f0abc21f063c0ff01bcfffd3594d6935c4d7d3624d7535e4d813634d913654da53674da13664da93704db136b4db93714db5373fffd36f4dc93744ddd3754de137d4dd937c4de537a4ded3814df937f4e093834e013844e193874e1538a4e2138b4e2538e4e313914e353904e4938f4e4d3954e593984e511773ce8cfa2ae887a18e83fa06e9399fffd39b4e6939c4e753a14e7d3a24e813a34e9139e4e993a54e9d3a84ead3a94eb13aa4ebd3ad4ec93b1fffd3b34ec13b64edd3b54ed14404ee93b84ee54444ef14415109445510d446511d44b512544d513144a512144e513d450514945351514515159455516545751693bb45ecf3b33ecabb21ec63b0fec1bb516145bfffd45f517145d517946251854605195466518d46751a146451a946951ad46c51b546e51bd471fffd47251c147351d147551dd47851e547651ed47c51e947e51fd4815201482520d4855219488521148b51f548d521d489522948c523948f5241492525949352514984efd17a3cfccff2afc87f18fc3ff06fd4975247fff526549a525549b528149d527d49e52894a1528d49c529d4a552a54a452994a852b14aa52ad4adfffd4ae52d94b052bd4b452cd4b152c94b553014bc52dd4b852e54ba52ed4bd52fd4be53054c253154c353394c8532d4ca53114c653354c753254cc53414d2533d3bd45f4f3d33f4abd21f463d0ff41bd534d4d1fffd4d453554d653754e053794d853694d753654dc53894e5536d4df53854e653ad4e4538d4e8fffd4ed539d4e953a94ec53d94f153b94ef53c94f053cd4f453dd4f553e94f953e14fd53ed4fc53f94ff5401501540950354195055411507542150a542d509543950c4f0517f3d04d012b0488119044010707fff543550f54495135441516545151b545d515544551a546151e546551d548551c547d5205489523549bfff54a9524549d52854a552b549552d54b153354b953554c152f54c553a54d953454c953c54e153954dd53d550d53b54f953f5501542550554455255455529546551d3be45f8f3e33f8abe21f863e0ff81befffd54c552154e553554f552d55155515505555552554d55a5565556555d55f556155e557155b55955635591560558bfff5585566559d57055ad56855a556a55b156f55cd56d55b957155c957855d557455d957955e957c55dd57f55ed58055f9581560958355f558556115864f1117c3d10d042b1088419104040711589561d58a562158b563558efffd592563d59056315915659594564d595565d598566559b566959c5677fff56795a1567d5a056895a4568d5a556a15a9569d5aa56b15a656ad5ad56b95b756c55af56c15b256cd5b556e15bb56d15b956d95ba56f15bd56f95c056fd5c457153cb4610f4b342cacb222c64b102c1cbfffd5c157195c257355c757215ce57255cb570d5cf57295d157415cc57495d357555d457615d957595dcfffd5de57695db57755df57815e157895e357995e457955e757a55e857ad5ea57b15ed57cd5ef57c55f057c95f857e95f457d55fb57d95f757f15fd57e55ff57f96014f0d1813d0cd032b0c883190c403070d6815a03fff5a0d6035a096845a1d6865a2168c5a1568a5a2568f5a3568b5a396905a456935a616945a5bfff5a5d6955a696925a6d6995a7169d5a7969f5a816a15a8d6a45a896a55a996a75aa16a95ab16ab5ab56aa5abd6b35ac16ae5add6b25ad16b85ad96b95ac56ba58013c04600f403400ac0220064010001c0fffd6bb5ad56bd5af96bc5b016c15afd6c45b196c25b0d6c55b1d6c85b256cb5b296cc5b456d25b356ce5b43fff5b5d6d45b3d6d35b556d85b656db5b7d6da5b756d65b716e25b816de5b956e15b8d6e45b9d6e65ba56eb5bb16ea5ba16ef5bb56ee5bcd6f05bdd6f15bc960a4f2918a3d28d0a2b2888a192840a07296f9fffd6fc5bd56f45bf56f65bf96ff5be16fa5c016fb5c057035c097045c2d7075c197055c2170a5c27fff5c3570f5c3170e5c457105c497145c597135c5571c5c617195c5d71a5c8171b5c757235c8971f5c857245c957275c997285c797295ca972c5cad7305cb572f58113c5460cf453414ac5221464510141c5fffd72e5ccd7345cc57355cf17325ce97385cd97375ce573d5d0d7405ced7425cf973f5d117415d19748fffd7455d2974c5d1d74b5d2574f5d357525d4d74e5d457565d697545d557505d657575d6175c5d6d75d5d9175e5d9575f5d817625da17665d857635dad7695d9d6054f211853d20d082b208881920408072176c5da97745dc576ffffd76d5db97705dc97735dd97785dd577b5de577a5e0177c5ddd77d5df977f5e097815e0d7845e25787fffd78a5e197855e2178b5e3578e5e317915e3d7905e4d7965e517955e497985e7179e5e5d7995e7d7a65e697a05e857a45e6d7a25e8d7a558093c24608f423408ac2220864210081c2fffd7a85e9d7aa5ea57ad5ead7ac5ec17ae5ebd7b15ecd7b25ed57b45edd7b85ed97bf5ee57bb5ee97bdfffd7c05ef17be5f0d7c25f057c55f117c75f197ca5f217cd5f417c95f2d7cc5f517ce5f3d7d25f5d7d15f557d65f617d95f6d7d35f717dd5f817da5f797df5f856094f251883d24d092b2488919244090727fff5f897e35f957e45f997e75fa17ea5fb57eb5fa57ef5fb17ee5fc17f15fc97f35fd17f55fd97f75feffff5fe17f95ff17fd5fe97ff5ff980060098016011803601980c601d805602180a602580d603d8126039814604580b606981060598136061815607581b606581e58313cc4624f4c3430acc223064c10301cc607d81cfffd820609982260858236091828609d82b609582c60a582d60bd82a60c983060c583560cd834fffd83660e183e60dd83b60e583a60f183d610584360fd84061098456121844630584a630d84963018c263118c563298c6631d8cc632d8cd63498c963218ce612d60b4f3918b3d38d0e2b3888e193840e073bfff633d8d163418d363558d663618d763518da636d8dd63658dc63818de63898e363858e8637d8e463a58e6639ffff63ad8ef63958ed63a98ee63b18f063cd8f263d58f163e98f963d98f763d190463e18fb63f18fe63f58ff64099036405900641d90a641990c641585258213d24630f523448ad2224865210481d2642d908fffd90d642590e643d91164419126451915644d9176459919646191a647591c648591b647991f6483fff6495922648d926649d92864ad92964b192464b992d64bd93564c193164a993264cd93464dd93664e193a64e593c650193d64fd93b650593e6509945613560d4f3518d3d34d0d2b3488d193440d0737fff650d946651d9446525948652994b653994c6535950654594f65499536555954655995865699576567fff657195d658595b657995f6589960658d965659996465a196965b196a65ad96765c197365c997565b996d65bd97165d997965d197865dd97a65f197b65fd84c583d3cf4638f4f343cacf223c64f103c1cffffd98065f597e660598566099836611986661d988662598b663d98a663199066359926651993665998efffd99166559976665998666d99e667d99a667199d66819a166899a366919a5669d9a666a59ac66a99af66b59a866ad9ae66c59b066d19b966c99b366d59b7613d6104f411903d40d102b4089019404100743fff66d99ba66ed9b866f99c066f19bd67059bf67099c4670d9c567219c6671d9cb67399c967299cc6737fff67419cf67499d167599d367559d4675d9db67719d867699de67819d9677d9e667899e367859e4679d9e567a19e967ad9ea67b19ed67bd9ee67c19f267c584e58453d14644f513444ad1224465110441d1fffd9f567dd9f367e59fb67d19f867e9a0067f59f667f1a0267fda0167f9a05680da066821a046825a076831a0dfffda0b683da0a6839a11685da106849a14684da196855a166871a1a6861a1b6879a1d6885a1f6889a206899a246895a23689da2a68ada2c68a5a2d61416124f511923d50d142b5089419504140751a30fffda2e68bda2868c5a3268cda3568d1a3768d9a3a68e1a3968eda3c68fda3e68f5a416901a436909a486915a446919a4bfffda496931a476929a4e6935a4f6941a526951a51694da586959a5a6965a5b6955a5e6975a5c6981a5f6985a68698da676995a6269a984658193c64618f463418ac6221864610181c6fffda6469a5a6669b1a6d69c1a6b69bda7169c9a7369d1a7769d5a7669e1a7969e9a7b69f1a7d69f9a7ffffda806a05a826a11a8b6a15a836a21a866a29a8c6c01a8d6a25b016c1db026c11b036c21b066c2db0a6c31b056c25b0f6c39b106c51b0d6c4db116c55a8e614d60e4f4d1933d4cd132b4c893194c413074ffff6c5db166c69b186c49b196c75b1b6c79b206c71b216c7db246c95b236c99b276c89b296ca1b2a6cb1b2d6caffff6ccdb2e6cc1b2f6cc5b326cd1b376ce1b356cd9b3a6ce5b3b6cf1b3d6cf9b406d11b426d0db456d1db486d35b416cfdb4c6d19b496d2db4e6a3d857584d3d7463cf57345cad7225c657105c1d7fffdb506d29b4f6d55b536d45b526d51b5b6d61b566d5db5c6d65b5d6d69b626d79b5f6d81b616d95b63fffdb646da1b696d9db666da9b6b6db1b6d6db9b746dc1b6f6dc5b756dc9b776dcdb766de1b7a6e01b7b6de5b7d6dfdb7c6df9b836e05b876e15b846e21a9061556154f551953d54d152b5489519544150757fff6e09b866e29b896e35b8c6e39b8f6e2db916e51b926e61b906e5db996e4db966e55b9a6e75b9b6e73fff6e7dba06e79ba16e89ba96e8dba46e95ba66eb9ba76ea1bab6eb1bb16ea9bad6ebdbb06ed1bb26ecdbb56ed9bb76ee9bbd6ee1bbb6ef1bb96f05bbe6a4585158593d64650f563458ad6225865610581d6fffdbc06f09bc36efdbc46f1dbc66f15bcc6f3dbc86f29bcb6f25bcd6f39bd06f49bd56f4dbdb6f5dbd16f5bfff6f51bd86f65bde6f71bdd6f7dbe06f69be16f89be36f91be76f95be96fa1be66fadbea6fb1bed6fc5bee6fcdbf06fc9bf66fbdbf76fd1bf56fe9a9261516184f611963d60d182b6089819604180761bf8fffdbf96fedbfc6ff5bff7001c016ff9c067021c047009c0a7015c03701dc0c702dc097035c0e7041c0ffffdc117055c12704dc14705dc187059c1e7065c237069c1c706dc29707dc257085c227081c26709dc287091c2c70adc2a70b5c3170b9c2f70ddc306a5185858513e14660f613484ae1228466110841e1fffdc3970c9c3370d1c3670d5c3b70e9c3870f5c3e70fdc3c7109c407105c447119c437121c477115c49fffdc4a7135c4c713dc4b7141c4e7145c537149c597151c577155c567169c5b7171c587185c5d7179c627191c5f7181c65718dc677199c6a71a5c6871ada93616961a4f691973d68d1a2b6889a196841a0769c6cfffdc6e5885c6d71c5c7271c1c6f71d1c7371e1c7571e9c7771e5c7c71d9c7d71f9c7f7201c817211c87fffdc7b585dc82720dc867215c887225c8a722dc8c7245c8e7235c90724dc8f7249c947255c9a7261c967265c9c726dc9d7285c9e727dca4728dca06a6185b586d3db4668f5b346cadb226c65b106c1dbfffdca27295ca672a1ca772a9cac72a5cb272b5cb372c1cb472c5cb572ddcb972f5cbc72d9cb872e9cc1fffdcbe7311cbb7319cc27301cbf730dcc87315cc97329ccb733dccc7339cd07335cd17349cd47359cd37361cd57509d40750dd457505d467511d477365a9961656194f651993d64d192b6489919644190767fff7529a967531d49753dd487535d517539d4b7541d54754dd557559d5a7561d5b7549d597575d577571d616a55d5efffdd5f7589d60759dd637591d6d7595d6675a9d6b75a1d6975bdd6e75b1d7075cdd7175d1d7275d5d7675e5d7a75edd7c75ddd787609cd76a5d86558953e54684f653494ae5229466510941e572bdd7d75f9d83fffdd887611d8075fdd867605d85761dd897629d8d762dd8f7631d8e7641d917649d937659d94fffdd95765dd9972add987669d9d7679d9b767dd9c768dda17691da57681da2769dda676a9da876addac76a5dad76b9daf76c1db176c9db47369a9a61896224f891a23d88d222b888a219884220789db776d7fff76cddb676e1dba76eddb976f1dbd7701dbe7709dbf770ddc47705dc57719dc77725dca7721dcc7739dcbfffddcd773ddd07745dd27751dd37755dd6775ddda7765de27779ddc7761ddb777dde37775de07785de47795de6779dde877b5de977b1cdc6a7185c58713dc4670f5c3470adc227065c10701dcfffddea77bddeb77b9df377c1df177c9df477d5df877d9dfb77dde0277e9dfc77f5dfe77e5e0077fde01780ffff7815e04781de087819e0b7829e097831e0d7839e0f7845e137841e127851e187855e1a7859e177865e22786de1d7879e1c787de207885e23736daa061816204f8119b3d80d202b808a019804200781e25fffde247899e2778a5e2a78c5e2b78a1e2c78b5e2e78bde3078cde3278d5e3878e5e347905e3678dde40fffde3a78f1e3b7909e3d78f9e3f790de447915e46791de487925e4a7935e4e795de4b7931e4f7941e517949e537955e547959e5a7965e587979ce36a6d856588d3e34680f63348cae3228c663108c1e3fffde60796de5f7985e627995e64798de6879a9e66799de6e79b1e6b79b5e6979c9e7179bde7479c1e7379d7fff79dde7679f9e7b7a01e7d79e1e7979e9e817a09e7f7a15e7c7a25e837a11e877a29e867a2de8c7a35e8f7a21e8e7a49e917a61e977a41e937381aa161856284fa11a83da0d282ba08a819a042807a1e94fffde967a65e957a69e9d7a6de9c7a7de9e7a89ea07a99ea17a8deaa7a95ea47a9dea87aadead7aa5eaffffdeae7ab1eb07ac5eb27acdeb47ad9eb87ae5eba7ad5eb77aedebc7af9ebd7b01ebf7b05ec37b09ec57b19ec47b25eca7b21ecd7b41ecb7b1dce16a9186458913e44690f643490ae4229066410901e47b33fff7b39ed17b3ded37b49ed57b59ed87b51ed97b71edf7b69ee07b6dedd7b79ee17b89ee37b91ee5fffdee87b99ee97ba9ee77bb1eeb7bb5ef17bd9eef7bcdef47bc1ef27bd5ef97be1ef77be9f017bf1efd7bedefe7c09f007bfdf057c11f067c21f097389aa2619d6274f9d1a53d9cd272b9c8a7199c427079ffff7c2df037c29f0c7c35f0e7c55f0f7c49f137c59f107c51f117c5df187c65f1a7c89f1b7c85f827e13fff7e01f817e0df877e21f857e25f8a7e19f8b7e35f8c7e3df907e39f937e49f947e45f957e5df987e59f997e71f9a7e6df9d7e79fa37e81f9f7c91ce56a9986658993e64698f663498ae6229866610981e6fffdfa17e89fa47e99fac7e95fa77eb5fa87ea5fab7ea9fae7ec1fb17ebdfb27ed5fb67eddfb37ed1fbc7eebfff7ee1fb97eedfbd7efdfbe7f05fc47f0dfc57f01fc27f19fc77f35fc97f29fc87f3dfd07f2dfd37f39fcc7f45fd27f51fd57f5dfd97f61f237399aa7618d62a4fa91aa3da8d2a2ba88aa19a842a07a9fd67f6bfff7f71fdb7f75fde7f7dfe27f85fe47f9dfe67f81fe37f95fe97fa9fe87fadfed7fc1fec7fbbfff7fd1ff17fbdff27fcdff57fd9ff77fe5ffc7fe1ffb7fe9fff7ff5ffe8002001801e002800e0048022006802e009802a00d803e00c80460057c99cea6a8d86a58b53ed46b4f6d34b4aed22b466d10b41edfffdf28804a0148042013805600e80720178062016806a01d806601e809e01f8082025808a01b8086026808e0247c97fff80aa02880a602b80b202f80c202d80ce03280c603480ea02e80f203580da03780e203980ee03e80fe04280f604381060448101f207391aae61a162e4fb91a73db8d2e2bb88ae19b842e07ba046fffe045812204a811e049814204c812e04d813a058814e051815204f814a0598156056815e05c816e05a817a05dfffe05f8186065818a064818206381be066819e06a81a206981ae07181b207081ba07481d607281da06d81de07881ce07d81ea0797ca9ce76aa986c58b13ec468cf6c34b0aec22b066c10b01ec81f207efffe07b81fe08082060828212083822208a8216087821a089822e08f8232091823608e8242092824ffff825a0978256094826e098826609c82860a0829a09a827a0a2829e0aa828e0a482960ae82a20a982b20ad82c20b182ae0af82d60b282cdf2973a1aa961a56294fa51a93da4d292ba48a919a442907a60b7fffe0b482e60b882da0ba82fa0bc82fe0bd83020bb830a0c1830e0c483220c5831a0c783260cb83320cafffe0ce83360cf83460d0834a0d383520d783620d9835a0d5836a0db83760dc837e0e1838a0de83820e483960e383a60e6839e0e883ba0ea7cadceb6aa186b58ad3eb46acf6b34acaeb22ac66b10ac1eb83b20eb83b60f183bffff83c20f383d60f283de0f483f20f683ea0f883ee0f983f60fe84020ff840a101fffe104840e1098416106842e108842a10d843e10c841e110843a1118452112845a115844e118846611a847611b848e11e847211f848a1248485f2d73b1aac61b56304fc11ac3dc0d302bc08b019c043007c2125849bfff848212784a212a84ae12c84b612984be13084ca13184d213884ce13a84da13584f613784ee139fffe13e84fe140851a143850614584f2148850a144852a14b852614c853e14d854214e854e1518556156854a15887021c1870a154870e1577c9dcee6a9586e58e13f846e0f7834e0af822e067810e01f8fffe1c57cb21c4871a1c887261cb872a1c787321ce87361cf87461d0874e1d287561d7875a1da87621ddfffe1d487861d97c721db87721e2877a1df879e1e387961e487821e687a21e987b21ed87aa1eb87c21ee87be1f387ca1f187d61f987d21f78581f3073e1ab861ed63b4fed1ae3decd3b2bec8bb19ec43b07effff87e21f687f61fb87f21fa87fa1ff8806202880e2008812205881e2068836208882a210882620b883a20ffffe2138832211884a215885a217885221a886e2188876219888a21c887a223887e2208892225889e22688ba22188aa22888b222988be1597cb9cfb6ac187c58f13fc46ecf7c34f0afc22f067c10f01fc88b6230fffe22b88c623288ce23488de23588ea23688e223b88f223988f623f8902242890624388fa244fffe246891e245892224b892624c894224e892a24f8946254894a255895a258894e24d895e25b896a25e8972262897e259898226189762638569f3173a5ab161c16314fc51b03dc4d312bc48b119c443107c7fff8992265899e26689a226989ae26a89b626c89be27089ce27289ba27189d227589f227789e227989ee27689f7fff89ea27f89fa2828a022818a162848a1a2838a2228d8a1e2898a4228c8a4628a8a2e2928a3e2948a3a2938a5a2978a622998a5615b7ce9cf16ab587a58e93fa46e8f7a34e8afa22e867a10e81fafffe29b8a6a29c8a8a2a78a762a18a7a29f8a962a08aa22a48a8e2a68aaa2ac8aa62ab8ab62b48aba2b08ac7fff8ad62b38aca2b78ada2b88aea2bb8af22b98afa2c18af62c28afe2c08b162c38b122c68b1e2ca8b262c88b2e2cc8b422cd8b3a2d28585f3973e5aab61c56394fe51b13de4d392be48b919e443907e62d3fffe2d18b5a2cf8b622d58b522d78b662da8b8a2db8b822e18b722de8b922e58b8e2e68baa2eb8ba3fff8ba62e78bbe2ec8bba2f38bca2ed8bc22f18bd22f78be22f58bea2f68bee2ff8be62fc8bf63018c022fe8c0e3048c163028c1a3078c2e1637ce1ced6ae987858f93fe46e4f7e34f8afe22f867e10f81fe8c2630afffe3088c3630c8c3a3118c3e3108c4e3148c623158c4a3168c6631a8c5e31c8c6e31e8c7631f8c86322fffe3258c923268ca63238caa3208c9e3288cae32e8cb232f8cc632d8cc23328cd23388cd63338cde33a8cee3368ce63448cf233d8595f3c73e9ab961e563d4ff51bc3df4d3d2bf48bd19f443d07f7fff46fa33f858a342859a3408cfa3418d163468d1e3488d363438d2634c8d2e34a8d4634e8d3e3538d57fff46f616985923508d4a3548d7635b8d6a3598d6235c8d7a35f8d8a3608d923618d8e3658da23668d9e3698daa3718dca36b8db23748dd61687cedcfc6aed87e59014004700f803500b0023006801100200fffe3708dce3768dde37a8dfe3798de237d8dfa37c8dee3808e063828e0e3858e123888e2638e8e2e38a8e3638f8e53fff8e323908e463928e4e3968e564018e5e400900a406900e40590124079022409903a40d902a40c902e410904640f9056399859df2f73bdaaf61bd62f4fbd1af3dbcd2f2bbc8af19bc42f07bffff905a41290524139062419905e41b907e41a909241d9082422907241e90964289086423909a42990b242790ae42e90b642afffe43290be43090c643490ce43890da43790d643990ee43a90f643e910243c90fe443910a446912644b91064448e1a1477c1dcc76a1d847581d3c7461cf47341cac7221c647101c1c791164479137fff912244a913244e913e45091524539146452915a4579156458917645b916645e916a461fffe45c918e45f918a465919a46091a246491aa46791ae46991b246d91ba46f91ca47091ce47491da47891c647a91e648191de47c91f639a85e5f3f73f9abe61f563f4ffd1bf3dfcd3f2bfc8bf19fc43f07fffff8db647e91d647b91fe480920e4829212486921648a922248b921e48d922648e924648f9232492925a490fffe494924e49b925636f925e499926249a928249d92724a2927a49f92924a1928e4a692964ab92a64a792aa4a892b24b192d24ad8e7216b7d01cfd6afd88059054014704f813504b0123046811104201fffe3a192be4b092ba4b292da4b392d64bb92de4b892f64be92e64ba92fe4c092f24c493064c2931a4c9fffe4c38e6e4c893164c7932a4cb93324ce93364d0934e4cf93464d293524d8935a4d5935e4d9936a4db93724de93764e093864e2937e3a085c1f3d7401abc6205643500d1c33e0cd432c0c8c31a0c443080ffff85aa4e393a24e4939e4e5939a4e993aa4ec93b64f393ae4f093ee4f193d24f293da4f893de4fc93f64ff85b24f5fffe4fa93e64fe940250294125019416503941e506942650c942250a942e50d943e50e9442511945a512944e51594525178e8e16d7cc9cf26ac987258c93f246c8f7234c8af222c867210c81f2fffe518946651a946e51c9486520948e52494a252b948a52594aa526949e52c94c652e94a652d94d252ffffe53094ce53694ca53794e253c94ea53d94d653994fa53b94fe541950a540950e5489512545951a549951e54b953654a954655295323a58601f3e7441ac061fd65050411d03e40d502c408d01a404500842554954254e954e5579557fff955a559956255a957a55c956e55d957e560958e564958a561959656895ae56c95a7fff959a56795b656e95aa57095be57195ca57495da57595de57395ea57b95e257995f65809612581960a586962658396165888e9e1787d09d016af588259094024708f823508b0223086821108202961e58a963658b963bfff9632590964a591965258f9656599965a59c966a598967659b967a5a0967e5a2fffe5a1968e5a4969e5a696965a896aa5a996b25b096c65b496ae5ad96ca5b796be5b396e25b596da5b996ee5bd96f25be96fe5c097063a885e9f41740dac1624165250491d23e48d522c488d21a48452084a09f8abffff79724ef96ea4ee970a5c597125c3971a5c799025c9990a645990e647990664699226449925f50972217c993664a992e64c993a5ca993e6519943fff994a3a49952658994e655995a65a9976657996665b998265c997a662997e51d8b7609d7975c1d677579d557531d4374e9d3174a1d1f7459d0d7411dfffe17199925cc9736663998666599a25cb999a66a99ae669999e66e99b266f99b667099d267199ca673973e17b973bfff99ea67699de675975267c99fe67899f667999ee67e9a066809a1a6849a0e6829a1e6859a2a6889a366899a5268c97423a285bdf3473c1ab461d16344fd11b43dd0d342bd08b419d043407d3fff8e626919a2e5d39a3e6969a5669a9a3a6939a4a6979a426989a6669b9a7269e9a766a29a866a09a7e6a39a925d79a9bfff9aa26a98d5a6ac9ab66a79aba6a59aaa6b09aca6ab9abe6b39ac66b79ad66b49ada6b89afe6b99aea6be9aee5d18e7e15f7c7dcdf6a7d85f587d3df467cf5f347cadf227c65f107c1df9af26c0fffe6bd9b066c39b0a6c49b166c69b226c99b2a6c79b2e6cc9b366cf9b3a6d09b526d19b4e6d5fffe6d89b4a6d69b6e6d99b8a6dc9b6a6d79b7a6dd9b7e6e09b866e39ba26e49b9a6e79baa6eb9bb66e59ba66ee9bb26f19bbe6f0975a3a686a1f527449ad062a166850a11e83ea0d682ca08e81aa046808a23a9fffe5d297566f29bce6f49bd66f79bda6f99be26fa9bf27019bfa6fb9bfe7029bf67039c1a7099c023aafffe5d99c127079c2e7059c3a70c9c2a5db9c2270d9c567129c627149c4270f9c5a7119c4e7199c5e71b9c6a71c9c7a7209c865da8ebe17d7d0dd116b0d89159454114744f913544b1123446911144211fffe5d89c7e7229c967239c767249c9a16e9c9e7289ca672a9cb272d9cbe72b9cba7319cca7339cc27349cde7358607fff97727389cda7399cee73e9cfe73c9cea73d9d067409d0a7439d167449d1a7479d2a74b9d3274d9d267489d4274e97863ad85c9f3373cdab361cd6334fcd1b33dccd332bcc8b319cc43307cffff978274f9d467529d527539d567569d5e7589d6a75d9d6675e9d6e7639d827629d967619d927669d9e7699dabfff977e7689db276d9dae76f9dc676e9dc27749de27769dce7729dd67799dea7779df277d9dee77e9e027819dfe7849e165e38eae17e7d1dd076b1d887591d407471cf87351cb07231c687111c2079e0ffff9e0a7899e1a78b9e2278c9e1e78d9e4678e9e427939e627959e4a7949e667969e5e79f9e6a79b9e83fff9e7679e9e8679c9e967a39e8a7a49e9a7a89e9e7a99eaa7ab9ec27ad9eb27af9eba7b19eca7b59ece7b49ee27ba9eda7c097963b1860df53744dad3624d653504d1d33e4cd532c4c8d31a4c453084ffff97927b79f125e29f067c39f167c29f3e7cc9f1a7c79f267c89f367ca9f3a7cb9f467d29f667d09f5a5e697abfff9f727d89f6a7dd9f6e7e49f827de9f7e7e39f867e79f967e29f9a7eaa20e7e99fae881a202884a20a885a21a8899fa25e78eb217f7d11d026b0988359114044710f843510b0423106841110204fffe3ae9ef657c6b4a7bb9ee6887a2328889efa88aa24288fa22e891a236898a26e89fa26a899a27689efffdad18eea7f09fb27f1a2867ed97a689ca2828a2a28e8a4a2968b2a2a28b0a2a68b1a29e8b3a2d68b4a2da8b7a2e28b9a2ea7ef97e23bc86a5f6974a5ae962a566950a51e93ea4d692ca48e91aa446908a7fff8eca3b38ed27f49f4e7f3a2ee8bda2f28bfa3068caa3228cba3368c9a3428c0a3328cfa34a8cea34e3b88ee67f6fffe7f28e1e8d99fe28d1a3568d4a35e8e2a3628e0a3928e5a39a8e1a38e8e7a3a28eaa3a68eba3b28f0a3be8f89fe65e88ed61747cd5cf46ad587558d53f546d4f7534d4af522d467510d41f5fffe8f19fde8ed9ffa8f9a3ee8faa3f25eba3f68fea3fe900a406910a40e902a412905a41e908a4269139fd67fafffe5eca45a912a45291ca446919a456917a46e918a46a91fa4a2920a476921a4aa929a4ae92ca4c292ea4be92da4c67fb97ba3bb8611f457415ac5621164550151c53e14d452c148c51a144450816932a4cffffa4d2938a506935a4de940a4e6943a516942a51e946a52694aa522944a53694fa52e94ca542958a56695ba56bfffa57e95ca576961a58a95eab02ac2a58eac1ab0eac4ab26ac5ab1aacbab1eac8ab36acaab42acfab329609ff25dd8e7615d7c75cdd6a7585d58753dd4674f5d3474add227465d10741ddfffe965a5a2ad8ab66964ab5aadaab76adcab7aadbab7eae0ab86ae4ab8eae7ab8aae8ab96aeeabc2af1a59ffffa5a6974abceaf4abdeaf5abcaaf6abeaaf8abf2afdac02afbabe6b0bac26affac1ab08ac2ad00ac32b0fb406b0da5c280097b63bd8641f557455ad5625565550551d53e54d552c548d51a544550857fff97ca5f1ac4e971ac3ab12ac52b11ac62b10ac5eb1eac56b20ac8ab23b40eb26b40ad06b412d1cb463fffa5ca5ef97ceb21ac96b24ac9eb29acb6d05b422d19b46ad30b4cad1bb47ad31b522f40b476f41bd0eb2abd6ed49acb29739ffe5fa8efe1917d45d146b5189259514144750f943550b1423506941150214953ffffaca23bea54678a9e3eb2bacbeb39ace2b36acc2b3aad02b3bacf6b3eacf2b3fad06b44ad0ab438f03fff9ff6803ad4e975ad16b50ad1eb4897e6b52ad46b54ad3ab55ad5ab59ad5eb58ad6ab5bad76b5cad7ed34b52ab66a5de80897ee3c18649f547465ad9626565950651d93e64d592c648d91a644590867fffad82801ada6b68adaeb6aadb6b6cadbeb6eadc2d36added4eb532df0bd1ed60bd12f58b52ef5ebd72802adcab74fffeb75adc6b80adceb78ae0ab83ae12d07b4d6d0db4f6d4db586d55bd66f5fbdc2d25bd0ab7ebdcad62ae1e976a01a5f48ec21737cd9cf56ad987658d93f646d8f7634d8af622d867610d81f6fffe3c4a02a5fca02e809ae06b85ae22b86ae32b8fae2ab89ae42b8dae5ad0bb43ad0cb47ed0ab442d098f43fff97c2805a03280dae2eb9aae62b9cae76d20ae8ad23b49ed37b43ed24b486d38b4eed22b4ead33b4a2f73b5eab9ba5e680f97fa3c38651f567459ad6625165650591d63e58d562c588d61a58456085a978ae67fffa5ea3d3a5f29a4ae7aba1a042ba0ae7ebaeae8ebb5ae92ba5aec2ba8aed2bb2aeeabb9aece3d4fffe812aec697fa682bbba602bb7aee2bbca686bbdaefeba7ae4ab7aad8ab4aaccab1aac0aaeaab4ad3ebe22d90af0a9a3a03a5ff8f461957d5dd176b5d885595d417475cf97355cb17235c697115c21797f6813af22814a6abfffaeaabb6af26bcbb4e6d26b502d3cb4fed4fb546d54b542d52b54ed56b58ed65a047fff9802821af3e9a2af2abd0af32bcdb592d67b5a2d66b55ed58b5b6d69b5aad6eb5c2d78b5eed79b5f6f71b5f2bcea6b281598123d5864df587461ad8625965850611d83e60d582c608d81a604580862bd2af47fff9842820af52bd3b5fad80b5fed82b612d81b60ed87b61ad85b622d92b646d93b65ad94b702611fffe816af56bd8af5ed97b656d98af7ad99b66ad9bb676d9eb672d9fb682d89b5bed59b506d29b446da9be32daaafe29a6a08e6018f5a1977d65d1b6b6d897596d41b476cf9b356cb1b236c69b116c21bfffe824a089f68a606dacb6a2dabb6ba97bb6c2dadb6bedb1b6cedb2bdd2f76b6d2f89be2af5abe2efd2fffdf5ba696825a09e9a8b706db5b712dc6b6e2dc2b71ef45b726f46bd32f8ebe3efa1be42f78bd82f48b70efa0b722bf9a69e829984a3d88665f5d7475add627565d50751dd3e74d5d2c748dd1a7445d0876dcdafebfffafeedc5b72af5db732dcbb762f61bd92f63bd26f62be8afa3bd96f69be9afb9beeefb8be9ffffaff6bffb5aedd0b766ddcb76adddb77ef4fb76eddebd9ef91bddefbcbefafa8be92f92bde6f6abd2af7fbf02de0b0029a9a09a6148f5e1967d71d1c6b7189b597141c4770f9c3570b1c237069c117021caf02bfcfffe828affac13b6e6de1b6dedb6b78ede2b792de6b7c6de7b796df2b7d2de8b7cedf6b822df5fffe82caf6ac01b00ac03b7e2df7b686df9b7eadfbb7f2dfeb7aadceb6eada2b62ad6cb56ad42b4aad12be36fd0b826c05a6ae82f984e3d28661f5a7469ada626165a50691da3e68d5a2c688da1a6845a086bfffa6ee9b8b7fee0ab7f6e0cb836e0eb84efbabe06e0bbefefd1bf4efd4bf5afe9c6c2fe8c013182c663fffa6f6e14a6e6e00b842e11b85ae15bd2ee39bdeafc3bdeef99bf66feabf5f180beaef93c607184c6171b5bfaee21b0429baa0aa6168f6a19a7d79d1e6b7989a597941e4778f9e3578b1e237869e117821e986282bb047fffa6f2c12b056e12b05ec14b5c6d72b83ee18b882de9b88ae24b8aaf7cbdd6faabd46f97fffe619a0e2c04b05aa01b062e23b06ac1bb89ae27b896f52bea6f82b8e3199c6c6f94c7231b2c66b186beb3000b8eec19a6fa82d98a23e986a9f6a74a1ae862a966a50a91ea3ea8d6a2ca88ea1aa846a08abfffa0ba839985e830a1429b1a6be9c0a0ea97da6fe9c1a70a9c3a7229c7a7169c4a7269d0a7529d3a763fff986a83ea0ce851a746a05a80a7bfa7569c6a6b675fa5fa966a53a936a47a906a3ba8d6a2fa8a6a23b1cebfbae28b072a00a0f26158fa21ad7db5d2d6bb58ad59b542d47b4fad35b4b2d23b46ad11b422dfffe3ddb076852a75add2b746e2db73ee3ab8f6e53b8fae43b8f2e50b946e54b95ee56b962e41b966e55fffe3dba0eec28a76ee52b96ae5db97ae64b8fee2cb872e04b7b2dd4b6f2da4b632d74b572d44b4b2d14c726fefb972c1fa80e85398a63ea86b9f6e74a9aea62b966e50b91ee3eb8d6e2cb88ee1ab846e08baa30fffea04b982a06b0aefc1b9aee68bf62ff3bf6eff1c0c3034c007002c6731cdc677007c7e31fac7f7fffa74aa0aa822e29b9a6c29b9aae6fbd36f7dbe56fafc00efd5c016fedc842fbdbe971cbc6cf19bc60efb1c122e6cb0aaa07a15662a8fae1ab7dadd2b6bad8ab59ad42b47acfab35acb2b23ac6ab11ac22b866ffff986e61c9876854a7669d7a7729dea776a09a82e9daa866a1ba83ea18a87aa20a872a1fa8c6a1a98b7fff860aa23a1a6a34a896a0d980a9dfa72a9b2947a982a5aa952a4ea922a42a8f2a36a8c2a2aa892c733008b9c6c2ea8d6857987a3dc8681f607481ae0628166050811e03e80d602c808e01a804600882a1dfffee728572a37be6afecb902ff7a8cefb2bfc300bbfcb006c0c7033c127035c13304dc12b04bc13b0788676a38a8cbfffa832e44b8af018c1e707bbfd304fc0cb01ac02aff5bf6afc2bebaf96bdfaf66bd3b229c362e74b0b2a36a0625de8e7a15e7c79cde6a7985e58793de4678f5e3478ade227865e10781defffe176b02219ea0ca831af1ae1ab01efc6b85ee19bf12fc9bf16fcabf1f19ec7e7214c8ab212c847228fffe19cb0b6175a15a835b162e6eb0beff9b9d6e80c143019c077009c8b7213c7ef060c72b1b4c67f187c963090b9cec5ba8ea86898c63f186c5f7174b9aee62c567150c51f13ec4d712cc48f11ac447108c7fffb02ac5998ba804a066e42c06ec32c072e45b927037c07b03ac0e7052c6db1e5c7931e3c78b1b7c783fff9882c5ac07e859a01ec30b9dac70c0e2e46ba0707ac187217c367231c7f31fec0db1d1c6e71a1c6271e6c146e6db1ce9e1a1ae62b8fba1b07dc1d306bc18b059c143047c0fb035c0b3023c06b011c0230fffe2df861675c947e99aa666998a65e996a656994a64e992a646990a63e98ea63698ca62e98aa626988fffea3b861ea60a0fea3ea892a1198169e3a72e9b08f16983a5ae953a4ee923a42e8f3a36e8c3a2ae893c78703bba0aca0a66e85898ca3ed86c9f7274c9af262c967250c91f23ec8d722cc88f21ac847208cbfff6bc5cf6b91ec0eb923053c0f703ec18b063c193067c1971e9c19b1e7c91b215c8b3219c8bb241c903fffbf71ac47412e86ba0ec5cc03303cc153080c1a3082c247242c1f322bc8631ffc7a31cfc6e31a0c623243c36ae85b1c6a21a1be62f8fbe1af7dbdd2f6bbd8af59bd42f47bcfaf35bcb2f23bc6af11bc22f6272c31b08bfffa06ac34b80afddba12fdeb8bafdfbf8afe1c987230c917216c967244c96b25bc9c725dfffd89eb177021a16ac60ba1eeb1b28f06bc206e8ac24b0a9c973247c8cb21ac8031eac74b1bac68b18ac9cf169ba62c33a8f686e98c23f286d1f7474c5af462d167450d11f43ed0d742cd08f41ad047408d23defffe85bb9f2e8bba32e89beb6e88bfdb06cc09b069c80b201c92325fc97b272c9c3262c9d3275ca23fff8f8285cc08ee01ba66ec9b96ee77c2ab07dc2af093c9db260c927234c873204c7b31d4c6f31a4c63328cc376eb0b1d2a62a1aa6338fc21b37dcdd336bcd8b359cd43347ccfb335ccb3323cc6b311cc233fffee31a0f6e5fba36e9aba72ffac03f00ec03724ac047264ca27278c8bf28bca2b2a4ca372a2ca872a0fffee8fa103022b98b07eba6eeb2b9eb096c36f0a8ca43279c9a3250c8e3220c8231f0c7431c0c6a3190ca8f094bb2ac72a99286c98b23ec86b1f6c74b1aec62b166c50b11ec3eb0d6c2cb08ec1ab046c08b3fffa1c2c76b8d2a22b8cae70b8c2e2fba4ae9fba76e9eba86eb3ba82ea4bb3aeb4bb2eecfbb4af11bb33fffaa42845b286ec8bae6ea8ba3ae78b986e4bb8cee1bb80edebb74edbbb68ed8bb5ced5bb50ed2bb44f2a5c5a2f10b1e6a61a1b66358fd61b57dd5d346bd58b559d543547d4fb535d4b3523d46b511d4235b9e7fff73feeb5b1df06ac1ff1d8c267095c26b27cc26327aca032a8c9df28fca472a9ca532aaca9f2b074d7083fffeea2bc4f071b17f056c2b309cc5bb2aeca3b27ec99b24ec8db21ec81b1eec75b1bec69b18ecafb0dcbadac75a98e841980e3c28629f4a7429aca622964a50291ca3e28d4a2c288ca1a2844a082aa39b09bfffaa4ea91b0e2a3cb082c37a1c6c35b1f2c5eb1e2c3eb20ac7ab1eeca6b296cebb3aace9b3a3fffa906842b29ea2ab1fec62a84ec39b086c09a996bd9af06ba9ae46b79ad86b49acc6b19ac06ae9ab472b8c5b6ea3b3b2a94a1ce6348fce1b87de1d386be18b859e143847e0fb835e0b3823e06b811e0238fffeca2b18eca8a176e7bc04b292c1bf296c10724cc1b72b9ca9b2c1caef2bacb0b2eccbaf2eacba72e8a1d3fffb187029b3b7097c37eebcb0eb16ccaf32acca5727dc99724dc8d721dc8171edc7571bdc69718dcbd30adbc52cacaa4a86098863d98685f617485ae1628566150851e13e84d612c848e11a8446108863f4fffeecdc082f12c093027ca63025caf72adcb7302acb6b2d9caff2d7cb5b2d5cb532d3cb4b2d1cb43fffc21aed38edb09ec2beea5c15f2edc37b2c7cabf297c9ff267c93f237c87f207c7bf1d7c6ff1a7c63f2dec5aef15b3bea3fa1ca6398fe21b97de5d396be58b959e543947e4fb935e4b3923e46b911e42398fe6638fffe81ba8a2a12a89ea58a95ea26a956a54a94ea52a946a50a93ea4ea936a4ca92ea4aa926a48fffea958f1ea66a05ea42a8b6a15981e9e0a7369b5a676985a5b6955a4f6925a4368f5a3768c5a2b6895cb1316fbc5acf2a96687698da3f686d9f7674d9af662d967650d91f63ed8d762cd88f61ad847608dbfff97d6eaaa0d2a43c10b072ba9f089c1bb0b2c2bb0b3c2df084c2c30f7c38b0f5c3d30e6c3cb0f1c3c3174fffea4597da836bafb0e4bb530b4c26f08bc1cf059c10f02bc04effbbf8efcbbecef9bbe0ef6bbd4f2c0c3daf17b292a97a17a6238f8e1a37d8dd236b8d8a3598d423478cfa3358cb23238c6a3118c223fffe875b1f6a5aba4f055c16b2d8cb7f2f0cbc72f2c16f30acbdb308cbbf2eecc17304cc0f302cc07300fffea96a11f087b2030f3c38eebbcbcf2dbcb0f2abca4f27bc98f24bc8cf21bc80f1ebc74f1bbc68f18bcc1f173bc6eceea99e87a98ea3fa86e9f7a74e9afa62e967a50e91fa3ee8d7a2ce88fa1ae847a08ebfffb1928618f86863b21ac81b2aaca9aa66cabb372cdbb36acd9b362cd7b35acd5b352cd3b34acd1b342cf1fffe3cab2b6843b212c6c9f52c3cb092c0ca9a2bdcaf12bacae52b7cad92b4cacd2b1cac12aecab53306c2e6f1cb386a9aa18a6228f8a1a27d89d226b898a259894224788fa23588b2223886a21188222a9a7fffb1a2e4cbab2e4abb06e90bafeea6baf6eecbb0eebabb02eb8badeed1bb96ee4bb8eee2bb86ee0aa6ef18fffecf0bb5aec4baa6e94b9fae66b93ae36b87ae06b7badd6b6fada6b63ad76b57ad46b4bad16cc270fabb9ac6aa9aa84498223c88621f487421ac8622164850211c83e20d482c208c81a204480823fffb15a7d5b152593b14ac51b142c4fa83ac4db132c4bb12ac49b122c47b11ac45b112c43b10ac41b102cf4b37660ab2c2848b20ec65fffec3bb08ec0ba9b6bdbaf0ebabae4eb7bad8eb4bacceb1bac0eaebab4f30dc2d6e91b14ea109f5e5978d5e1177b5dc97695d817575d397455cf17335ca97215c6170f5c197a07aa5bbb0bfffc28f09fc406ec6c0ff0fbc277114c44f112c2c70f8c43f10ec43710cc42f10ac427108c5c7fffa9beed7a0730f9c386ee7c2db0a1c217074c173044c0b3014bff2fe4bf32fb4be72f84bdb2f54cbd7111bc66cdfaa7e85f987e3df867df5f747dadf627d65f507d1df3e7cd5f2c7c8df1a7c45f087ffffa9aeee8c2f30e5c2eb119bbab0ffc3fb0fcc457116c4ab129c443127c49b125c493123c48b121c483172fffea6cbb57117c40b0e7bba70bbc28b08ac1df05fc11f02fc05efffbf9efcfbedef9fbe1ef6fbd5f30cc4aef1ab38aa9ca1926248f921a47d91d246b918a459914244790fa43590b2423906a41190224fffec9ea076c9cb19ec9ab1a6c98b25ea56b256c94b24ec92b246c90b23ec8eb236c8cb22ec8ab226c88b3e6ce0fffecb2a07ec85b1b6c55b0f6c25b036a5daf76bc5aeb6b95adf6b65ad36b35ac76b05abb6ad5cbdf12cbbb6c99a9c684998263c98625f497425ac9622564950251c93e24d492c248c91a244490826878a1e6a98fffea2baaeaa9da902a9eaadaab5aad2ab3aacaab1aac2aafaabaaadaab2aabaaaaaa9aaa3fffaa8a84aa9caa5ca912a2ca8527bca78a9cca6ce99ca61296ca55293ca49290ca3d28dca3128aca2532c6c5aaf1db3d6ab7a1de6378fde1b77dddd376bdd8b759dd43747dcfb735dcb3723dc6b711dc237fffeedeb2ceedcb98eedabb66ed8bbaeeeebc16f04bc0ef02bc06ed0bbfeefebbf6efcbbeeefabbe6ef8fffef1eb2c6ef0bb6eec7baaee97b9fee67b93ee37b87ee07b7bedd7b6feda7b63ed77b57ed47b4bed17cb83176bc1ecf8aae687b98ee3fb86edf7b74edafb62ed67b50ed1fb3eecd7b2cec8fb1aec47b08effffbb7ece3aa8f11bc46b11ccd6330bcc3b355cd53353cd4b351cd4334fcd3b34dcd3334bcd2b349cd22cf3fffea70c47eeefc5df0eacc3f2f8cb8b2c8cacb29aca0b26ac94b23ac88b20ac7cb1dac70b1aac64b35ac4caf1fb392aa1a19e6278f9e1a77d9dd276b9d8a7599d427479cfa7359cb27239c6a7119c227babffffc3af0a4b1af2cac383310cbeb326cb77312cc8f322cc87320cc7f31ecc7731ccc6f31acc67318b3df0fdc4b6ef2cd5f175ffff313cbef2e3cb172b3ca6f283c9af253c8ef223c82f1f3c76f1c3c6af193cc930ecbabac6ea8a67ee96ba36e84b9eee72b9a6e60b95ee4eb916e3cb8cee2ab886e18b83ee06bbfff95fa9fda7f29fba7ea9f9a7e29f7a7da9f5a7d29f3a7ca9f1a7c29efa7ba9eda7b29eba7aa9e9a7a2abbaa93fffa9cea5ea91aa2ea85a57fa7929cea6da99ea61a96ea55a93ea49a90ea3da8dea31a8aea25b325c2fef0bb2d69fea12e60b8f2e18b7d2dd0b6b2d88b592d40b472cf8b352cb0b232c68b112c20bfffef21b3eb104cd0f342c40f340ccff33eccf733cccef33acce7338ccdf336ccd7334cccf332ccc7330fffeef3b26f133cd6f107ccaf315cbf72e5cb2f2b5ca77285c9b7255c8f7225c8371f5c7771c5c6b7195cd1717bbc8ecfbaaf287c98f23fc86f1f7c74f1afc62f167c50f11fc3ef0d7c2cf08fc1af047c08f30a7fffe9e5c3530d3c34b0d1ba5b0cfc33b0cdc3330cbc32b0c9c3230c7c31b0c5c3130c3c30b0c1c303170aa83fffc4a3118c4030e8bc830b8c283088c1c3058c103028c042ff8bf82fc8bec2f98be02f68bd43327c342f00b2be9e6a13a60e8f3a18e7d39d0e6b3988e593940e4738f8e3538b0e233868e113820ea6d2bf6afd6bf4afcebf2afc6bf0afbffffafb6becafaebeaafa6be8af9ebe6af96be4af8ebe2af86be0b3dacdefffecaeb25ac7eb19ac4eb0dac1eb01a9aeaf5abbeae9ab8eaddab5ead1ab2eac5aafeab9aacecd5b12ebc1abeea9ba846981a3c68619f467419ac6621964650191c63e18d462c188c61a18446081bfffbc23328c4d338bccab0e9cd77387ce1b385ce13383ce0b381ce0337fcdfb37dcdf337bcdeb379cde2ef4c5e3fffc3bf35ccd1332ccc532fccb932cccad329cca1326cc95323cc89320cc7d31dcc7131acc65338ac4bef09b276a75a13660d8f3618d7d35d0d6b3588d593540d4734f8d3534b0d233468d113420dfffeef6ccb7374cdcf372c4c7370cdbf36ecdb736ccdaf36acda7368cd9f366cd97364cd8f362cd87360bc9f179ce23fffcd67341cca7311cbe72e1cb272b1ca67281c9a7251c8e7221c8271f1c7671c1c6a7191cdc7130bbc6cb6a9da83797de3b785ddf3773ddab761dd6374fdd1b73ddcd372bdc8b719dc43707dffffb33accdb2d2ccbb32acc9b322cc7b31acc5b312cc3b30acc1b302cbfb2facbdb2f2cbbb2eacb9b2e2cfcb39ffffb2dec9fb21ec6fb15ec3fb09ec0fafdebdfaf1ebafae5eb7fad9eb4facdeb1fac1eaefab5f389c4def0cb332a74a13260c8f3218c7d31d0c6b3188c593140c4730f8c3530b0c233068c113020cfffea8eaa36a8caa2ea8aaa26a88aa1ea86aa16a84aa0ea82aa06a80a9fea7ea9f6a7ca9eea7aa9e6a78aae2aa7fffea77a97ea47a8bea17a7fe9e7a73e9b7a67e987a5be957a4fe927a43e8f7a37e8c7a2be897ce330d7bc3eccfaa3e84f983e3cf863df4f743dacf623d64f503d1cf3e3cd4f2c3c8cf1a3c44f083ffffc2332cdce373a3cdd73a1ce8339fce7b39dce7339bce6b399ce63397ce5b395ce53393ce4b391ce43fffc23f38fcddf35fcd1f32fcc5f2ffcb9f2cfcadf29fca1f26fc95f23fc89f20fc7df1dfc71f1afc65f3a7c5feef7b3feabfa1fe63f8ffe1bf7dfdd3f6bfd8bf59fd43f47fcfbf35fcb3f23fc6bf11fc23fc53ffffbc2b14cc52f14ac527148c51f146c517144c50f142c507140c4ff13ec4f713cc4ef13ac4e7138c5f3fffbc3b136c47b106c3bb0d6c2fb0a6c23b076c17b046c0bb016bffafe6bf3afb6be7af86bdbaf56ce9314ebc92ce6aa9a866989a3e68699f667499ae6629966650991e63e98d662c988e61a98466089af3fbc9bfffbcf2f3bbceaf39bce2f37bcdaf35bcd2f33bccaf31bcc2f2fbcbaf2dbcb2f2bbcaaf29bca3fffbc8af0dbbd6eddbb16eadba56e7db996e4db8d6e1db816dedb756dbdb696d8db5d6d5db516d2db4573a2c5eaf3db3f6abda1f663d8ff61bd7df5d3d6bf58bd59f543d47f4fbd35f4b3d23f46bd11f423dcefffffcef73bcceef3bacee73b8cedf3b6ced73b4cecf3b2cec73b0cebf3aeceb73acceaf3aacea73a8ffff3a6ce3b376cd7b346ccbb316cbfb2e6cb3b2b6ca7b286c9bb256c8fb226c83b1f6c77b1c6c6bb196cefb17ebcfacfeaafa87e98fa3fe86f9f7e74f9afe62f967e50f91fe3ef8d7e2cf88fe1af847e08fb167c59bfffc593163c58b161c58315fc57b15dc57315bc56b159c563157c55b155c553153c54b151c54317dffff14dc4d711dc4170edc3570bdc29708dc1d705dc11702dc056ffdbf96fcdbed6f9dbe16f6dbd573a5c596f25b396aa5a1966258f961a57d95d256b958a559954254794fa53594b2523946a51194225
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 13248 13632)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 13248 13632 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n106 := eval% (catRows 13248 (row 23 24 24 P) 106 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n106eq : catRows 13248 (row 23 24 24 P) 106 0 = block0n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block106n107 := eval% (catRows 13248 (row 23 24 24 P) 107 106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block106n107eq : catRows 13248 (row 23 24 24 P) 107 106 = block106n107 := by decide +kernel
def block0n213 := block0n106 + (block106n107 <<< 1404288)
theorem block0n213eq : catRows 13248 (row 23 24 24 P) 213 0 = block0n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 0 block0n106 block106n107 block0n106eq block106n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block213n106 := eval% (catRows 13248 (row 23 24 24 P) 106 213)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block213n106eq : catRows 13248 (row 23 24 24 P) 106 213 = block213n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block319n107 := eval% (catRows 13248 (row 23 24 24 P) 107 319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block319n107eq : catRows 13248 (row 23 24 24 P) 107 319 = block319n107 := by decide +kernel
def block213n213 := block213n106 + (block319n107 <<< 1404288)
theorem block213n213eq : catRows 13248 (row 23 24 24 P) 213 213 = block213n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 213 block213n106 block319n107 block213n106eq block319n107eq
def block0n426 := block0n213 + (block213n213 <<< 2821824)
theorem block0n426eq : catRows 13248 (row 23 24 24 P) 426 0 = block0n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 0 block0n213 block213n213 block0n213eq block213n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block426n106 := eval% (catRows 13248 (row 23 24 24 P) 106 426)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block426n106eq : catRows 13248 (row 23 24 24 P) 106 426 = block426n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block532n107 := eval% (catRows 13248 (row 23 24 24 P) 107 532)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block532n107eq : catRows 13248 (row 23 24 24 P) 107 532 = block532n107 := by decide +kernel
def block426n213 := block426n106 + (block532n107 <<< 1404288)
theorem block426n213eq : catRows 13248 (row 23 24 24 P) 213 426 = block426n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 426 block426n106 block532n107 block426n106eq block532n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block639n106 := eval% (catRows 13248 (row 23 24 24 P) 106 639)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block639n106eq : catRows 13248 (row 23 24 24 P) 106 639 = block639n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block745n107 := eval% (catRows 13248 (row 23 24 24 P) 107 745)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block745n107eq : catRows 13248 (row 23 24 24 P) 107 745 = block745n107 := by decide +kernel
def block639n213 := block639n106 + (block745n107 <<< 1404288)
theorem block639n213eq : catRows 13248 (row 23 24 24 P) 213 639 = block639n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 639 block639n106 block745n107 block639n106eq block745n107eq
def block426n426 := block426n213 + (block639n213 <<< 2821824)
theorem block426n426eq : catRows 13248 (row 23 24 24 P) 426 426 = block426n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 426 block426n213 block639n213 block426n213eq block639n213eq
def block0n852 := block0n426 + (block426n426 <<< 5643648)
theorem block0n852eq : catRows 13248 (row 23 24 24 P) 852 0 = block0n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 0 block0n426 block426n426 block0n426eq block426n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block852n106 := eval% (catRows 13248 (row 23 24 24 P) 106 852)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block852n106eq : catRows 13248 (row 23 24 24 P) 106 852 = block852n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block958n107 := eval% (catRows 13248 (row 23 24 24 P) 107 958)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block958n107eq : catRows 13248 (row 23 24 24 P) 107 958 = block958n107 := by decide +kernel
def block852n213 := block852n106 + (block958n107 <<< 1404288)
theorem block852n213eq : catRows 13248 (row 23 24 24 P) 213 852 = block852n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 852 block852n106 block958n107 block852n106eq block958n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1065n106 := eval% (catRows 13248 (row 23 24 24 P) 106 1065)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1065n106eq : catRows 13248 (row 23 24 24 P) 106 1065 = block1065n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1171n107 := eval% (catRows 13248 (row 23 24 24 P) 107 1171)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1171n107eq : catRows 13248 (row 23 24 24 P) 107 1171 = block1171n107 := by decide +kernel
def block1065n213 := block1065n106 + (block1171n107 <<< 1404288)
theorem block1065n213eq : catRows 13248 (row 23 24 24 P) 213 1065 = block1065n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 1065 block1065n106 block1171n107 block1065n106eq block1171n107eq
def block852n426 := block852n213 + (block1065n213 <<< 2821824)
theorem block852n426eq : catRows 13248 (row 23 24 24 P) 426 852 = block852n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 852 block852n213 block1065n213 block852n213eq block1065n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1278n106 := eval% (catRows 13248 (row 23 24 24 P) 106 1278)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1278n106eq : catRows 13248 (row 23 24 24 P) 106 1278 = block1278n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1384n107 := eval% (catRows 13248 (row 23 24 24 P) 107 1384)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1384n107eq : catRows 13248 (row 23 24 24 P) 107 1384 = block1384n107 := by decide +kernel
def block1278n213 := block1278n106 + (block1384n107 <<< 1404288)
theorem block1278n213eq : catRows 13248 (row 23 24 24 P) 213 1278 = block1278n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 1278 block1278n106 block1384n107 block1278n106eq block1384n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1491n106 := eval% (catRows 13248 (row 23 24 24 P) 106 1491)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1491n106eq : catRows 13248 (row 23 24 24 P) 106 1491 = block1491n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1597n107 := eval% (catRows 13248 (row 23 24 24 P) 107 1597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1597n107eq : catRows 13248 (row 23 24 24 P) 107 1597 = block1597n107 := by decide +kernel
def block1491n213 := block1491n106 + (block1597n107 <<< 1404288)
theorem block1491n213eq : catRows 13248 (row 23 24 24 P) 213 1491 = block1491n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 1491 block1491n106 block1597n107 block1491n106eq block1597n107eq
def block1278n426 := block1278n213 + (block1491n213 <<< 2821824)
theorem block1278n426eq : catRows 13248 (row 23 24 24 P) 426 1278 = block1278n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 1278 block1278n213 block1491n213 block1278n213eq block1491n213eq
def block852n852 := block852n426 + (block1278n426 <<< 5643648)
theorem block852n852eq : catRows 13248 (row 23 24 24 P) 852 852 = block852n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 852 block852n426 block1278n426 block852n426eq block1278n426eq
def block0n1704 := block0n852 + (block852n852 <<< 11287296)
theorem block0n1704eq : catRows 13248 (row 23 24 24 P) 1704 0 = block0n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 0 block0n852 block852n852 block0n852eq block852n852eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1704n106 := eval% (catRows 13248 (row 23 24 24 P) 106 1704)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1704n106eq : catRows 13248 (row 23 24 24 P) 106 1704 = block1704n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1810n107 := eval% (catRows 13248 (row 23 24 24 P) 107 1810)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1810n107eq : catRows 13248 (row 23 24 24 P) 107 1810 = block1810n107 := by decide +kernel
def block1704n213 := block1704n106 + (block1810n107 <<< 1404288)
theorem block1704n213eq : catRows 13248 (row 23 24 24 P) 213 1704 = block1704n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 1704 block1704n106 block1810n107 block1704n106eq block1810n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1917n106 := eval% (catRows 13248 (row 23 24 24 P) 106 1917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1917n106eq : catRows 13248 (row 23 24 24 P) 106 1917 = block1917n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2023n107 := eval% (catRows 13248 (row 23 24 24 P) 107 2023)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2023n107eq : catRows 13248 (row 23 24 24 P) 107 2023 = block2023n107 := by decide +kernel
def block1917n213 := block1917n106 + (block2023n107 <<< 1404288)
theorem block1917n213eq : catRows 13248 (row 23 24 24 P) 213 1917 = block1917n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 1917 block1917n106 block2023n107 block1917n106eq block2023n107eq
def block1704n426 := block1704n213 + (block1917n213 <<< 2821824)
theorem block1704n426eq : catRows 13248 (row 23 24 24 P) 426 1704 = block1704n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 1704 block1704n213 block1917n213 block1704n213eq block1917n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2130n106 := eval% (catRows 13248 (row 23 24 24 P) 106 2130)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2130n106eq : catRows 13248 (row 23 24 24 P) 106 2130 = block2130n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2236n107 := eval% (catRows 13248 (row 23 24 24 P) 107 2236)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2236n107eq : catRows 13248 (row 23 24 24 P) 107 2236 = block2236n107 := by decide +kernel
def block2130n213 := block2130n106 + (block2236n107 <<< 1404288)
theorem block2130n213eq : catRows 13248 (row 23 24 24 P) 213 2130 = block2130n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 2130 block2130n106 block2236n107 block2130n106eq block2236n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2343n106 := eval% (catRows 13248 (row 23 24 24 P) 106 2343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2343n106eq : catRows 13248 (row 23 24 24 P) 106 2343 = block2343n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2449n107 := eval% (catRows 13248 (row 23 24 24 P) 107 2449)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2449n107eq : catRows 13248 (row 23 24 24 P) 107 2449 = block2449n107 := by decide +kernel
def block2343n213 := block2343n106 + (block2449n107 <<< 1404288)
theorem block2343n213eq : catRows 13248 (row 23 24 24 P) 213 2343 = block2343n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 2343 block2343n106 block2449n107 block2343n106eq block2449n107eq
def block2130n426 := block2130n213 + (block2343n213 <<< 2821824)
theorem block2130n426eq : catRows 13248 (row 23 24 24 P) 426 2130 = block2130n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 2130 block2130n213 block2343n213 block2130n213eq block2343n213eq
def block1704n852 := block1704n426 + (block2130n426 <<< 5643648)
theorem block1704n852eq : catRows 13248 (row 23 24 24 P) 852 1704 = block1704n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 1704 block1704n426 block2130n426 block1704n426eq block2130n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2556n106 := eval% (catRows 13248 (row 23 24 24 P) 106 2556)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2556n106eq : catRows 13248 (row 23 24 24 P) 106 2556 = block2556n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2662n107 := eval% (catRows 13248 (row 23 24 24 P) 107 2662)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2662n107eq : catRows 13248 (row 23 24 24 P) 107 2662 = block2662n107 := by decide +kernel
def block2556n213 := block2556n106 + (block2662n107 <<< 1404288)
theorem block2556n213eq : catRows 13248 (row 23 24 24 P) 213 2556 = block2556n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 2556 block2556n106 block2662n107 block2556n106eq block2662n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2769n106 := eval% (catRows 13248 (row 23 24 24 P) 106 2769)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2769n106eq : catRows 13248 (row 23 24 24 P) 106 2769 = block2769n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2875n107 := eval% (catRows 13248 (row 23 24 24 P) 107 2875)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2875n107eq : catRows 13248 (row 23 24 24 P) 107 2875 = block2875n107 := by decide +kernel
def block2769n213 := block2769n106 + (block2875n107 <<< 1404288)
theorem block2769n213eq : catRows 13248 (row 23 24 24 P) 213 2769 = block2769n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 2769 block2769n106 block2875n107 block2769n106eq block2875n107eq
def block2556n426 := block2556n213 + (block2769n213 <<< 2821824)
theorem block2556n426eq : catRows 13248 (row 23 24 24 P) 426 2556 = block2556n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 2556 block2556n213 block2769n213 block2556n213eq block2769n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2982n106 := eval% (catRows 13248 (row 23 24 24 P) 106 2982)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2982n106eq : catRows 13248 (row 23 24 24 P) 106 2982 = block2982n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3088n107 := eval% (catRows 13248 (row 23 24 24 P) 107 3088)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3088n107eq : catRows 13248 (row 23 24 24 P) 107 3088 = block3088n107 := by decide +kernel
def block2982n213 := block2982n106 + (block3088n107 <<< 1404288)
theorem block2982n213eq : catRows 13248 (row 23 24 24 P) 213 2982 = block2982n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 2982 block2982n106 block3088n107 block2982n106eq block3088n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3195n106 := eval% (catRows 13248 (row 23 24 24 P) 106 3195)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3195n106eq : catRows 13248 (row 23 24 24 P) 106 3195 = block3195n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3301n107 := eval% (catRows 13248 (row 23 24 24 P) 107 3301)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3301n107eq : catRows 13248 (row 23 24 24 P) 107 3301 = block3301n107 := by decide +kernel
def block3195n213 := block3195n106 + (block3301n107 <<< 1404288)
theorem block3195n213eq : catRows 13248 (row 23 24 24 P) 213 3195 = block3195n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 3195 block3195n106 block3301n107 block3195n106eq block3301n107eq
def block2982n426 := block2982n213 + (block3195n213 <<< 2821824)
theorem block2982n426eq : catRows 13248 (row 23 24 24 P) 426 2982 = block2982n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 2982 block2982n213 block3195n213 block2982n213eq block3195n213eq
def block2556n852 := block2556n426 + (block2982n426 <<< 5643648)
theorem block2556n852eq : catRows 13248 (row 23 24 24 P) 852 2556 = block2556n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 2556 block2556n426 block2982n426 block2556n426eq block2982n426eq
def block1704n1704 := block1704n852 + (block2556n852 <<< 11287296)
theorem block1704n1704eq : catRows 13248 (row 23 24 24 P) 1704 1704 = block1704n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 1704 block1704n852 block2556n852 block1704n852eq block2556n852eq
def block0n3408 := block0n1704 + (block1704n1704 <<< 22574592)
theorem block0n3408eq : catRows 13248 (row 23 24 24 P) 3408 0 = block0n3408 :=
  PivotSteps.join 13248 (row 23 24 24 P) 1704 1704 0 block0n1704 block1704n1704 block0n1704eq block1704n1704eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3408n106 := eval% (catRows 13248 (row 23 24 24 P) 106 3408)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3408n106eq : catRows 13248 (row 23 24 24 P) 106 3408 = block3408n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3514n107 := eval% (catRows 13248 (row 23 24 24 P) 107 3514)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3514n107eq : catRows 13248 (row 23 24 24 P) 107 3514 = block3514n107 := by decide +kernel
def block3408n213 := block3408n106 + (block3514n107 <<< 1404288)
theorem block3408n213eq : catRows 13248 (row 23 24 24 P) 213 3408 = block3408n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 3408 block3408n106 block3514n107 block3408n106eq block3514n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3621n106 := eval% (catRows 13248 (row 23 24 24 P) 106 3621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3621n106eq : catRows 13248 (row 23 24 24 P) 106 3621 = block3621n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3727n107 := eval% (catRows 13248 (row 23 24 24 P) 107 3727)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3727n107eq : catRows 13248 (row 23 24 24 P) 107 3727 = block3727n107 := by decide +kernel
def block3621n213 := block3621n106 + (block3727n107 <<< 1404288)
theorem block3621n213eq : catRows 13248 (row 23 24 24 P) 213 3621 = block3621n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 3621 block3621n106 block3727n107 block3621n106eq block3727n107eq
def block3408n426 := block3408n213 + (block3621n213 <<< 2821824)
theorem block3408n426eq : catRows 13248 (row 23 24 24 P) 426 3408 = block3408n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 3408 block3408n213 block3621n213 block3408n213eq block3621n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3834n106 := eval% (catRows 13248 (row 23 24 24 P) 106 3834)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3834n106eq : catRows 13248 (row 23 24 24 P) 106 3834 = block3834n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3940n107 := eval% (catRows 13248 (row 23 24 24 P) 107 3940)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3940n107eq : catRows 13248 (row 23 24 24 P) 107 3940 = block3940n107 := by decide +kernel
def block3834n213 := block3834n106 + (block3940n107 <<< 1404288)
theorem block3834n213eq : catRows 13248 (row 23 24 24 P) 213 3834 = block3834n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 3834 block3834n106 block3940n107 block3834n106eq block3940n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4047n106 := eval% (catRows 13248 (row 23 24 24 P) 106 4047)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4047n106eq : catRows 13248 (row 23 24 24 P) 106 4047 = block4047n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4153n107 := eval% (catRows 13248 (row 23 24 24 P) 107 4153)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4153n107eq : catRows 13248 (row 23 24 24 P) 107 4153 = block4153n107 := by decide +kernel
def block4047n213 := block4047n106 + (block4153n107 <<< 1404288)
theorem block4047n213eq : catRows 13248 (row 23 24 24 P) 213 4047 = block4047n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 4047 block4047n106 block4153n107 block4047n106eq block4153n107eq
def block3834n426 := block3834n213 + (block4047n213 <<< 2821824)
theorem block3834n426eq : catRows 13248 (row 23 24 24 P) 426 3834 = block3834n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 3834 block3834n213 block4047n213 block3834n213eq block4047n213eq
def block3408n852 := block3408n426 + (block3834n426 <<< 5643648)
theorem block3408n852eq : catRows 13248 (row 23 24 24 P) 852 3408 = block3408n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 3408 block3408n426 block3834n426 block3408n426eq block3834n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4260n106 := eval% (catRows 13248 (row 23 24 24 P) 106 4260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4260n106eq : catRows 13248 (row 23 24 24 P) 106 4260 = block4260n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4366n107 := eval% (catRows 13248 (row 23 24 24 P) 107 4366)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4366n107eq : catRows 13248 (row 23 24 24 P) 107 4366 = block4366n107 := by decide +kernel
def block4260n213 := block4260n106 + (block4366n107 <<< 1404288)
theorem block4260n213eq : catRows 13248 (row 23 24 24 P) 213 4260 = block4260n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 4260 block4260n106 block4366n107 block4260n106eq block4366n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4473n106 := eval% (catRows 13248 (row 23 24 24 P) 106 4473)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4473n106eq : catRows 13248 (row 23 24 24 P) 106 4473 = block4473n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4579n107 := eval% (catRows 13248 (row 23 24 24 P) 107 4579)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4579n107eq : catRows 13248 (row 23 24 24 P) 107 4579 = block4579n107 := by decide +kernel
def block4473n213 := block4473n106 + (block4579n107 <<< 1404288)
theorem block4473n213eq : catRows 13248 (row 23 24 24 P) 213 4473 = block4473n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 4473 block4473n106 block4579n107 block4473n106eq block4579n107eq
def block4260n426 := block4260n213 + (block4473n213 <<< 2821824)
theorem block4260n426eq : catRows 13248 (row 23 24 24 P) 426 4260 = block4260n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 4260 block4260n213 block4473n213 block4260n213eq block4473n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4686n106 := eval% (catRows 13248 (row 23 24 24 P) 106 4686)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4686n106eq : catRows 13248 (row 23 24 24 P) 106 4686 = block4686n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4792n107 := eval% (catRows 13248 (row 23 24 24 P) 107 4792)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4792n107eq : catRows 13248 (row 23 24 24 P) 107 4792 = block4792n107 := by decide +kernel
def block4686n213 := block4686n106 + (block4792n107 <<< 1404288)
theorem block4686n213eq : catRows 13248 (row 23 24 24 P) 213 4686 = block4686n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 4686 block4686n106 block4792n107 block4686n106eq block4792n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4899n106 := eval% (catRows 13248 (row 23 24 24 P) 106 4899)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4899n106eq : catRows 13248 (row 23 24 24 P) 106 4899 = block4899n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5005n107 := eval% (catRows 13248 (row 23 24 24 P) 107 5005)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5005n107eq : catRows 13248 (row 23 24 24 P) 107 5005 = block5005n107 := by decide +kernel
def block4899n213 := block4899n106 + (block5005n107 <<< 1404288)
theorem block4899n213eq : catRows 13248 (row 23 24 24 P) 213 4899 = block4899n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 4899 block4899n106 block5005n107 block4899n106eq block5005n107eq
def block4686n426 := block4686n213 + (block4899n213 <<< 2821824)
theorem block4686n426eq : catRows 13248 (row 23 24 24 P) 426 4686 = block4686n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 4686 block4686n213 block4899n213 block4686n213eq block4899n213eq
def block4260n852 := block4260n426 + (block4686n426 <<< 5643648)
theorem block4260n852eq : catRows 13248 (row 23 24 24 P) 852 4260 = block4260n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 4260 block4260n426 block4686n426 block4260n426eq block4686n426eq
def block3408n1704 := block3408n852 + (block4260n852 <<< 11287296)
theorem block3408n1704eq : catRows 13248 (row 23 24 24 P) 1704 3408 = block3408n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 3408 block3408n852 block4260n852 block3408n852eq block4260n852eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5112n106 := eval% (catRows 13248 (row 23 24 24 P) 106 5112)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5112n106eq : catRows 13248 (row 23 24 24 P) 106 5112 = block5112n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5218n107 := eval% (catRows 13248 (row 23 24 24 P) 107 5218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5218n107eq : catRows 13248 (row 23 24 24 P) 107 5218 = block5218n107 := by decide +kernel
def block5112n213 := block5112n106 + (block5218n107 <<< 1404288)
theorem block5112n213eq : catRows 13248 (row 23 24 24 P) 213 5112 = block5112n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 5112 block5112n106 block5218n107 block5112n106eq block5218n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5325n106 := eval% (catRows 13248 (row 23 24 24 P) 106 5325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5325n106eq : catRows 13248 (row 23 24 24 P) 106 5325 = block5325n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5431n107 := eval% (catRows 13248 (row 23 24 24 P) 107 5431)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5431n107eq : catRows 13248 (row 23 24 24 P) 107 5431 = block5431n107 := by decide +kernel
def block5325n213 := block5325n106 + (block5431n107 <<< 1404288)
theorem block5325n213eq : catRows 13248 (row 23 24 24 P) 213 5325 = block5325n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 5325 block5325n106 block5431n107 block5325n106eq block5431n107eq
def block5112n426 := block5112n213 + (block5325n213 <<< 2821824)
theorem block5112n426eq : catRows 13248 (row 23 24 24 P) 426 5112 = block5112n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 5112 block5112n213 block5325n213 block5112n213eq block5325n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5538n106 := eval% (catRows 13248 (row 23 24 24 P) 106 5538)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5538n106eq : catRows 13248 (row 23 24 24 P) 106 5538 = block5538n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5644n107 := eval% (catRows 13248 (row 23 24 24 P) 107 5644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5644n107eq : catRows 13248 (row 23 24 24 P) 107 5644 = block5644n107 := by decide +kernel
def block5538n213 := block5538n106 + (block5644n107 <<< 1404288)
theorem block5538n213eq : catRows 13248 (row 23 24 24 P) 213 5538 = block5538n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 5538 block5538n106 block5644n107 block5538n106eq block5644n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5751n106 := eval% (catRows 13248 (row 23 24 24 P) 106 5751)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5751n106eq : catRows 13248 (row 23 24 24 P) 106 5751 = block5751n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5857n107 := eval% (catRows 13248 (row 23 24 24 P) 107 5857)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5857n107eq : catRows 13248 (row 23 24 24 P) 107 5857 = block5857n107 := by decide +kernel
def block5751n213 := block5751n106 + (block5857n107 <<< 1404288)
theorem block5751n213eq : catRows 13248 (row 23 24 24 P) 213 5751 = block5751n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 5751 block5751n106 block5857n107 block5751n106eq block5857n107eq
def block5538n426 := block5538n213 + (block5751n213 <<< 2821824)
theorem block5538n426eq : catRows 13248 (row 23 24 24 P) 426 5538 = block5538n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 5538 block5538n213 block5751n213 block5538n213eq block5751n213eq
def block5112n852 := block5112n426 + (block5538n426 <<< 5643648)
theorem block5112n852eq : catRows 13248 (row 23 24 24 P) 852 5112 = block5112n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 5112 block5112n426 block5538n426 block5112n426eq block5538n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5964n106 := eval% (catRows 13248 (row 23 24 24 P) 106 5964)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5964n106eq : catRows 13248 (row 23 24 24 P) 106 5964 = block5964n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6070n107 := eval% (catRows 13248 (row 23 24 24 P) 107 6070)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6070n107eq : catRows 13248 (row 23 24 24 P) 107 6070 = block6070n107 := by decide +kernel
def block5964n213 := block5964n106 + (block6070n107 <<< 1404288)
theorem block5964n213eq : catRows 13248 (row 23 24 24 P) 213 5964 = block5964n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 5964 block5964n106 block6070n107 block5964n106eq block6070n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6177n106 := eval% (catRows 13248 (row 23 24 24 P) 106 6177)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6177n106eq : catRows 13248 (row 23 24 24 P) 106 6177 = block6177n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6283n107 := eval% (catRows 13248 (row 23 24 24 P) 107 6283)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6283n107eq : catRows 13248 (row 23 24 24 P) 107 6283 = block6283n107 := by decide +kernel
def block6177n213 := block6177n106 + (block6283n107 <<< 1404288)
theorem block6177n213eq : catRows 13248 (row 23 24 24 P) 213 6177 = block6177n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 6177 block6177n106 block6283n107 block6177n106eq block6283n107eq
def block5964n426 := block5964n213 + (block6177n213 <<< 2821824)
theorem block5964n426eq : catRows 13248 (row 23 24 24 P) 426 5964 = block5964n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 5964 block5964n213 block6177n213 block5964n213eq block6177n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6390n106 := eval% (catRows 13248 (row 23 24 24 P) 106 6390)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6390n106eq : catRows 13248 (row 23 24 24 P) 106 6390 = block6390n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6496n107 := eval% (catRows 13248 (row 23 24 24 P) 107 6496)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6496n107eq : catRows 13248 (row 23 24 24 P) 107 6496 = block6496n107 := by decide +kernel
def block6390n213 := block6390n106 + (block6496n107 <<< 1404288)
theorem block6390n213eq : catRows 13248 (row 23 24 24 P) 213 6390 = block6390n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 6390 block6390n106 block6496n107 block6390n106eq block6496n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6603n106 := eval% (catRows 13248 (row 23 24 24 P) 106 6603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6603n106eq : catRows 13248 (row 23 24 24 P) 106 6603 = block6603n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6709n107 := eval% (catRows 13248 (row 23 24 24 P) 107 6709)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6709n107eq : catRows 13248 (row 23 24 24 P) 107 6709 = block6709n107 := by decide +kernel
def block6603n213 := block6603n106 + (block6709n107 <<< 1404288)
theorem block6603n213eq : catRows 13248 (row 23 24 24 P) 213 6603 = block6603n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 6603 block6603n106 block6709n107 block6603n106eq block6709n107eq
def block6390n426 := block6390n213 + (block6603n213 <<< 2821824)
theorem block6390n426eq : catRows 13248 (row 23 24 24 P) 426 6390 = block6390n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 6390 block6390n213 block6603n213 block6390n213eq block6603n213eq
def block5964n852 := block5964n426 + (block6390n426 <<< 5643648)
theorem block5964n852eq : catRows 13248 (row 23 24 24 P) 852 5964 = block5964n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 5964 block5964n426 block6390n426 block5964n426eq block6390n426eq
def block5112n1704 := block5112n852 + (block5964n852 <<< 11287296)
theorem block5112n1704eq : catRows 13248 (row 23 24 24 P) 1704 5112 = block5112n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 5112 block5112n852 block5964n852 block5112n852eq block5964n852eq
def block3408n3408 := block3408n1704 + (block5112n1704 <<< 22574592)
theorem block3408n3408eq : catRows 13248 (row 23 24 24 P) 3408 3408 = block3408n3408 :=
  PivotSteps.join 13248 (row 23 24 24 P) 1704 1704 3408 block3408n1704 block5112n1704 block3408n1704eq block5112n1704eq
def block0n6816 := block0n3408 + (block3408n3408 <<< 45149184)
theorem block0n6816eq : catRows 13248 (row 23 24 24 P) 6816 0 = block0n6816 :=
  PivotSteps.join 13248 (row 23 24 24 P) 3408 3408 0 block0n3408 block3408n3408 block0n3408eq block3408n3408eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6816n106 := eval% (catRows 13248 (row 23 24 24 P) 106 6816)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6816n106eq : catRows 13248 (row 23 24 24 P) 106 6816 = block6816n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6922n107 := eval% (catRows 13248 (row 23 24 24 P) 107 6922)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6922n107eq : catRows 13248 (row 23 24 24 P) 107 6922 = block6922n107 := by decide +kernel
def block6816n213 := block6816n106 + (block6922n107 <<< 1404288)
theorem block6816n213eq : catRows 13248 (row 23 24 24 P) 213 6816 = block6816n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 6816 block6816n106 block6922n107 block6816n106eq block6922n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7029n106 := eval% (catRows 13248 (row 23 24 24 P) 106 7029)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7029n106eq : catRows 13248 (row 23 24 24 P) 106 7029 = block7029n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7135n107 := eval% (catRows 13248 (row 23 24 24 P) 107 7135)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7135n107eq : catRows 13248 (row 23 24 24 P) 107 7135 = block7135n107 := by decide +kernel
def block7029n213 := block7029n106 + (block7135n107 <<< 1404288)
theorem block7029n213eq : catRows 13248 (row 23 24 24 P) 213 7029 = block7029n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 7029 block7029n106 block7135n107 block7029n106eq block7135n107eq
def block6816n426 := block6816n213 + (block7029n213 <<< 2821824)
theorem block6816n426eq : catRows 13248 (row 23 24 24 P) 426 6816 = block6816n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 6816 block6816n213 block7029n213 block6816n213eq block7029n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7242n106 := eval% (catRows 13248 (row 23 24 24 P) 106 7242)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7242n106eq : catRows 13248 (row 23 24 24 P) 106 7242 = block7242n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7348n107 := eval% (catRows 13248 (row 23 24 24 P) 107 7348)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7348n107eq : catRows 13248 (row 23 24 24 P) 107 7348 = block7348n107 := by decide +kernel
def block7242n213 := block7242n106 + (block7348n107 <<< 1404288)
theorem block7242n213eq : catRows 13248 (row 23 24 24 P) 213 7242 = block7242n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 7242 block7242n106 block7348n107 block7242n106eq block7348n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7455n106 := eval% (catRows 13248 (row 23 24 24 P) 106 7455)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7455n106eq : catRows 13248 (row 23 24 24 P) 106 7455 = block7455n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7561n107 := eval% (catRows 13248 (row 23 24 24 P) 107 7561)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7561n107eq : catRows 13248 (row 23 24 24 P) 107 7561 = block7561n107 := by decide +kernel
def block7455n213 := block7455n106 + (block7561n107 <<< 1404288)
theorem block7455n213eq : catRows 13248 (row 23 24 24 P) 213 7455 = block7455n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 7455 block7455n106 block7561n107 block7455n106eq block7561n107eq
def block7242n426 := block7242n213 + (block7455n213 <<< 2821824)
theorem block7242n426eq : catRows 13248 (row 23 24 24 P) 426 7242 = block7242n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 7242 block7242n213 block7455n213 block7242n213eq block7455n213eq
def block6816n852 := block6816n426 + (block7242n426 <<< 5643648)
theorem block6816n852eq : catRows 13248 (row 23 24 24 P) 852 6816 = block6816n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 6816 block6816n426 block7242n426 block6816n426eq block7242n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7668n106 := eval% (catRows 13248 (row 23 24 24 P) 106 7668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7668n106eq : catRows 13248 (row 23 24 24 P) 106 7668 = block7668n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7774n107 := eval% (catRows 13248 (row 23 24 24 P) 107 7774)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7774n107eq : catRows 13248 (row 23 24 24 P) 107 7774 = block7774n107 := by decide +kernel
def block7668n213 := block7668n106 + (block7774n107 <<< 1404288)
theorem block7668n213eq : catRows 13248 (row 23 24 24 P) 213 7668 = block7668n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 7668 block7668n106 block7774n107 block7668n106eq block7774n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7881n106 := eval% (catRows 13248 (row 23 24 24 P) 106 7881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7881n106eq : catRows 13248 (row 23 24 24 P) 106 7881 = block7881n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7987n107 := eval% (catRows 13248 (row 23 24 24 P) 107 7987)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7987n107eq : catRows 13248 (row 23 24 24 P) 107 7987 = block7987n107 := by decide +kernel
def block7881n213 := block7881n106 + (block7987n107 <<< 1404288)
theorem block7881n213eq : catRows 13248 (row 23 24 24 P) 213 7881 = block7881n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 7881 block7881n106 block7987n107 block7881n106eq block7987n107eq
def block7668n426 := block7668n213 + (block7881n213 <<< 2821824)
theorem block7668n426eq : catRows 13248 (row 23 24 24 P) 426 7668 = block7668n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 7668 block7668n213 block7881n213 block7668n213eq block7881n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8094n106 := eval% (catRows 13248 (row 23 24 24 P) 106 8094)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8094n106eq : catRows 13248 (row 23 24 24 P) 106 8094 = block8094n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8200n107 := eval% (catRows 13248 (row 23 24 24 P) 107 8200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8200n107eq : catRows 13248 (row 23 24 24 P) 107 8200 = block8200n107 := by decide +kernel
def block8094n213 := block8094n106 + (block8200n107 <<< 1404288)
theorem block8094n213eq : catRows 13248 (row 23 24 24 P) 213 8094 = block8094n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 8094 block8094n106 block8200n107 block8094n106eq block8200n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8307n106 := eval% (catRows 13248 (row 23 24 24 P) 106 8307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8307n106eq : catRows 13248 (row 23 24 24 P) 106 8307 = block8307n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8413n107 := eval% (catRows 13248 (row 23 24 24 P) 107 8413)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8413n107eq : catRows 13248 (row 23 24 24 P) 107 8413 = block8413n107 := by decide +kernel
def block8307n213 := block8307n106 + (block8413n107 <<< 1404288)
theorem block8307n213eq : catRows 13248 (row 23 24 24 P) 213 8307 = block8307n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 8307 block8307n106 block8413n107 block8307n106eq block8413n107eq
def block8094n426 := block8094n213 + (block8307n213 <<< 2821824)
theorem block8094n426eq : catRows 13248 (row 23 24 24 P) 426 8094 = block8094n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 8094 block8094n213 block8307n213 block8094n213eq block8307n213eq
def block7668n852 := block7668n426 + (block8094n426 <<< 5643648)
theorem block7668n852eq : catRows 13248 (row 23 24 24 P) 852 7668 = block7668n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 7668 block7668n426 block8094n426 block7668n426eq block8094n426eq
def block6816n1704 := block6816n852 + (block7668n852 <<< 11287296)
theorem block6816n1704eq : catRows 13248 (row 23 24 24 P) 1704 6816 = block6816n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 6816 block6816n852 block7668n852 block6816n852eq block7668n852eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8520n106 := eval% (catRows 13248 (row 23 24 24 P) 106 8520)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8520n106eq : catRows 13248 (row 23 24 24 P) 106 8520 = block8520n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8626n107 := eval% (catRows 13248 (row 23 24 24 P) 107 8626)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8626n107eq : catRows 13248 (row 23 24 24 P) 107 8626 = block8626n107 := by decide +kernel
def block8520n213 := block8520n106 + (block8626n107 <<< 1404288)
theorem block8520n213eq : catRows 13248 (row 23 24 24 P) 213 8520 = block8520n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 8520 block8520n106 block8626n107 block8520n106eq block8626n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8733n106 := eval% (catRows 13248 (row 23 24 24 P) 106 8733)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8733n106eq : catRows 13248 (row 23 24 24 P) 106 8733 = block8733n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8839n107 := eval% (catRows 13248 (row 23 24 24 P) 107 8839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8839n107eq : catRows 13248 (row 23 24 24 P) 107 8839 = block8839n107 := by decide +kernel
def block8733n213 := block8733n106 + (block8839n107 <<< 1404288)
theorem block8733n213eq : catRows 13248 (row 23 24 24 P) 213 8733 = block8733n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 8733 block8733n106 block8839n107 block8733n106eq block8839n107eq
def block8520n426 := block8520n213 + (block8733n213 <<< 2821824)
theorem block8520n426eq : catRows 13248 (row 23 24 24 P) 426 8520 = block8520n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 8520 block8520n213 block8733n213 block8520n213eq block8733n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8946n106 := eval% (catRows 13248 (row 23 24 24 P) 106 8946)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8946n106eq : catRows 13248 (row 23 24 24 P) 106 8946 = block8946n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9052n107 := eval% (catRows 13248 (row 23 24 24 P) 107 9052)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9052n107eq : catRows 13248 (row 23 24 24 P) 107 9052 = block9052n107 := by decide +kernel
def block8946n213 := block8946n106 + (block9052n107 <<< 1404288)
theorem block8946n213eq : catRows 13248 (row 23 24 24 P) 213 8946 = block8946n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 8946 block8946n106 block9052n107 block8946n106eq block9052n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9159n106 := eval% (catRows 13248 (row 23 24 24 P) 106 9159)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9159n106eq : catRows 13248 (row 23 24 24 P) 106 9159 = block9159n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9265n107 := eval% (catRows 13248 (row 23 24 24 P) 107 9265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9265n107eq : catRows 13248 (row 23 24 24 P) 107 9265 = block9265n107 := by decide +kernel
def block9159n213 := block9159n106 + (block9265n107 <<< 1404288)
theorem block9159n213eq : catRows 13248 (row 23 24 24 P) 213 9159 = block9159n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 9159 block9159n106 block9265n107 block9159n106eq block9265n107eq
def block8946n426 := block8946n213 + (block9159n213 <<< 2821824)
theorem block8946n426eq : catRows 13248 (row 23 24 24 P) 426 8946 = block8946n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 8946 block8946n213 block9159n213 block8946n213eq block9159n213eq
def block8520n852 := block8520n426 + (block8946n426 <<< 5643648)
theorem block8520n852eq : catRows 13248 (row 23 24 24 P) 852 8520 = block8520n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 8520 block8520n426 block8946n426 block8520n426eq block8946n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9372n106 := eval% (catRows 13248 (row 23 24 24 P) 106 9372)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9372n106eq : catRows 13248 (row 23 24 24 P) 106 9372 = block9372n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9478n107 := eval% (catRows 13248 (row 23 24 24 P) 107 9478)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9478n107eq : catRows 13248 (row 23 24 24 P) 107 9478 = block9478n107 := by decide +kernel
def block9372n213 := block9372n106 + (block9478n107 <<< 1404288)
theorem block9372n213eq : catRows 13248 (row 23 24 24 P) 213 9372 = block9372n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 9372 block9372n106 block9478n107 block9372n106eq block9478n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9585n106 := eval% (catRows 13248 (row 23 24 24 P) 106 9585)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9585n106eq : catRows 13248 (row 23 24 24 P) 106 9585 = block9585n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9691n107 := eval% (catRows 13248 (row 23 24 24 P) 107 9691)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9691n107eq : catRows 13248 (row 23 24 24 P) 107 9691 = block9691n107 := by decide +kernel
def block9585n213 := block9585n106 + (block9691n107 <<< 1404288)
theorem block9585n213eq : catRows 13248 (row 23 24 24 P) 213 9585 = block9585n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 9585 block9585n106 block9691n107 block9585n106eq block9691n107eq
def block9372n426 := block9372n213 + (block9585n213 <<< 2821824)
theorem block9372n426eq : catRows 13248 (row 23 24 24 P) 426 9372 = block9372n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 9372 block9372n213 block9585n213 block9372n213eq block9585n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9798n106 := eval% (catRows 13248 (row 23 24 24 P) 106 9798)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9798n106eq : catRows 13248 (row 23 24 24 P) 106 9798 = block9798n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9904n107 := eval% (catRows 13248 (row 23 24 24 P) 107 9904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9904n107eq : catRows 13248 (row 23 24 24 P) 107 9904 = block9904n107 := by decide +kernel
def block9798n213 := block9798n106 + (block9904n107 <<< 1404288)
theorem block9798n213eq : catRows 13248 (row 23 24 24 P) 213 9798 = block9798n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 9798 block9798n106 block9904n107 block9798n106eq block9904n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10011n106 := eval% (catRows 13248 (row 23 24 24 P) 106 10011)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10011n106eq : catRows 13248 (row 23 24 24 P) 106 10011 = block10011n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10117n107 := eval% (catRows 13248 (row 23 24 24 P) 107 10117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10117n107eq : catRows 13248 (row 23 24 24 P) 107 10117 = block10117n107 := by decide +kernel
def block10011n213 := block10011n106 + (block10117n107 <<< 1404288)
theorem block10011n213eq : catRows 13248 (row 23 24 24 P) 213 10011 = block10011n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 10011 block10011n106 block10117n107 block10011n106eq block10117n107eq
def block9798n426 := block9798n213 + (block10011n213 <<< 2821824)
theorem block9798n426eq : catRows 13248 (row 23 24 24 P) 426 9798 = block9798n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 9798 block9798n213 block10011n213 block9798n213eq block10011n213eq
def block9372n852 := block9372n426 + (block9798n426 <<< 5643648)
theorem block9372n852eq : catRows 13248 (row 23 24 24 P) 852 9372 = block9372n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 9372 block9372n426 block9798n426 block9372n426eq block9798n426eq
def block8520n1704 := block8520n852 + (block9372n852 <<< 11287296)
theorem block8520n1704eq : catRows 13248 (row 23 24 24 P) 1704 8520 = block8520n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 8520 block8520n852 block9372n852 block8520n852eq block9372n852eq
def block6816n3408 := block6816n1704 + (block8520n1704 <<< 22574592)
theorem block6816n3408eq : catRows 13248 (row 23 24 24 P) 3408 6816 = block6816n3408 :=
  PivotSteps.join 13248 (row 23 24 24 P) 1704 1704 6816 block6816n1704 block8520n1704 block6816n1704eq block8520n1704eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10224n106 := eval% (catRows 13248 (row 23 24 24 P) 106 10224)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10224n106eq : catRows 13248 (row 23 24 24 P) 106 10224 = block10224n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10330n107 := eval% (catRows 13248 (row 23 24 24 P) 107 10330)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10330n107eq : catRows 13248 (row 23 24 24 P) 107 10330 = block10330n107 := by decide +kernel
def block10224n213 := block10224n106 + (block10330n107 <<< 1404288)
theorem block10224n213eq : catRows 13248 (row 23 24 24 P) 213 10224 = block10224n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 10224 block10224n106 block10330n107 block10224n106eq block10330n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10437n106 := eval% (catRows 13248 (row 23 24 24 P) 106 10437)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10437n106eq : catRows 13248 (row 23 24 24 P) 106 10437 = block10437n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10543n107 := eval% (catRows 13248 (row 23 24 24 P) 107 10543)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10543n107eq : catRows 13248 (row 23 24 24 P) 107 10543 = block10543n107 := by decide +kernel
def block10437n213 := block10437n106 + (block10543n107 <<< 1404288)
theorem block10437n213eq : catRows 13248 (row 23 24 24 P) 213 10437 = block10437n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 10437 block10437n106 block10543n107 block10437n106eq block10543n107eq
def block10224n426 := block10224n213 + (block10437n213 <<< 2821824)
theorem block10224n426eq : catRows 13248 (row 23 24 24 P) 426 10224 = block10224n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 10224 block10224n213 block10437n213 block10224n213eq block10437n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10650n106 := eval% (catRows 13248 (row 23 24 24 P) 106 10650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10650n106eq : catRows 13248 (row 23 24 24 P) 106 10650 = block10650n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10756n107 := eval% (catRows 13248 (row 23 24 24 P) 107 10756)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10756n107eq : catRows 13248 (row 23 24 24 P) 107 10756 = block10756n107 := by decide +kernel
def block10650n213 := block10650n106 + (block10756n107 <<< 1404288)
theorem block10650n213eq : catRows 13248 (row 23 24 24 P) 213 10650 = block10650n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 10650 block10650n106 block10756n107 block10650n106eq block10756n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10863n106 := eval% (catRows 13248 (row 23 24 24 P) 106 10863)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10863n106eq : catRows 13248 (row 23 24 24 P) 106 10863 = block10863n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10969n107 := eval% (catRows 13248 (row 23 24 24 P) 107 10969)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10969n107eq : catRows 13248 (row 23 24 24 P) 107 10969 = block10969n107 := by decide +kernel
def block10863n213 := block10863n106 + (block10969n107 <<< 1404288)
theorem block10863n213eq : catRows 13248 (row 23 24 24 P) 213 10863 = block10863n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 10863 block10863n106 block10969n107 block10863n106eq block10969n107eq
def block10650n426 := block10650n213 + (block10863n213 <<< 2821824)
theorem block10650n426eq : catRows 13248 (row 23 24 24 P) 426 10650 = block10650n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 10650 block10650n213 block10863n213 block10650n213eq block10863n213eq
def block10224n852 := block10224n426 + (block10650n426 <<< 5643648)
theorem block10224n852eq : catRows 13248 (row 23 24 24 P) 852 10224 = block10224n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 10224 block10224n426 block10650n426 block10224n426eq block10650n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11076n106 := eval% (catRows 13248 (row 23 24 24 P) 106 11076)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11076n106eq : catRows 13248 (row 23 24 24 P) 106 11076 = block11076n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11182n107 := eval% (catRows 13248 (row 23 24 24 P) 107 11182)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11182n107eq : catRows 13248 (row 23 24 24 P) 107 11182 = block11182n107 := by decide +kernel
def block11076n213 := block11076n106 + (block11182n107 <<< 1404288)
theorem block11076n213eq : catRows 13248 (row 23 24 24 P) 213 11076 = block11076n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 11076 block11076n106 block11182n107 block11076n106eq block11182n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11289n106 := eval% (catRows 13248 (row 23 24 24 P) 106 11289)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11289n106eq : catRows 13248 (row 23 24 24 P) 106 11289 = block11289n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11395n107 := eval% (catRows 13248 (row 23 24 24 P) 107 11395)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11395n107eq : catRows 13248 (row 23 24 24 P) 107 11395 = block11395n107 := by decide +kernel
def block11289n213 := block11289n106 + (block11395n107 <<< 1404288)
theorem block11289n213eq : catRows 13248 (row 23 24 24 P) 213 11289 = block11289n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 11289 block11289n106 block11395n107 block11289n106eq block11395n107eq
def block11076n426 := block11076n213 + (block11289n213 <<< 2821824)
theorem block11076n426eq : catRows 13248 (row 23 24 24 P) 426 11076 = block11076n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 11076 block11076n213 block11289n213 block11076n213eq block11289n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11502n106 := eval% (catRows 13248 (row 23 24 24 P) 106 11502)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11502n106eq : catRows 13248 (row 23 24 24 P) 106 11502 = block11502n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11608n107 := eval% (catRows 13248 (row 23 24 24 P) 107 11608)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11608n107eq : catRows 13248 (row 23 24 24 P) 107 11608 = block11608n107 := by decide +kernel
def block11502n213 := block11502n106 + (block11608n107 <<< 1404288)
theorem block11502n213eq : catRows 13248 (row 23 24 24 P) 213 11502 = block11502n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 11502 block11502n106 block11608n107 block11502n106eq block11608n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11715n106 := eval% (catRows 13248 (row 23 24 24 P) 106 11715)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11715n106eq : catRows 13248 (row 23 24 24 P) 106 11715 = block11715n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11821n107 := eval% (catRows 13248 (row 23 24 24 P) 107 11821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11821n107eq : catRows 13248 (row 23 24 24 P) 107 11821 = block11821n107 := by decide +kernel
def block11715n213 := block11715n106 + (block11821n107 <<< 1404288)
theorem block11715n213eq : catRows 13248 (row 23 24 24 P) 213 11715 = block11715n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 11715 block11715n106 block11821n107 block11715n106eq block11821n107eq
def block11502n426 := block11502n213 + (block11715n213 <<< 2821824)
theorem block11502n426eq : catRows 13248 (row 23 24 24 P) 426 11502 = block11502n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 11502 block11502n213 block11715n213 block11502n213eq block11715n213eq
def block11076n852 := block11076n426 + (block11502n426 <<< 5643648)
theorem block11076n852eq : catRows 13248 (row 23 24 24 P) 852 11076 = block11076n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 11076 block11076n426 block11502n426 block11076n426eq block11502n426eq
def block10224n1704 := block10224n852 + (block11076n852 <<< 11287296)
theorem block10224n1704eq : catRows 13248 (row 23 24 24 P) 1704 10224 = block10224n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 10224 block10224n852 block11076n852 block10224n852eq block11076n852eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11928n106 := eval% (catRows 13248 (row 23 24 24 P) 106 11928)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11928n106eq : catRows 13248 (row 23 24 24 P) 106 11928 = block11928n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12034n107 := eval% (catRows 13248 (row 23 24 24 P) 107 12034)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12034n107eq : catRows 13248 (row 23 24 24 P) 107 12034 = block12034n107 := by decide +kernel
def block11928n213 := block11928n106 + (block12034n107 <<< 1404288)
theorem block11928n213eq : catRows 13248 (row 23 24 24 P) 213 11928 = block11928n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 11928 block11928n106 block12034n107 block11928n106eq block12034n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12141n106 := eval% (catRows 13248 (row 23 24 24 P) 106 12141)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12141n106eq : catRows 13248 (row 23 24 24 P) 106 12141 = block12141n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12247n107 := eval% (catRows 13248 (row 23 24 24 P) 107 12247)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12247n107eq : catRows 13248 (row 23 24 24 P) 107 12247 = block12247n107 := by decide +kernel
def block12141n213 := block12141n106 + (block12247n107 <<< 1404288)
theorem block12141n213eq : catRows 13248 (row 23 24 24 P) 213 12141 = block12141n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 12141 block12141n106 block12247n107 block12141n106eq block12247n107eq
def block11928n426 := block11928n213 + (block12141n213 <<< 2821824)
theorem block11928n426eq : catRows 13248 (row 23 24 24 P) 426 11928 = block11928n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 11928 block11928n213 block12141n213 block11928n213eq block12141n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12354n106 := eval% (catRows 13248 (row 23 24 24 P) 106 12354)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12354n106eq : catRows 13248 (row 23 24 24 P) 106 12354 = block12354n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12460n107 := eval% (catRows 13248 (row 23 24 24 P) 107 12460)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12460n107eq : catRows 13248 (row 23 24 24 P) 107 12460 = block12460n107 := by decide +kernel
def block12354n213 := block12354n106 + (block12460n107 <<< 1404288)
theorem block12354n213eq : catRows 13248 (row 23 24 24 P) 213 12354 = block12354n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 12354 block12354n106 block12460n107 block12354n106eq block12460n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12567n106 := eval% (catRows 13248 (row 23 24 24 P) 106 12567)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12567n106eq : catRows 13248 (row 23 24 24 P) 106 12567 = block12567n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12673n107 := eval% (catRows 13248 (row 23 24 24 P) 107 12673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12673n107eq : catRows 13248 (row 23 24 24 P) 107 12673 = block12673n107 := by decide +kernel
def block12567n213 := block12567n106 + (block12673n107 <<< 1404288)
theorem block12567n213eq : catRows 13248 (row 23 24 24 P) 213 12567 = block12567n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 12567 block12567n106 block12673n107 block12567n106eq block12673n107eq
def block12354n426 := block12354n213 + (block12567n213 <<< 2821824)
theorem block12354n426eq : catRows 13248 (row 23 24 24 P) 426 12354 = block12354n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 12354 block12354n213 block12567n213 block12354n213eq block12567n213eq
def block11928n852 := block11928n426 + (block12354n426 <<< 5643648)
theorem block11928n852eq : catRows 13248 (row 23 24 24 P) 852 11928 = block11928n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 11928 block11928n426 block12354n426 block11928n426eq block12354n426eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12780n106 := eval% (catRows 13248 (row 23 24 24 P) 106 12780)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12780n106eq : catRows 13248 (row 23 24 24 P) 106 12780 = block12780n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12886n107 := eval% (catRows 13248 (row 23 24 24 P) 107 12886)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12886n107eq : catRows 13248 (row 23 24 24 P) 107 12886 = block12886n107 := by decide +kernel
def block12780n213 := block12780n106 + (block12886n107 <<< 1404288)
theorem block12780n213eq : catRows 13248 (row 23 24 24 P) 213 12780 = block12780n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 12780 block12780n106 block12886n107 block12780n106eq block12886n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12993n106 := eval% (catRows 13248 (row 23 24 24 P) 106 12993)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12993n106eq : catRows 13248 (row 23 24 24 P) 106 12993 = block12993n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13099n107 := eval% (catRows 13248 (row 23 24 24 P) 107 13099)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13099n107eq : catRows 13248 (row 23 24 24 P) 107 13099 = block13099n107 := by decide +kernel
def block12993n213 := block12993n106 + (block13099n107 <<< 1404288)
theorem block12993n213eq : catRows 13248 (row 23 24 24 P) 213 12993 = block12993n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 12993 block12993n106 block13099n107 block12993n106eq block13099n107eq
def block12780n426 := block12780n213 + (block12993n213 <<< 2821824)
theorem block12780n426eq : catRows 13248 (row 23 24 24 P) 426 12780 = block12780n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 12780 block12780n213 block12993n213 block12780n213eq block12993n213eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13206n106 := eval% (catRows 13248 (row 23 24 24 P) 106 13206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13206n106eq : catRows 13248 (row 23 24 24 P) 106 13206 = block13206n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13312n107 := eval% (catRows 13248 (row 23 24 24 P) 107 13312)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13312n107eq : catRows 13248 (row 23 24 24 P) 107 13312 = block13312n107 := by decide +kernel
def block13206n213 := block13206n106 + (block13312n107 <<< 1404288)
theorem block13206n213eq : catRows 13248 (row 23 24 24 P) 213 13206 = block13206n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 13206 block13206n106 block13312n107 block13206n106eq block13312n107eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13419n106 := eval% (catRows 13248 (row 23 24 24 P) 106 13419)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13419n106eq : catRows 13248 (row 23 24 24 P) 106 13419 = block13419n106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13525n107 := eval% (catRows 13248 (row 23 24 24 P) 107 13525)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13525n107eq : catRows 13248 (row 23 24 24 P) 107 13525 = block13525n107 := by decide +kernel
def block13419n213 := block13419n106 + (block13525n107 <<< 1404288)
theorem block13419n213eq : catRows 13248 (row 23 24 24 P) 213 13419 = block13419n213 :=
  PivotSteps.join 13248 (row 23 24 24 P) 106 107 13419 block13419n106 block13525n107 block13419n106eq block13525n107eq
def block13206n426 := block13206n213 + (block13419n213 <<< 2821824)
theorem block13206n426eq : catRows 13248 (row 23 24 24 P) 426 13206 = block13206n426 :=
  PivotSteps.join 13248 (row 23 24 24 P) 213 213 13206 block13206n213 block13419n213 block13206n213eq block13419n213eq
def block12780n852 := block12780n426 + (block13206n426 <<< 5643648)
theorem block12780n852eq : catRows 13248 (row 23 24 24 P) 852 12780 = block12780n852 :=
  PivotSteps.join 13248 (row 23 24 24 P) 426 426 12780 block12780n426 block13206n426 block12780n426eq block13206n426eq
def block11928n1704 := block11928n852 + (block12780n852 <<< 11287296)
theorem block11928n1704eq : catRows 13248 (row 23 24 24 P) 1704 11928 = block11928n1704 :=
  PivotSteps.join 13248 (row 23 24 24 P) 852 852 11928 block11928n852 block12780n852 block11928n852eq block12780n852eq
def block10224n3408 := block10224n1704 + (block11928n1704 <<< 22574592)
theorem block10224n3408eq : catRows 13248 (row 23 24 24 P) 3408 10224 = block10224n3408 :=
  PivotSteps.join 13248 (row 23 24 24 P) 1704 1704 10224 block10224n1704 block11928n1704 block10224n1704eq block11928n1704eq
def block6816n6816 := block6816n3408 + (block10224n3408 <<< 45149184)
theorem block6816n6816eq : catRows 13248 (row 23 24 24 P) 6816 6816 = block6816n6816 :=
  PivotSteps.join 13248 (row 23 24 24 P) 3408 3408 6816 block6816n3408 block10224n3408 block6816n3408eq block10224n3408eq
def block0n13632 := block0n6816 + (block6816n6816 <<< 90298368)
theorem block0n13632eq : catRows 13248 (row 23 24 24 P) 13632 0 = block0n13632 :=
  PivotSteps.join 13248 (row 23 24 24 P) 6816 6816 0 block0n6816 block6816n6816 block0n6816eq block6816n6816eq
def initialWord := block0n13632
theorem initialEq : catRows 13248 (row 23 24 24 P) 13632 0 = initialWord := block0n13632eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 13248 mask 16 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 13248 mask 16 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 13248 mask 16 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 13248 mask 16 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 13248 mask 16 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 13248 mask 16 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 13248 mask 16 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 13248 mask 16 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 13248 mask 16 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 13248 mask 16 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 13248 mask 16 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 13248 mask 16 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 13248 mask 16 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 13248 mask 16 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 13248 mask 16 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 13248 mask 16 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 13248 mask 16 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 13248 mask 16 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 13248 mask 16 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 13248 mask 16 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 13248 mask 16 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 13248 mask 16 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 13248 mask 16 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 13248 mask 16 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 13248 mask 16 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 13248 mask 16 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 13248 mask 16 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 13248 mask 16 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 13248 mask 16 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 13248 mask 16 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 13248 mask 16 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 13248 mask 16 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 13248 mask 16 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 13248 mask 16 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 13248 mask 16 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 13248 mask 16 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 13248 mask 16 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 13248 mask 16 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 13248 mask 16 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 13248 mask 16 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 13248 mask 16 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 13248 mask 16 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 13248 mask 16 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 13248 mask 16 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 13248 mask 16 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 13248 mask 16 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 13248 mask 16 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 13248 mask 16 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 13248 mask 17 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 13248 mask 17 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 13248 mask 17 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 13248 mask 17 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 13248 mask 17 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 13248 mask 17 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 13248 mask 17 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 13248 mask 17 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 13248 mask 17 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 13248 mask 17 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 13248 mask 17 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 13248 mask 17 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 13248 mask 17 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 13248 mask 17 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 13248 mask 17 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 13248 mask 17 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 13248 mask 17 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 13248 mask 17 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 13248 mask 17 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 13248 mask 17 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 13248 mask 17 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 13248 mask 17 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 13248 mask 17 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 13248 mask 17 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 13248 mask 17 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 13248 mask 17 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 13248 mask 17 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 13248 mask 17 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 13248 mask 17 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 13248 mask 17 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 13248 mask 17 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 13248 mask 17 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 13248 mask 17 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 13248 mask 17 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 13248 mask 17 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 13248 mask 17 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 13248 mask 17 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 13248 mask 17 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 13248 mask 17 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 13248 mask 17 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 13248 mask 17 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 13248 mask 17 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 13248 mask 17 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 13248 mask 17 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 13248 mask 17 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 13248 mask 17 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 13248 mask 17 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 13248 mask 17 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 13248 mask 17 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 13248 mask 17 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 13248 mask 17 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 13248 mask 17 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 13248 mask 17 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 13248 mask 17 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 13248 mask 17 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 13248 mask 17 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 13248 mask 17 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 13248 mask 17 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 13248 mask 17 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 13248 mask 17 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 13248 mask 17 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 13248 mask 17 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 13248 mask 17 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 13248 mask 17 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 13248 mask 17 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 13248 mask 17 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 13248 mask 17 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 13248 mask 17 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 13248 mask 17 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 13248 mask 17 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 13248 mask 17 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 13248 mask 17 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 13248 mask 17 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 13248 mask 17 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 13248 mask 17 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 13248 mask 17 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 13248 mask 17 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 13248 mask 17 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 13248 mask 17 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 13248 mask 17 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 13248 mask 17 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 13248 mask 17 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 13248 mask 17 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 13248 mask 17 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 13248 mask 17 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 13248 mask 17 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 13248 mask 17 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 13248 mask 17 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 13248 mask 18 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 13248 mask 18 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 13248 mask 18 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 13248 mask 18 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 13248 mask 18 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 13248 mask 18 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 13248 mask 18 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 13248 mask 18 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 13248 mask 18 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 13248 mask 18 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 13248 mask 18 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 13248 mask 18 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 13248 mask 18 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 13248 mask 18 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 13248 mask 18 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 13248 mask 18 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 13248 mask 18 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 13248 mask 18 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 13248 mask 18 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 13248 mask 18 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 13248 mask 18 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 13248 mask 18 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 13248 mask 18 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 13248 mask 18 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 13248 mask 18 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 13248 mask 18 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 13248 mask 18 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 13248 mask 18 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 13248 mask 18 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 13248 mask 18 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 13248 mask 18 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 13248 mask 18 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 13248 mask 18 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 13248 mask 18 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 13248 mask 18 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 13248 mask 18 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 13248 mask 18 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 13248 mask 18 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 13248 mask 18 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 13248 mask 18 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 13248 mask 18 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 13248 mask 18 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 13248 mask 18 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 13248 mask 18 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 13248 mask 18 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 13248 mask 18 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 13248 mask 18 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 13248 mask 18 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 13248 mask 18 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 13248 mask 18 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 13248 mask 18 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 13248 mask 18 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 13248 mask 18 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 13248 mask 18 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 13248 mask 18 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 13248 mask 18 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 13248 mask 18 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 13248 mask 18 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 13248 mask 18 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 13248 mask 18 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 13248 mask 18 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 13248 mask 18 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 13248 mask 18 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 13248 mask 18 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 13248 mask 18 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 13248 mask 18 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 13248 mask 18 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 13248 mask 18 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 13248 mask 18 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 13248 mask 18 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 13248 mask 18 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 13248 mask 18 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 13248 mask 19 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 13248 mask 19 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 13248 mask 19 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 13248 mask 19 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 13248 mask 19 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 13248 mask 19 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 13248 mask 19 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 13248 mask 19 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 13248 mask 19 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 13248 mask 19 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 13248 mask 19 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 13248 mask 19 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 13248 mask 19 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 13248 mask 19 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 13248 mask 19 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 13248 mask 19 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 13248 mask 19 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 13248 mask 19 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 13248 mask 19 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 13248 mask 19 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 13248 mask 19 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 13248 mask 19 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 13248 mask 19 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 13248 mask 19 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 13248 mask 19 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 13248 mask 19 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 13248 mask 19 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 13248 mask 19 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 13248 mask 19 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 13248 mask 19 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 13248 mask 19 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 13248 mask 19 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 13248 mask 19 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 13248 mask 19 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 13248 mask 19 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 13248 mask 19 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 13248 mask 19 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 13248 mask 19 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 13248 mask 19 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 13248 mask 19 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 13248 mask 19 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 13248 mask 19 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 13248 mask 19 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 13248 mask 19 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 13248 mask 19 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 13248 mask 19 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 13248 mask 19 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 13248 mask 19 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 13248 mask 19 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 13248 mask 19 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 13248 mask 19 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 13248 mask 19 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 13248 mask 19 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 13248 mask 19 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 13248 mask 19 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 13248 mask 19 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 13248 mask 19 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 13248 mask 19 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 13248 mask 19 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 13248 mask 19 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 13248 mask 19 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 13248 mask 19 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 13248 mask 19 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 13248 mask 19 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 13248 mask 20 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 13248 mask 20 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 13248 mask 20 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 13248 mask 20 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 13248 mask 20 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 13248 mask 20 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 13248 mask 20 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 13248 mask 20 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 13248 mask 20 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 13248 mask 20 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 13248 mask 20 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 13248 mask 20 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 13248 mask 20 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 13248 mask 20 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 13248 mask 20 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 13248 mask 20 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 13248 mask 20 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 13248 mask 20 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 13248 mask 20 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 13248 mask 20 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 13248 mask 20 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 13248 mask 20 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 13248 mask 20 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 13248 mask 20 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 13248 mask 20 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 13248 mask 20 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 13248 mask 20 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 13248 mask 20 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 13248 mask 20 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 13248 mask 20 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 13248 mask 20 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 13248 mask 20 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 13248 mask 20 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 13248 mask 20 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 13248 mask 20 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 13248 mask 20 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 13248 mask 20 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 13248 mask 20 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 13248 mask 20 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 13248 mask 20 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 13248 mask 20 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 13248 mask 20 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 13248 mask 20 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 13248 mask 20 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 13248 mask 20 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 13248 mask 20 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 13248 mask 20 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 13248 mask 20 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 13248 mask 20 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 13248 mask 20 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 13248 mask 20 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 13248 mask 20 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 13248 mask 21 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 13248 mask 21 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 13248 mask 21 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 13248 mask 21 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 13248 mask 21 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 13248 mask 21 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 13248 mask 21 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 13248 mask 21 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 13248 mask 21 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 13248 mask 21 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 13248 mask 21 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 13248 mask 21 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 13248 mask 21 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 13248 mask 21 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 13248 mask 21 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 13248 mask 21 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 13248 mask 21 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 13248 mask 21 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 13248 mask 21 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 13248 mask 21 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 13248 mask 21 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 13248 mask 21 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 13248 mask 21 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 13248 mask 21 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 13248 mask 21 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 13248 mask 21 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 13248 mask 21 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 13248 mask 21 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 13248 mask 21 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 13248 mask 21 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 13248 mask 21 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 13248 mask 21 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 13248 mask 21 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 13248 mask 21 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 13248 mask 21 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 13248 mask 21 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 13248 mask 21 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 13248 mask 21 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 13248 mask 21 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 13248 mask 21 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 13248 mask 21 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 13248 mask 21 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 13248 mask 21 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 13248 mask 21 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 13248 mask 21 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 13248 mask 21 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 13248 mask 21 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 13248 mask 21 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 13248 mask 22 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 13248 mask 22 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 13248 mask 22 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 13248 mask 22 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 13248 mask 22 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 13248 mask 22 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 13248 mask 22 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 13248 mask 22 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 13248 mask 22 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 13248 mask 22 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 13248 mask 22 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 13248 mask 22 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 13248 mask 22 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 13248 mask 22 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 13248 mask 22 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 13248 mask 22 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 13248 mask 22 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 13248 mask 22 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 13248 mask 22 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 13248 mask 22 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 13248 mask 22 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 13248 mask 22 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 13248 mask 22 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 13248 mask 22 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 13248 mask 22 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 13248 mask 22 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 13248 mask 22 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 13248 mask 22 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 13248 mask 22 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 13248 mask 22 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 13248 mask 22 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 13248 mask 22 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 13248 mask 22 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 13248 mask 22 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 13248 mask 22 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 13248 mask 22 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 13248 mask 22 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 13248 mask 22 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 13248 mask 22 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 13248 mask 22 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 13248 mask 23 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 13248 mask 23 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 13248 mask 23 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 13248 mask 23 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 13248 mask 23 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 13248 mask 23 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 13248 mask 23 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 13248 mask 23 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 13248 mask 23 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 13248 mask 23 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 13248 mask 23 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 13248 mask 23 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 13248 mask 23 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 13248 mask 23 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 13248 mask 23 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 13248 mask 23 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 13248 mask 23 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 13248 mask 23 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 13248 mask 23 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 13248 mask 23 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 13248 mask 23 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 13248 mask 23 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 13248 mask 23 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 13248 mask 23 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 13248 mask 23 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 13248 mask 23 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 13248 mask 23 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 13248 mask 23 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 13248 mask 23 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 13248 mask 23 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 13248 mask 23 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 13248 mask 23 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 13248 mask 23 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 13248 mask 23 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 13248 mask 23 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 13248 mask 23 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 13248 mask 24 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 13248 mask 24 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 13248 mask 24 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 13248 mask 24 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 13248 mask 24 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 13248 mask 24 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 13248 mask 24 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 13248 mask 24 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 13248 mask 24 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 13248 mask 24 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 13248 mask 24 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 13248 mask 24 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 13248 mask 24 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 13248 mask 24 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 13248 mask 24 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 13248 mask 24 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 13248 mask 24 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 13248 mask 24 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 13248 mask 24 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 13248 mask 24 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 13248 mask 24 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 13248 mask 24 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 13248 mask 24 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 13248 mask 24 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 13248 mask 24 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 13248 mask 24 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 13248 mask 24 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 13248 mask 24 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 13248 mask 24 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 13248 mask 24 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 13248 mask 25 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 13248 mask 25 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 13248 mask 25 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 13248 mask 25 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 13248 mask 25 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 13248 mask 25 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 13248 mask 25 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 13248 mask 25 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 13248 mask 25 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 13248 mask 25 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 13248 mask 25 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 13248 mask 25 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 13248 mask 25 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 13248 mask 25 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 13248 mask 25 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 13248 mask 25 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 13248 mask 25 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 13248 mask 25 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 13248 mask 25 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 13248 mask 25 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 13248 mask 25 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 13248 mask 25 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 13248 mask 25 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 13248 mask 25 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 13248 mask 25 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 13248 mask 25 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 13248 mask 25 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 13248 mask 25 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 13248 mask 26 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 13248 mask 26 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 13248 mask 26 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 13248 mask 26 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 13248 mask 26 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 13248 mask 26 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 13248 mask 26 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 13248 mask 26 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 13248 mask 26 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 13248 mask 26 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 13248 mask 26 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 13248 mask 26 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 13248 mask 26 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 13248 mask 26 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 13248 mask 26 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 13248 mask 26 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 13248 mask 26 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 13248 mask 26 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 13248 mask 26 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 13248 mask 26 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 13248 mask 26 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 13248 mask 26 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 13248 mask 26 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 13248 mask 26 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 13248 mask 26 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 13248 mask 26 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 13248 mask 27 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 13248 mask 27 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 13248 mask 27 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 13248 mask 27 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 13248 mask 27 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 13248 mask 27 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 13248 mask 27 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 13248 mask 27 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 13248 mask 27 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 13248 mask 27 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 13248 mask 27 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 13248 mask 27 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 13248 mask 27 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 13248 mask 27 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 13248 mask 27 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 13248 mask 27 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 13248 mask 27 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 13248 mask 27 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 13248 mask 27 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 13248 mask 27 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 13248 mask 27 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 13248 mask 27 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 13248 mask 28 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 13248 mask 28 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 13248 mask 28 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 13248 mask 28 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 13248 mask 28 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 13248 mask 28 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 13248 mask 28 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 13248 mask 28 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 13248 mask 28 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 13248 mask 28 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 13248 mask 28 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 13248 mask 28 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 13248 mask 28 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 13248 mask 28 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 13248 mask 28 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 13248 mask 28 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 13248 mask 28 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 13248 mask 28 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 13248 mask 28 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 13248 mask 28 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 13248 mask 29 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 13248 mask 29 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 13248 mask 29 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 13248 mask 29 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 13248 mask 29 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 13248 mask 29 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 13248 mask 29 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 13248 mask 29 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 13248 mask 29 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 13248 mask 29 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 13248 mask 29 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 13248 mask 29 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 13248 mask 29 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 13248 mask 29 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 13248 mask 29 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 13248 mask 29 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 13248 mask 29 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 13248 mask 29 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 13248 mask 30 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 13248 mask 30 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 13248 mask 30 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 13248 mask 30 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 13248 mask 30 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 13248 mask 30 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 13248 mask 30 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 13248 mask 30 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 13248 mask 30 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 13248 mask 30 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 13248 mask 30 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 13248 mask 30 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 13248 mask 30 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 13248 mask 30 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 13248 mask 30 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 13248 mask 30 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 13248 mask 31 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 13248 mask 31 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 13248 mask 31 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 13248 mask 31 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 13248 mask 31 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 13248 mask 31 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 13248 mask 31 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 13248 mask 31 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 13248 mask 31 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 13248 mask 31 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 13248 mask 31 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 13248 mask 31 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 13248 mask 31 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 13248 mask 31 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 13248 mask 32 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 13248 mask 32 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 13248 mask 32 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 13248 mask 32 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 13248 mask 32 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 13248 mask 32 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 13248 mask 32 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 13248 mask 32 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 13248 mask 32 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 13248 mask 32 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 13248 mask 32 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 13248 mask 32 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 13248 mask 32 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 13248 mask 32 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 13248 mask 33 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 13248 mask 33 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 13248 mask 33 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 13248 mask 33 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 13248 mask 33 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 13248 mask 33 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 13248 mask 33 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 13248 mask 33 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 13248 mask 33 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 13248 mask 33 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 13248 mask 33 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 13248 mask 33 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 13248 mask 34 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 13248 mask 34 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 13248 mask 34 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 13248 mask 34 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 13248 mask 34 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 13248 mask 34 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 13248 mask 34 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 13248 mask 34 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 13248 mask 34 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 13248 mask 34 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 13248 mask 35 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 13248 mask 35 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 13248 mask 35 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 13248 mask 35 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 13248 mask 35 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 13248 mask 35 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 13248 mask 35 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 13248 mask 35 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 13248 mask 35 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 13248 mask 35 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 13248 mask 36 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 13248 mask 36 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 13248 mask 36 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 13248 mask 36 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 13248 mask 36 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 13248 mask 36 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 13248 mask 36 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 13248 mask 36 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 13248 mask 36 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 13248 mask 36 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 13248 mask 37 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 13248 mask 37 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 13248 mask 37 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 13248 mask 37 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 13248 mask 37 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 13248 mask 37 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 13248 mask 37 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 13248 mask 37 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 13248 mask 37 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 13248 mask 37 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 13248 mask 38 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 13248 mask 38 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 13248 mask 38 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 13248 mask 38 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 13248 mask 38 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 13248 mask 38 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 13248 mask 38 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 13248 mask 38 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 13248 mask 39 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 13248 mask 39 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 13248 mask 39 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 13248 mask 39 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 13248 mask 39 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 13248 mask 39 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 13248 mask 40 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 13248 mask 40 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 13248 mask 40 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 13248 mask 40 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 13248 mask 40 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 13248 mask 40 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 13248 mask 40 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 13248 mask 40 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 13248 mask 41 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 13248 mask 41 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 13248 mask 41 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 13248 mask 41 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 13248 mask 41 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 13248 mask 41 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 13248 mask 42 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 13248 mask 42 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 13248 mask 42 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 13248 mask 42 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 13248 mask 42 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 13248 mask 42 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 13248 mask 43 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 13248 mask 43 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 13248 mask 43 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 13248 mask 43 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 13248 mask 43 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 13248 mask 43 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 13248 mask 44 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 13248 mask 44 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 13248 mask 44 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 13248 mask 44 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 13248 mask 45 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 13248 mask 45 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 13248 mask 45 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 13248 mask 45 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 13248 mask 45 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 13248 mask 45 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 13248 mask 46 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 13248 mask 46 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 13248 mask 46 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 13248 mask 46 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 13248 mask 47 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 13248 mask 47 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 13248 mask 47 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 13248 mask 47 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 13248 mask 48 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 13248 mask 48 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 13248 mask 48 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 13248 mask 48 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 13248 mask 49 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 13248 mask 49 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 13248 mask 49 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 13248 mask 49 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 13248 mask 50 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 13248 mask 50 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 13248 mask 50 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 13248 mask 50 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 13248 mask 51 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 13248 mask 51 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 13248 mask 52 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 13248 mask 52 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 13248 mask 52 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 13248 mask 52 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 13248 mask 53 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 13248 mask 53 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 13248 mask 53 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 13248 mask 53 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 13248 mask 54 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 13248 mask 54 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 13248 mask 55 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 13248 mask 55 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 13248 mask 56 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 13248 mask 56 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 13248 mask 56 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 13248 mask 56 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 13248 mask 57 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 13248 mask 57 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 13248 mask 58 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 13248 mask 58 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 13248 mask 59 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 13248 mask 59 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 13248 mask 60 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 13248 mask 60 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 13248 mask 61 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 13248 mask 61 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 13248 mask 62 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 13248 mask 62 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 13248 mask 63 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 13248 mask 63 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 13248 mask 64 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 13248 mask 64 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 13248 mask 65 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 13248 mask 65 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 13248 mask 67 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 13248 mask 67 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 13248 mask 68 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 13248 mask 68 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 13248 mask 70 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 13248 mask 70 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 13248 mask 71 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 13248 mask 71 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 13248 mask 73 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 13248 mask 73 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 13248 mask 75 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 13248 mask 75 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 13248 mask 76 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 13248 mask 76 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 13248 mask 79 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 13248 mask 79 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 13248 mask 81 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 13248 mask 81 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 13248 mask 83 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 13248 mask 83 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 13248 mask 86 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 13248 mask 86 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 13248 mask 89 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 13248 mask 89 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 13248 mask 92 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 13248 mask 92 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 13248 mask 96 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 13248 mask 96 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 13248 mask 100 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 13248 mask 100 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 13248 mask 105 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 13248 mask 105 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 13248 mask 110 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 13248 mask 110 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 13248 mask 116 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 13248 mask 116 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 13248 mask 124 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 13248 mask 124 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 13248 mask 133 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 13248 mask 133 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 13248 mask 144 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 13248 mask 144 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 13248 mask 159 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 13248 mask 159 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 13248 mask 179 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 13248 mask 179 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 13248 mask 209 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 13248 mask 209 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 13248 mask 260 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 13248 mask 260 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 13248 mask 372 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 13248 mask 372 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 13248 mask 231 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 13248 mask 231 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 13248 mask 1 z424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 23 24 24 192 P 13631 ops=true :=
  PivotSteps.verify_of_pass 23 24 24 192 P 13631 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 13248 mask 16 13615 z0 z1 step0 (PivotSteps.append 13248 mask 16 13599 z1 z2 step1 (PivotSteps.append 13248 mask 16 13583 z2 z3 step2 (PivotSteps.append 13248 mask 16 13567 z3 z4 step3 (PivotSteps.append 13248 mask 16 13551 z4 z5 step4 (PivotSteps.append 13248 mask 16 13535 z5 z6 step5 (PivotSteps.append 13248 mask 16 13519 z6 z7 step6 (PivotSteps.append 13248 mask 16 13503 z7 z8 step7 (PivotSteps.append 13248 mask 16 13487 z8 z9 step8 (PivotSteps.append 13248 mask 16 13471 z9 z10 step9 (PivotSteps.append 13248 mask 16 13455 z10 z11 step10 (PivotSteps.append 13248 mask 16 13439 z11 z12 step11 (PivotSteps.append 13248 mask 16 13423 z12 z13 step12 (PivotSteps.append 13248 mask 16 13407 z13 z14 step13 (PivotSteps.append 13248 mask 16 13391 z14 z15 step14 (PivotSteps.append 13248 mask 16 13375 z15 z16 step15 (PivotSteps.append 13248 mask 16 13359 z16 z17 step16 (PivotSteps.append 13248 mask 16 13343 z17 z18 step17 (PivotSteps.append 13248 mask 16 13327 z18 z19 step18 (PivotSteps.append 13248 mask 16 13311 z19 z20 step19 (PivotSteps.append 13248 mask 16 13295 z20 z21 step20 (PivotSteps.append 13248 mask 16 13279 z21 z22 step21 (PivotSteps.append 13248 mask 16 13263 z22 z23 step22 (PivotSteps.append 13248 mask 16 13247 z23 z24 step23 (PivotSteps.append 13248 mask 17 13230 z24 z25 step24 (PivotSteps.append 13248 mask 17 13213 z25 z26 step25 (PivotSteps.append 13248 mask 17 13196 z26 z27 step26 (PivotSteps.append 13248 mask 17 13179 z27 z28 step27 (PivotSteps.append 13248 mask 17 13162 z28 z29 step28 (PivotSteps.append 13248 mask 17 13145 z29 z30 step29 (PivotSteps.append 13248 mask 17 13128 z30 z31 step30 (PivotSteps.append 13248 mask 17 13111 z31 z32 step31 (PivotSteps.append 13248 mask 17 13094 z32 z33 step32 (PivotSteps.append 13248 mask 17 13077 z33 z34 step33 (PivotSteps.append 13248 mask 17 13060 z34 z35 step34 (PivotSteps.append 13248 mask 17 13043 z35 z36 step35 (PivotSteps.append 13248 mask 17 13026 z36 z37 step36 (PivotSteps.append 13248 mask 17 13009 z37 z38 step37 (PivotSteps.append 13248 mask 17 12992 z38 z39 step38 (PivotSteps.append 13248 mask 17 12975 z39 z40 step39 (PivotSteps.append 13248 mask 17 12958 z40 z41 step40 (PivotSteps.append 13248 mask 17 12941 z41 z42 step41 (PivotSteps.append 13248 mask 17 12924 z42 z43 step42 (PivotSteps.append 13248 mask 17 12907 z43 z44 step43 (PivotSteps.append 13248 mask 17 12890 z44 z45 step44 (PivotSteps.append 13248 mask 17 12873 z45 z46 step45 (PivotSteps.append 13248 mask 17 12856 z46 z47 step46 (PivotSteps.append 13248 mask 17 12839 z47 z48 step47 (PivotSteps.append 13248 mask 17 12822 z48 z49 step48 (PivotSteps.append 13248 mask 17 12805 z49 z50 step49 (PivotSteps.append 13248 mask 17 12788 z50 z51 step50 (PivotSteps.append 13248 mask 17 12771 z51 z52 step51 (PivotSteps.append 13248 mask 17 12754 z52 z53 step52 (PivotSteps.append 13248 mask 17 12737 z53 z54 step53 (PivotSteps.append 13248 mask 17 12720 z54 z55 step54 (PivotSteps.append 13248 mask 17 12703 z55 z56 step55 (PivotSteps.append 13248 mask 17 12686 z56 z57 step56 (PivotSteps.append 13248 mask 17 12669 z57 z58 step57 (PivotSteps.append 13248 mask 17 12652 z58 z59 step58 (PivotSteps.append 13248 mask 17 12635 z59 z60 step59 (PivotSteps.append 13248 mask 17 12618 z60 z61 step60 (PivotSteps.append 13248 mask 17 12601 z61 z62 step61 (PivotSteps.append 13248 mask 17 12584 z62 z63 step62 (PivotSteps.append 13248 mask 17 12567 z63 z64 step63 (PivotSteps.append 13248 mask 17 12550 z64 z65 step64 (PivotSteps.append 13248 mask 17 12533 z65 z66 step65 (PivotSteps.append 13248 mask 17 12516 z66 z67 step66 (PivotSteps.append 13248 mask 17 12499 z67 z68 step67 (PivotSteps.append 13248 mask 18 12481 z68 z69 step68 (PivotSteps.append 13248 mask 18 12463 z69 z70 step69 (PivotSteps.append 13248 mask 18 12445 z70 z71 step70 (PivotSteps.append 13248 mask 18 12427 z71 z72 step71 (PivotSteps.append 13248 mask 18 12409 z72 z73 step72 (PivotSteps.append 13248 mask 18 12391 z73 z74 step73 (PivotSteps.append 13248 mask 18 12373 z74 z75 step74 (PivotSteps.append 13248 mask 18 12355 z75 z76 step75 (PivotSteps.append 13248 mask 18 12337 z76 z77 step76 (PivotSteps.append 13248 mask 18 12319 z77 z78 step77 (PivotSteps.append 13248 mask 18 12301 z78 z79 step78 (PivotSteps.append 13248 mask 18 12283 z79 z80 step79 (PivotSteps.append 13248 mask 18 12265 z80 z81 step80 (PivotSteps.append 13248 mask 18 12247 z81 z82 step81 (PivotSteps.append 13248 mask 18 12229 z82 z83 step82 (PivotSteps.append 13248 mask 18 12211 z83 z84 step83 (PivotSteps.append 13248 mask 18 12193 z84 z85 step84 (PivotSteps.append 13248 mask 18 12175 z85 z86 step85 (PivotSteps.append 13248 mask 18 12157 z86 z87 step86 (PivotSteps.append 13248 mask 18 12139 z87 z88 step87 (PivotSteps.append 13248 mask 18 12121 z88 z89 step88 (PivotSteps.append 13248 mask 18 12103 z89 z90 step89 (PivotSteps.append 13248 mask 18 12085 z90 z91 step90 (PivotSteps.append 13248 mask 18 12067 z91 z92 step91 (PivotSteps.append 13248 mask 18 12049 z92 z93 step92 (PivotSteps.append 13248 mask 18 12031 z93 z94 step93 (PivotSteps.append 13248 mask 18 12013 z94 z95 step94 (PivotSteps.append 13248 mask 18 11995 z95 z96 step95 (PivotSteps.append 13248 mask 18 11977 z96 z97 step96 (PivotSteps.append 13248 mask 18 11959 z97 z98 step97 (PivotSteps.append 13248 mask 18 11941 z98 z99 step98 (PivotSteps.append 13248 mask 18 11923 z99 z100 step99 (PivotSteps.append 13248 mask 18 11905 z100 z101 step100 (PivotSteps.append 13248 mask 18 11887 z101 z102 step101 (PivotSteps.append 13248 mask 18 11869 z102 z103 step102 (PivotSteps.append 13248 mask 18 11851 z103 z104 step103 (PivotSteps.append 13248 mask 19 11832 z104 z105 step104 (PivotSteps.append 13248 mask 19 11813 z105 z106 step105 (PivotSteps.append 13248 mask 19 11794 z106 z107 step106 (PivotSteps.append 13248 mask 19 11775 z107 z108 step107 (PivotSteps.append 13248 mask 19 11756 z108 z109 step108 (PivotSteps.append 13248 mask 19 11737 z109 z110 step109 (PivotSteps.append 13248 mask 19 11718 z110 z111 step110 (PivotSteps.append 13248 mask 19 11699 z111 z112 step111 (PivotSteps.append 13248 mask 19 11680 z112 z113 step112 (PivotSteps.append 13248 mask 19 11661 z113 z114 step113 (PivotSteps.append 13248 mask 19 11642 z114 z115 step114 (PivotSteps.append 13248 mask 19 11623 z115 z116 step115 (PivotSteps.append 13248 mask 19 11604 z116 z117 step116 (PivotSteps.append 13248 mask 19 11585 z117 z118 step117 (PivotSteps.append 13248 mask 19 11566 z118 z119 step118 (PivotSteps.append 13248 mask 19 11547 z119 z120 step119 (PivotSteps.append 13248 mask 19 11528 z120 z121 step120 (PivotSteps.append 13248 mask 19 11509 z121 z122 step121 (PivotSteps.append 13248 mask 19 11490 z122 z123 step122 (PivotSteps.append 13248 mask 19 11471 z123 z124 step123 (PivotSteps.append 13248 mask 19 11452 z124 z125 step124 (PivotSteps.append 13248 mask 19 11433 z125 z126 step125 (PivotSteps.append 13248 mask 19 11414 z126 z127 step126 (PivotSteps.append 13248 mask 19 11395 z127 z128 step127 (PivotSteps.append 13248 mask 19 11376 z128 z129 step128 (PivotSteps.append 13248 mask 19 11357 z129 z130 step129 (PivotSteps.append 13248 mask 19 11338 z130 z131 step130 (PivotSteps.append 13248 mask 19 11319 z131 z132 step131 (PivotSteps.append 13248 mask 19 11300 z132 z133 step132 (PivotSteps.append 13248 mask 19 11281 z133 z134 step133 (PivotSteps.append 13248 mask 19 11262 z134 z135 step134 (PivotSteps.append 13248 mask 19 11243 z135 z136 step135 (PivotSteps.append 13248 mask 20 11223 z136 z137 step136 (PivotSteps.append 13248 mask 20 11203 z137 z138 step137 (PivotSteps.append 13248 mask 20 11183 z138 z139 step138 (PivotSteps.append 13248 mask 20 11163 z139 z140 step139 (PivotSteps.append 13248 mask 20 11143 z140 z141 step140 (PivotSteps.append 13248 mask 20 11123 z141 z142 step141 (PivotSteps.append 13248 mask 20 11103 z142 z143 step142 (PivotSteps.append 13248 mask 20 11083 z143 z144 step143 (PivotSteps.append 13248 mask 20 11063 z144 z145 step144 (PivotSteps.append 13248 mask 20 11043 z145 z146 step145 (PivotSteps.append 13248 mask 20 11023 z146 z147 step146 (PivotSteps.append 13248 mask 20 11003 z147 z148 step147 (PivotSteps.append 13248 mask 20 10983 z148 z149 step148 (PivotSteps.append 13248 mask 20 10963 z149 z150 step149 (PivotSteps.append 13248 mask 20 10943 z150 z151 step150 (PivotSteps.append 13248 mask 20 10923 z151 z152 step151 (PivotSteps.append 13248 mask 20 10903 z152 z153 step152 (PivotSteps.append 13248 mask 20 10883 z153 z154 step153 (PivotSteps.append 13248 mask 20 10863 z154 z155 step154 (PivotSteps.append 13248 mask 20 10843 z155 z156 step155 (PivotSteps.append 13248 mask 20 10823 z156 z157 step156 (PivotSteps.append 13248 mask 20 10803 z157 z158 step157 (PivotSteps.append 13248 mask 20 10783 z158 z159 step158 (PivotSteps.append 13248 mask 20 10763 z159 z160 step159 (PivotSteps.append 13248 mask 20 10743 z160 z161 step160 (PivotSteps.append 13248 mask 20 10723 z161 z162 step161 (PivotSteps.append 13248 mask 21 10702 z162 z163 step162 (PivotSteps.append 13248 mask 21 10681 z163 z164 step163 (PivotSteps.append 13248 mask 21 10660 z164 z165 step164 (PivotSteps.append 13248 mask 21 10639 z165 z166 step165 (PivotSteps.append 13248 mask 21 10618 z166 z167 step166 (PivotSteps.append 13248 mask 21 10597 z167 z168 step167 (PivotSteps.append 13248 mask 21 10576 z168 z169 step168 (PivotSteps.append 13248 mask 21 10555 z169 z170 step169 (PivotSteps.append 13248 mask 21 10534 z170 z171 step170 (PivotSteps.append 13248 mask 21 10513 z171 z172 step171 (PivotSteps.append 13248 mask 21 10492 z172 z173 step172 (PivotSteps.append 13248 mask 21 10471 z173 z174 step173 (PivotSteps.append 13248 mask 21 10450 z174 z175 step174 (PivotSteps.append 13248 mask 21 10429 z175 z176 step175 (PivotSteps.append 13248 mask 21 10408 z176 z177 step176 (PivotSteps.append 13248 mask 21 10387 z177 z178 step177 (PivotSteps.append 13248 mask 21 10366 z178 z179 step178 (PivotSteps.append 13248 mask 21 10345 z179 z180 step179 (PivotSteps.append 13248 mask 21 10324 z180 z181 step180 (PivotSteps.append 13248 mask 21 10303 z181 z182 step181 (PivotSteps.append 13248 mask 21 10282 z182 z183 step182 (PivotSteps.append 13248 mask 21 10261 z183 z184 step183 (PivotSteps.append 13248 mask 21 10240 z184 z185 step184 (PivotSteps.append 13248 mask 21 10219 z185 z186 step185 (PivotSteps.append 13248 mask 22 10197 z186 z187 step186 (PivotSteps.append 13248 mask 22 10175 z187 z188 step187 (PivotSteps.append 13248 mask 22 10153 z188 z189 step188 (PivotSteps.append 13248 mask 22 10131 z189 z190 step189 (PivotSteps.append 13248 mask 22 10109 z190 z191 step190 (PivotSteps.append 13248 mask 22 10087 z191 z192 step191 (PivotSteps.append 13248 mask 22 10065 z192 z193 step192 (PivotSteps.append 13248 mask 22 10043 z193 z194 step193 (PivotSteps.append 13248 mask 22 10021 z194 z195 step194 (PivotSteps.append 13248 mask 22 9999 z195 z196 step195 (PivotSteps.append 13248 mask 22 9977 z196 z197 step196 (PivotSteps.append 13248 mask 22 9955 z197 z198 step197 (PivotSteps.append 13248 mask 22 9933 z198 z199 step198 (PivotSteps.append 13248 mask 22 9911 z199 z200 step199 (PivotSteps.append 13248 mask 22 9889 z200 z201 step200 (PivotSteps.append 13248 mask 22 9867 z201 z202 step201 (PivotSteps.append 13248 mask 22 9845 z202 z203 step202 (PivotSteps.append 13248 mask 22 9823 z203 z204 step203 (PivotSteps.append 13248 mask 22 9801 z204 z205 step204 (PivotSteps.append 13248 mask 22 9779 z205 z206 step205 (PivotSteps.append 13248 mask 23 9756 z206 z207 step206 (PivotSteps.append 13248 mask 23 9733 z207 z208 step207 (PivotSteps.append 13248 mask 23 9710 z208 z209 step208 (PivotSteps.append 13248 mask 23 9687 z209 z210 step209 (PivotSteps.append 13248 mask 23 9664 z210 z211 step210 (PivotSteps.append 13248 mask 23 9641 z211 z212 step211 (PivotSteps.append 13248 mask 23 9618 z212 z213 step212 (PivotSteps.append 13248 mask 23 9595 z213 z214 step213 (PivotSteps.append 13248 mask 23 9572 z214 z215 step214 (PivotSteps.append 13248 mask 23 9549 z215 z216 step215 (PivotSteps.append 13248 mask 23 9526 z216 z217 step216 (PivotSteps.append 13248 mask 23 9503 z217 z218 step217 (PivotSteps.append 13248 mask 23 9480 z218 z219 step218 (PivotSteps.append 13248 mask 23 9457 z219 z220 step219 (PivotSteps.append 13248 mask 23 9434 z220 z221 step220 (PivotSteps.append 13248 mask 23 9411 z221 z222 step221 (PivotSteps.append 13248 mask 23 9388 z222 z223 step222 (PivotSteps.append 13248 mask 23 9365 z223 z224 step223 (PivotSteps.append 13248 mask 24 9341 z224 z225 step224 (PivotSteps.append 13248 mask 24 9317 z225 z226 step225 (PivotSteps.append 13248 mask 24 9293 z226 z227 step226 (PivotSteps.append 13248 mask 24 9269 z227 z228 step227 (PivotSteps.append 13248 mask 24 9245 z228 z229 step228 (PivotSteps.append 13248 mask 24 9221 z229 z230 step229 (PivotSteps.append 13248 mask 24 9197 z230 z231 step230 (PivotSteps.append 13248 mask 24 9173 z231 z232 step231 (PivotSteps.append 13248 mask 24 9149 z232 z233 step232 (PivotSteps.append 13248 mask 24 9125 z233 z234 step233 (PivotSteps.append 13248 mask 24 9101 z234 z235 step234 (PivotSteps.append 13248 mask 24 9077 z235 z236 step235 (PivotSteps.append 13248 mask 24 9053 z236 z237 step236 (PivotSteps.append 13248 mask 24 9029 z237 z238 step237 (PivotSteps.append 13248 mask 24 9005 z238 z239 step238 (PivotSteps.append 13248 mask 25 8980 z239 z240 step239 (PivotSteps.append 13248 mask 25 8955 z240 z241 step240 (PivotSteps.append 13248 mask 25 8930 z241 z242 step241 (PivotSteps.append 13248 mask 25 8905 z242 z243 step242 (PivotSteps.append 13248 mask 25 8880 z243 z244 step243 (PivotSteps.append 13248 mask 25 8855 z244 z245 step244 (PivotSteps.append 13248 mask 25 8830 z245 z246 step245 (PivotSteps.append 13248 mask 25 8805 z246 z247 step246 (PivotSteps.append 13248 mask 25 8780 z247 z248 step247 (PivotSteps.append 13248 mask 25 8755 z248 z249 step248 (PivotSteps.append 13248 mask 25 8730 z249 z250 step249 (PivotSteps.append 13248 mask 25 8705 z250 z251 step250 (PivotSteps.append 13248 mask 25 8680 z251 z252 step251 (PivotSteps.append 13248 mask 25 8655 z252 z253 step252 (PivotSteps.append 13248 mask 26 8629 z253 z254 step253 (PivotSteps.append 13248 mask 26 8603 z254 z255 step254 (PivotSteps.append 13248 mask 26 8577 z255 z256 step255 (PivotSteps.append 13248 mask 26 8551 z256 z257 step256 (PivotSteps.append 13248 mask 26 8525 z257 z258 step257 (PivotSteps.append 13248 mask 26 8499 z258 z259 step258 (PivotSteps.append 13248 mask 26 8473 z259 z260 step259 (PivotSteps.append 13248 mask 26 8447 z260 z261 step260 (PivotSteps.append 13248 mask 26 8421 z261 z262 step261 (PivotSteps.append 13248 mask 26 8395 z262 z263 step262 (PivotSteps.append 13248 mask 26 8369 z263 z264 step263 (PivotSteps.append 13248 mask 26 8343 z264 z265 step264 (PivotSteps.append 13248 mask 26 8317 z265 z266 step265 (PivotSteps.append 13248 mask 27 8290 z266 z267 step266 (PivotSteps.append 13248 mask 27 8263 z267 z268 step267 (PivotSteps.append 13248 mask 27 8236 z268 z269 step268 (PivotSteps.append 13248 mask 27 8209 z269 z270 step269 (PivotSteps.append 13248 mask 27 8182 z270 z271 step270 (PivotSteps.append 13248 mask 27 8155 z271 z272 step271 (PivotSteps.append 13248 mask 27 8128 z272 z273 step272 (PivotSteps.append 13248 mask 27 8101 z273 z274 step273 (PivotSteps.append 13248 mask 27 8074 z274 z275 step274 (PivotSteps.append 13248 mask 27 8047 z275 z276 step275 (PivotSteps.append 13248 mask 27 8020 z276 z277 step276 (PivotSteps.append 13248 mask 28 7992 z277 z278 step277 (PivotSteps.append 13248 mask 28 7964 z278 z279 step278 (PivotSteps.append 13248 mask 28 7936 z279 z280 step279 (PivotSteps.append 13248 mask 28 7908 z280 z281 step280 (PivotSteps.append 13248 mask 28 7880 z281 z282 step281 (PivotSteps.append 13248 mask 28 7852 z282 z283 step282 (PivotSteps.append 13248 mask 28 7824 z283 z284 step283 (PivotSteps.append 13248 mask 28 7796 z284 z285 step284 (PivotSteps.append 13248 mask 28 7768 z285 z286 step285 (PivotSteps.append 13248 mask 28 7740 z286 z287 step286 (PivotSteps.append 13248 mask 29 7711 z287 z288 step287 (PivotSteps.append 13248 mask 29 7682 z288 z289 step288 (PivotSteps.append 13248 mask 29 7653 z289 z290 step289 (PivotSteps.append 13248 mask 29 7624 z290 z291 step290 (PivotSteps.append 13248 mask 29 7595 z291 z292 step291 (PivotSteps.append 13248 mask 29 7566 z292 z293 step292 (PivotSteps.append 13248 mask 29 7537 z293 z294 step293 (PivotSteps.append 13248 mask 29 7508 z294 z295 step294 (PivotSteps.append 13248 mask 29 7479 z295 z296 step295 (PivotSteps.append 13248 mask 30 7449 z296 z297 step296 (PivotSteps.append 13248 mask 30 7419 z297 z298 step297 (PivotSteps.append 13248 mask 30 7389 z298 z299 step298 (PivotSteps.append 13248 mask 30 7359 z299 z300 step299 (PivotSteps.append 13248 mask 30 7329 z300 z301 step300 (PivotSteps.append 13248 mask 30 7299 z301 z302 step301 (PivotSteps.append 13248 mask 30 7269 z302 z303 step302 (PivotSteps.append 13248 mask 30 7239 z303 z304 step303 (PivotSteps.append 13248 mask 31 7208 z304 z305 step304 (PivotSteps.append 13248 mask 31 7177 z305 z306 step305 (PivotSteps.append 13248 mask 31 7146 z306 z307 step306 (PivotSteps.append 13248 mask 31 7115 z307 z308 step307 (PivotSteps.append 13248 mask 31 7084 z308 z309 step308 (PivotSteps.append 13248 mask 31 7053 z309 z310 step309 (PivotSteps.append 13248 mask 31 7022 z310 z311 step310 (PivotSteps.append 13248 mask 32 6990 z311 z312 step311 (PivotSteps.append 13248 mask 32 6958 z312 z313 step312 (PivotSteps.append 13248 mask 32 6926 z313 z314 step313 (PivotSteps.append 13248 mask 32 6894 z314 z315 step314 (PivotSteps.append 13248 mask 32 6862 z315 z316 step315 (PivotSteps.append 13248 mask 32 6830 z316 z317 step316 (PivotSteps.append 13248 mask 32 6798 z317 z318 step317 (PivotSteps.append 13248 mask 33 6765 z318 z319 step318 (PivotSteps.append 13248 mask 33 6732 z319 z320 step319 (PivotSteps.append 13248 mask 33 6699 z320 z321 step320 (PivotSteps.append 13248 mask 33 6666 z321 z322 step321 (PivotSteps.append 13248 mask 33 6633 z322 z323 step322 (PivotSteps.append 13248 mask 33 6600 z323 z324 step323 (PivotSteps.append 13248 mask 34 6566 z324 z325 step324 (PivotSteps.append 13248 mask 34 6532 z325 z326 step325 (PivotSteps.append 13248 mask 34 6498 z326 z327 step326 (PivotSteps.append 13248 mask 34 6464 z327 z328 step327 (PivotSteps.append 13248 mask 34 6430 z328 z329 step328 (PivotSteps.append 13248 mask 35 6395 z329 z330 step329 (PivotSteps.append 13248 mask 35 6360 z330 z331 step330 (PivotSteps.append 13248 mask 35 6325 z331 z332 step331 (PivotSteps.append 13248 mask 35 6290 z332 z333 step332 (PivotSteps.append 13248 mask 35 6255 z333 z334 step333 (PivotSteps.append 13248 mask 36 6219 z334 z335 step334 (PivotSteps.append 13248 mask 36 6183 z335 z336 step335 (PivotSteps.append 13248 mask 36 6147 z336 z337 step336 (PivotSteps.append 13248 mask 36 6111 z337 z338 step337 (PivotSteps.append 13248 mask 36 6075 z338 z339 step338 (PivotSteps.append 13248 mask 37 6038 z339 z340 step339 (PivotSteps.append 13248 mask 37 6001 z340 z341 step340 (PivotSteps.append 13248 mask 37 5964 z341 z342 step341 (PivotSteps.append 13248 mask 37 5927 z342 z343 step342 (PivotSteps.append 13248 mask 37 5890 z343 z344 step343 (PivotSteps.append 13248 mask 38 5852 z344 z345 step344 (PivotSteps.append 13248 mask 38 5814 z345 z346 step345 (PivotSteps.append 13248 mask 38 5776 z346 z347 step346 (PivotSteps.append 13248 mask 38 5738 z347 z348 step347 (PivotSteps.append 13248 mask 39 5699 z348 z349 step348 (PivotSteps.append 13248 mask 39 5660 z349 z350 step349 (PivotSteps.append 13248 mask 39 5621 z350 z351 step350 (PivotSteps.append 13248 mask 40 5581 z351 z352 step351 (PivotSteps.append 13248 mask 40 5541 z352 z353 step352 (PivotSteps.append 13248 mask 40 5501 z353 z354 step353 (PivotSteps.append 13248 mask 40 5461 z354 z355 step354 (PivotSteps.append 13248 mask 41 5420 z355 z356 step355 (PivotSteps.append 13248 mask 41 5379 z356 z357 step356 (PivotSteps.append 13248 mask 41 5338 z357 z358 step357 (PivotSteps.append 13248 mask 42 5296 z358 z359 step358 (PivotSteps.append 13248 mask 42 5254 z359 z360 step359 (PivotSteps.append 13248 mask 42 5212 z360 z361 step360 (PivotSteps.append 13248 mask 43 5169 z361 z362 step361 (PivotSteps.append 13248 mask 43 5126 z362 z363 step362 (PivotSteps.append 13248 mask 43 5083 z363 z364 step363 (PivotSteps.append 13248 mask 44 5039 z364 z365 step364 (PivotSteps.append 13248 mask 44 4995 z365 z366 step365 (PivotSteps.append 13248 mask 45 4950 z366 z367 step366 (PivotSteps.append 13248 mask 45 4905 z367 z368 step367 (PivotSteps.append 13248 mask 45 4860 z368 z369 step368 (PivotSteps.append 13248 mask 46 4814 z369 z370 step369 (PivotSteps.append 13248 mask 46 4768 z370 z371 step370 (PivotSteps.append 13248 mask 47 4721 z371 z372 step371 (PivotSteps.append 13248 mask 47 4674 z372 z373 step372 (PivotSteps.append 13248 mask 48 4626 z373 z374 step373 (PivotSteps.append 13248 mask 48 4578 z374 z375 step374 (PivotSteps.append 13248 mask 49 4529 z375 z376 step375 (PivotSteps.append 13248 mask 49 4480 z376 z377 step376 (PivotSteps.append 13248 mask 50 4430 z377 z378 step377 (PivotSteps.append 13248 mask 50 4380 z378 z379 step378 (PivotSteps.append 13248 mask 51 4329 z379 z380 step379 (PivotSteps.append 13248 mask 52 4277 z380 z381 step380 (PivotSteps.append 13248 mask 52 4225 z381 z382 step381 (PivotSteps.append 13248 mask 53 4172 z382 z383 step382 (PivotSteps.append 13248 mask 53 4119 z383 z384 step383 (PivotSteps.append 13248 mask 54 4065 z384 z385 step384 (PivotSteps.append 13248 mask 55 4010 z385 z386 step385 (PivotSteps.append 13248 mask 56 3954 z386 z387 step386 (PivotSteps.append 13248 mask 56 3898 z387 z388 step387 (PivotSteps.append 13248 mask 57 3841 z388 z389 step388 (PivotSteps.append 13248 mask 58 3783 z389 z390 step389 (PivotSteps.append 13248 mask 59 3724 z390 z391 step390 (PivotSteps.append 13248 mask 60 3664 z391 z392 step391 (PivotSteps.append 13248 mask 61 3603 z392 z393 step392 (PivotSteps.append 13248 mask 62 3541 z393 z394 step393 (PivotSteps.append 13248 mask 63 3478 z394 z395 step394 (PivotSteps.append 13248 mask 64 3414 z395 z396 step395 (PivotSteps.append 13248 mask 65 3349 z396 z397 step396 (PivotSteps.append 13248 mask 67 3282 z397 z398 step397 (PivotSteps.append 13248 mask 68 3214 z398 z399 step398 (PivotSteps.append 13248 mask 70 3144 z399 z400 step399 (PivotSteps.append 13248 mask 71 3073 z400 z401 step400 (PivotSteps.append 13248 mask 73 3000 z401 z402 step401 (PivotSteps.append 13248 mask 75 2925 z402 z403 step402 (PivotSteps.append 13248 mask 76 2849 z403 z404 step403 (PivotSteps.append 13248 mask 79 2770 z404 z405 step404 (PivotSteps.append 13248 mask 81 2689 z405 z406 step405 (PivotSteps.append 13248 mask 83 2606 z406 z407 step406 (PivotSteps.append 13248 mask 86 2520 z407 z408 step407 (PivotSteps.append 13248 mask 89 2431 z408 z409 step408 (PivotSteps.append 13248 mask 92 2339 z409 z410 step409 (PivotSteps.append 13248 mask 96 2243 z410 z411 step410 (PivotSteps.append 13248 mask 100 2143 z411 z412 step411 (PivotSteps.append 13248 mask 105 2038 z412 z413 step412 (PivotSteps.append 13248 mask 110 1928 z413 z414 step413 (PivotSteps.append 13248 mask 116 1812 z414 z415 step414 (PivotSteps.append 13248 mask 124 1688 z415 z416 step415 (PivotSteps.append 13248 mask 133 1555 z416 z417 step416 (PivotSteps.append 13248 mask 144 1411 z417 z418 step417 (PivotSteps.append 13248 mask 159 1252 z418 z419 step418 (PivotSteps.append 13248 mask 179 1073 z419 z420 step419 (PivotSteps.append 13248 mask 209 864 z420 z421 step420 (PivotSteps.append 13248 mask 260 604 z421 z422 step421 (PivotSteps.append 13248 mask 372 232 z422 z423 step422 (PivotSteps.append 13248 mask 231 1 z423 z424 step423 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex13248

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness13248 : BoundedSquare 23 24 :=
  LiftTwo.bounded 23 24 Ex13248.P 13631 Ex13248.ops (by decide) (by decide) Ex13248.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness13248
