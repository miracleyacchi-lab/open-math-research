import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1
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
namespace Friedland.Binary.Ex10051
def P : Array Point := #[(442721,7534423,3956281),(201980,5866345,5714997),(397387,7743377,3438536),(466745,6957184,7550570),(220501,4534881,4774064),(21226,5733601,7338394),(135747,3282430,4266448),(506182,7028523,7696642),(268056,5916346,2612599),(254767,4400446,5443649),(212303,2312187,2996006),(481420,4377093,3260168),(410937,6808436,7026812),(435082,1975532,5516485),(159024,7126005,2104976),(507406,1805240,1286920),(249875,7508132,4702656),(187721,5699845,5795042),(305861,4947611,104324),(467487,6922811,3841599),(476113,7967206,6220777),(114527,3518378,663320),(264602,4862835,2817873),(73020,2308636,6199317),(147765,3779598,383330),(73268,4132693,4566083),(396260,5538540,2356219),(49719,5378749,1131100),(324204,8357217,2014360),(419118,5873918,6393518),(131338,7691861,7995429),(517609,8241476,4041859),(476970,6654894,2954683),(279217,2997817,5118189),(515263,690995,2414895),(369714,2720634,5648918),(424788,5140398,3013199),(315571,967624,4951609),(472995,4080590,7943222),(77051,4924740,7482165),(162607,5286060,5316263),(51781,2812453,7161979),(382643,7089025,5209971),(38663,1597014,1110185),(471251,2038731,6003051),(445894,135972,2602965),(358605,6136177,3254925),(173119,2273632,6278755),(247539,982594,3476391),(293504,5916764,6953341),(52797,1849358,5459582),(185489,3121068,677155),(227632,6665446,12787),(165779,1430105,4987673),(320281,2789516,1613210),(335767,3574648,5860137),(478681,6844376,2805165),(107206,521709,1342847),(506781,843958,2008367),(289682,6569275,1871481),(250091,1227744,5346894),(232099,7174967,3759232),(453672,5852486,3176331),(273340,1835206,5958848),(136573,379451,7343584),(32653,6854502,5652037),(422067,4813938,4766000),(481541,5320109,7336154),(287677,7633768,3476293),(480245,7856097,264623),(7362,4481178,3374461),(48902,5051373,7312251),(377333,5709196,5887374),(440450,620731,4760304),(209099,223949,3508339),(372378,1043910,6477564),(432457,5326766,5554902),(411592,1581426,5947574),(350305,5086336,392417),(327820,6963268,1389783),(600,4831444,3735885),(320811,1004079,535918),(258777,3281703,2174554),(434144,767825,5884745),(454874,3104959,1322771),(174659,6994795,3744379),(127880,8225170,4425605),(382877,973466,7423461),(170501,305279,4087481),(368912,5079338,7617191),(456378,181501,4709406),(33022,1632348,5066530),(100175,8061715,6337466),(480783,8142754,581),(297540,1551658,7414483),(116237,6023972,326403),(125104,1039308,4148861),(421185,4020104,2734216),(507270,1766444,2617735),(74709,6099821,7027446),(421098,6717150,3916576),(284684,512418,418231),(234866,7859867,6786769),(47824,5698778,6901475),(42177,191115,7340169),(520735,4565378,8171988),(167801,3570350,6815031),(458798,5205970,3482426),(266308,851446,1577070),(523225,7012060,4601673),(489074,2180367,8383746),(256528,587239,8078547),(57178,1852451,5310734),(158045,603743,8208855),(289023,5426807,700173),(152616,2525488,7025027),(370442,2938479,6086392),(65437,3658009,1094896),(287017,1512617,8278059),(174458,512062,123559),(427016,4224810,3370684),(483525,3918581,7965383),(283265,330333,5691797),(106537,5003679,3502119),(505329,846589,2652287),(419131,5866348,28461),(316243,8289918,1791175),(286907,3282263,119885),(308081,1672318,6017352),(150816,2182156,6331334),(233303,3007780,19777),(48042,7586646,8222889),(312627,6137092,6901572),(418348,3944460,5668702),(201800,7032393,4432088),(166224,7569077,5134348),(301807,7704786,820275),(126934,4779565,1597694),(152217,1421237,997439),(96401,5852708,5103291),(99296,5642519,5446434),(430686,1706367,1665277),(97901,8108000,7328740),(17288,6436985,2536850),(321270,486967,2348666),(514484,6615662,5775893),(344279,5672392,8208381),(136345,1327151,1528582),(249840,7091936,840377),(36221,1358570,3989668),(47094,2871526,7163353),(355847,4441552,7740754),(397203,2102918,3327729),(68276,983253,5265019),(459681,5006250,682375),(78408,7729418,183254),(484118,3710400,2304467),(20260,5583507,7666191),(441692,1466493,3799857),(42074,110762,6709415)]
def ops : ℕ := 0x10001000c0050008006001c008002400a003400c002c00e003c0110040015004801300680140058017006401f007001d0080018006c01e0088021fffc024008c025009c02600a802800a402c00ac02e00c403000b402f00cc03400c803700e003a00d4036fffc03900f003d00fc03e00ec0410110045010804001200430118049011c04a012c04c013404f0144052015804e014c0500150057015405a0160059016c05c017805d017c061fffc062018c0600190066019406c019c06901a806d01a007001ac06e01d807201bc07101d407301d3fff01e407701e807801ec07d01f007f01f80800210081020c082021c0850228089022008b021808c023408e023c091024c0900254096026009202500970268099026c09d027009e028c0a1fffc0a2027c0a002900a6029c0aa02a40a502a00ae02b00ad02ac0b002c80af02d80b102cc0b902d3fff02dc0b502e00bd02e80bc02ec0bf02f80c2030c0c103000c503180c703200c403240ca03340cb03300ce03400cf03480d303440d503500d703600db03580d903680df03740dc03780e003840e4038bfff038c0e503980e703a00eb03bc0ec03a40ed03c80ea03d40ee03cc0f003c7fff03d80f403dc0f803f00f903e80fd03ec0ff04000fe04081010414103041c1040418109042010b042810c043810f04341110440112044c1140454116045c11c046411a046011d047811b047c120fffc12504901210488126048c12704ac12904a012e04c012a04c412c04bc13304d012dfffc13604c813504dc13804e813904f013b04f413f04f8144050c142051c141051414805281460500149052c14d0530150054814e0544153055c14f056015a0550155056c156057c15cfffc159057415e0588160058c1660584164059416705ac16f05a816905a016c05b417105c817005d016e05d4173fffc176084c2110848214085821c086c21708642150868218087421e087c22208842230880224089422b089c22608a422808b822a08b422c08bc23108c023208cc23505dc236fffc23408dc23908e023a08f023b08fc240090c23d08f824109082440914249091c246092024c092bfff093824b0934250093c251094c25209582580950257096c2590968255097025d097c25e09842600988263099026809a8265099826909ac270099c27209b026e09d026d09bc178fffc27109d827309dc27509e027a09e427b09f027d09f828409fc2800a142810a182820a0c2870a23fff0a2428a0a2c28c0a382900a342930a482960a3c2950a5c2940a602990a4429a0a8029c0a7429f0a8429e0a6c2a30a982a70a882a40aa02aa0a942a90aac2ac0ab42b00ab82b405e7fff0abc2b10ac82b50acc2b60ae42b70ae02bb0ae82bf0b042be0af42bc0b002c40b142c20b202c30b1ffff0b242c60b282cb0b302cd0b382cf0b402d10b4c2d20b502d70b542d60b602db0b682d90b782dc0b742e20b842e00b902e30b7c2e50b982e70ba82e80bac2ed0ba42ec0bbc17b0bbbfff0bc82f00bcc2f10bd02f60bdc2f50be02fd0be82fc0bfc2f90bec3010bf83000c183030c083040c17fff0c203070c2430b0c303120c2830d0c3c3110c383140c4c3100c5c3150c5831a0c603190c6c3200c7031e0c8431d0c7c3220c8c32b0ca43240c9c32a0c983280cb432505e832e0cbc32cfffc3300cc43370cc83330cec3350cd83380cd033a0ce433c0cf43410cf83420cfc343fffc3400d143440d203490d283470d2c3460d303500d4434e0d3c3520d343530d503550d603570d5835a0d6c3590d7035d0d7c3600d783610d983620d943670da83630d903690da017c0dac36dfffc36c0dbc3700dc836e0dc43730dd83740dd43790dec3770df037a0df437f0de03800df83810e0bfff0e103830e143870e2438b0e283860e2038c108838d108c4251090426109c42910a842c10b442810bc42b10c042e10c443210cc43410d443610e043910ec43e10dc39005fffff10f443f10f044110e84421100444110c447111444a111844b11204491138457113444c1154451fffc44f11404531148454115845d1160459116845e116c45c117c46111904621180466119446b11a0463119c46911b046e11b446a11c046f11c447311c847611dc47a11d04750e3817dfffc47b11e447811f447f11f047e120c48012104821204485121c4861220489123048a122c48d123ffff124c49012444941238492125449812584991268497127449c127849f126c4a112884a0128c4a512984a712904a912a04aa12ac4ad12c44ac12d04af12b84b312c04b512c838f05f84b9fffc4b612e04bc12dc4bb13004bd13044ba12fc4be13084c9130c4c513104c613284c7132c4cc13204cd13384cffffc4d2134c4d513444d413404d713584d913704d813684db13744e113784df13884e013904e313944e713a44ea13ac4e813b04ee13984f113bc4f313b44f00e4818113dbfff13e04f213d04f513dc4f913e84fc13ec50113f44fe140050213fc503141050514185071423fff142450b142850e143450c144050f14445141448516145c513145451b148051a1460519147051d148c51e147c5241484522149852a14a052714b452514b052b14a452e14c03910603fff14bc53114cc53214d453614dc53414e053914f853c14ec53a14fc53d15005411508545150c547fffc544152c548152854c1524546153854d153c5541540551154c55215545581558557156c559157455a1570567157855f1580561158c5621590565159856a15a056b15a456d0e5418415bc56cfffc57015c457215cc56e15d057615d457a15dc57815e457b15f057e160c57d15fc5811618584160bfff16145871600588162458c1628590163458e162c591164c595163c59216585991660597165059a166c59f167059e16745a116885a61680634168c63318d863516a4398061ffff18e063a18dc63918ec63c18f863f191463d190864319046401918644191c648192c649193864afffc64c1934653193c6511940652195c654195865c1954658196465a197465e1980661196c662197c663199066519a0667199866919a867119ac66c19b466f19d466e19c85a80e5c186fffc67619cc67019dc67a19f067819d067919fc67b19f46821a0068319f86811a146861a2c6841a1ffff1a3468a1a406891a2068c1a446921a5c68e1a3c6981a506991a586931a5469b1a7469a1a7c69e1a9069c1a846a01a886a51a986a71aa06a31aa46ab1aa86ac1ac46ad1694394060c6b01ab86affffc6b21ad46b71acc6b41ae06b61ae86bb1af46b91af06be1b0c6c01afc6c11b086c51b1c6c4fffc6c61b286c81b246cd1b2c6ce1b306cf1b446d01b486da1b4c6d41b5c6d51b586d81b646db1b706dd1b786df1b886e61b806e31b846e41ba46e71b946ec1ba85af0e7818d1ba06edfffc6ee1bcc6eb1bbc6f41bc46f61bc86f51bdc6f01bf46fa1be06fc1bec6f91bf86ff1c03fff1c047021c0c7051c247061c1070d1c1c7081c2870c1c2c70e1c4070f1c547111c487161c4c7141c5c7191c6071a1c7871c1c7c71d1c807221c8471b1c9c7251c8c7281690393060872b1ca4724fffc7261ca872e1cb072d1cbc7311cdc7301ccc7381cc87341cd87351ce473b1ce873cfffc73e1cfc7421cf47401d047441d0c7451d187491d1c7481d2c74a1d3074d1d5474e1d4074f1d447531d507561d487571d6c7591d6075a1d7475e1d7c7601d847661d705aa0e64188fffc7621d947631d9c7681da87641db47691dac76e1db07701dbc7711dc87731dd07781dd477a1ddbfff1ddc7791dec77e1e0077d1dfc77c1e0c7811e087861e1c7881e147841e2478b1e2878c1e3878f1e4078d1e487911e4c7941e5c7951e6079d1e647961e7c79c1e6c79a169c3960617fff1e807a11e787a21e8c7a41e9c7a61ea47a81e947aa1eb07ab1eb47ae1ebc7b01ec47b31ed07b5fffc7b21ee07b61edc7b921107ba21147c0211884821247bb211c84a212c84c213484e213c850214c85221508552158858215c851216485a216c85c218085d21a085e1ef85ad0e7018bfffc85f21848642188865219886321a886721b486921b086b21b886f21c087221c487421cc87621dc878fffc87521e887e21f087921f487b21fc881220c88222148872200884221888c222088b22288892250890223488f224488e224889322548962264897226089a226c7c216c43a0063ffff227089f22788a122748a0228c8a422888a522a08a922988ab229c8ac22b48aa22cc8ae22bc8b0fffc8b122c88b522d08b722d88be22e48b822e88bc22fc8c022ec8bd230c8c123088c423248c623148c7232c8c823308ca23388cd233c8d023448d223508d8235c8d51ef45ac0e6c18afffc8dc236c8d323648da23748de238c8d623808df23888e123988e5239c8e823908eb23a48f123abfff23b88ec23bc8ed23c08f323d88f723c88f423d48f923e88f823ec8fc23f48ff23f8900240490224109032414906242c9072424908243090a244490d244c90e243c7c116c039f063891024489152458914245c9182467fff246891b248891c247491e2480921247c9242498927248c92924abfff249492824c092b24b092d24bc92e24c493324d493424d893224dc93924e093b24e893e250093c24f494624fc94a25109452504942250c948253094925349471efc5ae0e7418cfffc94b25389502544952253c9562550953255c9582554959256895b257c95c258095d25849622578963fffc96525a0964259896725b496a25a497025ac96c25b896f25cc97525c497225e097425d897e25e497a25dc97b25f097f2600982260c9862604989261098826347bc16ac39a0627fff2628987262c98f265098c26389922658990265c9952660991264c999266c99d268099a267899c267c9a3fffc9a126889a426989a726949a826ac9a926b09ae26b49aa26bc9b126c89b526e89b026ec9be26d89b426dc9b326f09b827009bf27049b9270c9bd27089c41f145b40e8c19227149c627289c7272c9c8fffc9cc27389c927349d127409d3273c9d22758a55295ca592968a582970a56fffca5d2980a5b2978a61297ca652990a62298ca672998a6929a0a6a29b0a6b29b4a6f29b8a7229c0a7129cca7429e8a7629e0a7729e4a7c29d4a7b29f4a7f27507c316c83a10640a8029fbfff2a04a832a08a842a1ca852a20a862a24a8a2a2ca8d2a30a902a38a912a48a962a4ca8ffffca9a2a60a952a64a972a50a9b2a7ca9c2a74aa02a78aa32a88aa12a94aa42a9caa62aa0aa92aa8aab2ab8aac2ab4ab02abcab22ac4ab42ae0ab52accab72ad89d81f1c5b60e941942614ab92afcaba2af0abe2aecabdfffcac12b10ac52b00ac22b0cac62b24ac72b20acc2b3caca2b2ffff2b38ad12b40acd2b48ad42b68ad325f4ad52b58ad82b5cad92b6cadd2b98ade2b84adc2b7cae22b80ae32b90ae72ba0ae52ba8aeb2ba4aec2bb4aee2bc0aef275c7c616d43a4064caf1fffcaf22bd4af62be4af42bccaf82be8af72bf0afb2bf4afe2bfcb012c08b002c0cb052c24b042c18b0d2c33fff2c1cb082c28b162c38b0b2c3cb122c40b112c4cb152c5cb142c68b1c2c6cb192c74b182c7cb1e2c9cb212c80b242c88b232c94b292cb0b262ca89d91f205b70e981952caffff2cc4b282cb8b2d2cbcb302cccb322cd0b362cd4b372ce4b382cf0b3e2cecb3d2d14b3a2d03fff2cfcb442d18b412d08b472d20b432d30b492d38b4b2d28b4f2d34b502d4cb512d50b592d54b522d5cb562d60b5b2d68b5c2d74b612d78b5f2d90b622d80b6327687c916e03a7065bfff2d9cb652db0b662da4b682dacb6f2da8b6d2db8b702ddcb712dd0b732dc8b752dd8b782df8b7b2de4b7c2de8b7dfffcb802dfcb832e20b822e10b812e18b872e14b892e34b8c2e28b8b2e38b8f2e44b902e54b922e50b932e58b982e70b992e5cb9a2e8cb9d2e6c9dd1f305bb0ea8199fffcb9f2e88b9e2e94ba12e90ba02ea0ba62eb4ba72ea4bab2eb8baa2eb0bb02ebcbb22ec4bb32ed0bb6fffcbb52edcbb92ee0bba2ef0bbe2f04bbf2ef4bc52f0cbbb2f00bc72f18bc22f10bc82f24bcb2f28bcc2f5cbcd2f38bd02f44bd42f48bd82f3cbd52f64bda27787cd16f03ab0668bd3fffcbd62f70bdb2f88bdf2f80be32f94bea2f74bde2f84be42f9cbe92fbcbee3198c672fa0c68fffcbeb31a8c6931acc6c31b4c6e31bcc7131c8c7031ccc7431d8c7531dcc7831e4c7a31f4c7e31fcc7b3204c80320cc853208c8431f0c873220c8b3218c8a2f989d51f105b30e881913224c8c3238c90323cc8dfffcc923250c98324cc913258c9a3254c99325cc9d326cc9c3284c9e327cca03288ca43297fff3298ca8329ccac32a4cb332a8ca332accb032bccae32b4cb432c8cb132d4cb732d8cb932e8cbf32eccb832f0cbd32f8cc33300cc53308bf727987d517103b3068bfff3304cc43318cca331cccb3334cc83338ccf3324ccc3344cd43348cd03358cd5334ccd83364cd7336ccddfffccdf3368ce03378cdc3394ce43384ce6338cce733b4ce83388ce933accf033a8cee33c8cef33b0cf333d0cf533d8cf733e4cf133e8cfb33e0d032fcc9e21f445c00ebc19e33f0d00fffcd0133f4d0233f8d0933fcd05341cd043420d06342cd0a3434d0c3438d0f3440d113448d13fffcd143454d193468d1c3458d17346cd1d3460d1e347cd203488d25349cd213490d233498d2934a0d2f34acd2c34c4d2a34d0d2d34b8d3034ccd3234d8bec276c7ca16e43a8065ffff34e4d3534dcd3834e8d3b34f8d3c34f4d4034fcd413510d42350cd46351cd493514d48352cd4c3543fff3534d4a3538d4f3544d54354cd523554d563560d59355cd64357cd5b3568d5c3574d5e3580d62358cd6735a8d683584d663594d6935acd6c35b4d702fd09e31f485c10ec019ffffcd6f35c4d6e35d0d7235ccd7535e4d7635e0d7735ecd7e35f0d813608d7d35e8d7f3600d833614d84fffcd86361cd883630d8e3624d8a362cd8d363cd90364cd913648d953658d9a3650d9d3660d97366cd993680d9c3678da13688da33694d9f3690da736a8bf627947d4170c3b20684da636a0dabfffcda936b0dad36b8daf36c0db436ccdb136c8db636d4db736e0db936e8dbb36f4dbefffcdbc3710dc036fcdc83704dc33718dc23724dc5371cdca3730dce373cdd2372cdcd3740dd13754dd6374cdd43760dd9375cddd376cdde3770ddf3768de12fe49e81f5c5c60ed41a4fffcde03788de33794de4379cde637a8de937a0dec37acdef37b4df037c4dee37c8df337dcdfa37d0df537d8df8fffcdfc37e4dfd37ecdff3810e003814e073820e773828e7839e4e7b39f4e7e39e8e7c39fce803a08e833a14e843a1ce813a18e883a28e893818bf527907d317083b10683fff3a30e8b3a34e923a44e8e3a50e8f3a40e933a58e973a54e983a68e993a6ce9c3a78e9d3a80e9f3a94ea1fffcea23a90ea63a8cea83aa8ea73aa4ead3aaceae3ac0eaf3ae0eac3ad0eb23acceb13af0eb73ad8eb93ae8eb53aecec03af4ebf3b10ebe3b04e092fe09e71f585c50ed01a3fffcec23b14ecd3b0cec73b18ec83b28ece3b24ecb3b30ecf3b40ed23b44ed53b58ed83b4ceda3b6ced43b74edffffcede3b64ed73b80ee13b70ee43b88ee73b98ee33ba0ee93b94eea3baceec3bbceed3bd4ef43bb8ef93bc4ef23bc0ef33be0efa3bd8ef7382cbfa27a47d8171c3b60697fff3bf0eff3c04efb3c08f043bf8f003c14f073bf4f033c20f0a3c18f093c30f0d3c38f0f3c40f133c2ffff3c48f153c44f173c50f163c60f193c68f1c3c74f1e3c80f1b3c88f1f3c84f233c90f2a3c94f273c98f283ca4f2c3cacf2e3cb4f303cc4f2f3cc8e0c2fec9ea1f645c80edc1a6fffcf353cd0f333cd8f393cecf373ce0f3a3cf8f3d3d0cf443d00f3c3d08f3f3d04f473d14f463d23fff3d28f4b3d30f4d3d48f493d40f4e3d3cf513d4cf543d5cf563d54f583d68f593d6cf5d3d70f5e3d80f613d88f633d7cf643d94f6b3d98f6a3db0f683834bfc27ac7da17243b8069cf673db7fff3da4f6f3db8f703dd4f713dccf723dd0f773de4f763de8f783df0f7b3df8f7d3dfcf813e10f823e03fff3e0cf853e18f873e28f893e2cf883e38f8d3e30f903e3cf913e48f943e54f973e68f933e6cf983e70f993e58f9d3e7cfa13e78fa43e8ce0e2ff49ec1f6c5ca0ee41a83e83fff3e98fa23ea0fa73ea8fa53ea4fab3eb0fad3ec4faf3eb8fb53eccfb23ec0fb43edcfb63ee3fff3ee4fbd3eecfbc3ee8fbe3f00fc53efcfc13f0cfc23f20fc43f18fcc3f1cfc93f28fcb3f3cfce3f58fd13f34fd23f4cfd03f50fd53f60fd73f64fda383cbfe27b47dc172c3ba06a7fff3f70fdd3f6cfde3f7cfe03f84fe33f90fe63f88feb3f94fe73fa0fee3fa4fea3fc0ff23fb0fef3fb7fff3fccff73fd0ff13fd4ffb3fd8ffc3fe8ffd3ffcff93fe0ffe40010014009003401900440150074021009403100b402900d404100e40590114054e102ffc9ee1f745cc0eec1aafffd0174065018406d01a407101d40850884079089422d08e424108c424508a424908d423d094425bfff4255093425d09a426d098426509c427509f429d09e42890a0428d0a542990a842850a942910ab42a90ac42c10ad42c50ae42bd0b442cd0b242e10223844c0027bc7de17343bc06affff42f10b542e90b642e50b742ed0bd42f90bf43090c0430d0c143110c9431d0c643210c543290cb43310cd43390cf4347fff43490d343410d543590d8436d0d9435d0de437d0d443690e043890dd43710e443850e5438d0e843a90e643a50ec43ad0e7403cdfe2fb49dc1f2c5ba0ea4198fffd0ee43b50ef43c10f243c50f343d10f643d50f743e10f943f10fa43ed0fd43f90ff4409100440ffff44051074411105441910a4425108442d10e4431115444110f4435114445d11144491184465113445911a446d11d4471122448111e4485123447d0203848c0127c07df17383bd06b3fff44ad1254491127449912944a912e44a112d44b112f44c113244c513444cd13744e113544d9139fffd13c44e913d44ed13f44f9141450914345011444519148451d145452514a453114b45391524545154453d14d454d1504561155455915d455d159407ce1330089f11f805cf0ef81ad457115b456915ffffd16045791624585165458d164459916745a916845ad16945b116e45b517045c516f45c917345d3fff45d517645dd17845e517b45f117d45e917e45fd1804605182460d188461d185461918d462518a462d191463118e461118f46410233850c0327c87e117403bf06b9192fffd19346551974651198466519a465919c466d19e468919d46811a346951a646a119f46851a4fffd1ae469d1a946a91ab46b51af46c51b046e51ac46c91b446dd1b346d51b646e11ba46ed1be46f51bf46f11c047091c147151c3471d1c447191c84090e1e30349fc1fac5da0f241b8fffd1c947291d0472d1cd47311ce473d1d147491d547511d6475d1d8476d1da47751d347651dc477bfff47851df47891e0478d1e547b11e447a51e847a91e647ad1e747b91f147b51ef47c11f347c91f547d11f647dd1f947ed1f847f11fa47f520247f90263854c0427cc7e217443c006bd1fffffd2034801205480520748292044819209482120c482d20f483520e4841211484921348512154859217fffd219486121a486d21d487121f48792204885222489d22c489922848a522a48ad22d48bd22e48cd23548c129948d129b48c529d4a69232409ce1630149f41f8c5d20f041b04a7ffff4a712a04a892a34a792a64a852a84a9d2a54a912a94ac12aa4ab52b14ab12b24abd2ab4ad12b5fffd2b34ae12b74aed2ba4af52bc4ae52bf4b012b64af92c24b0d2c44b052c74b212c94b192cb4b392ca4b352cc4b3d2d04b5d2d34b452d248e5028385cc0627d47e4174c3c206c52d4fffd2d54b592d84b692d94b6d2de4b7d2e14b892e54b752e04b8d2e44b992e74ba12eb4ba52ed4bb12f04bc7fff4bd12f24bd52ee4bbd2f64bdd2fb4be12fa4be52ff4ba92fd4c012fc4c0d3044c192fe4c153074c053084c0930b4c2530e4c312374094e1b30289f91fa05d70f181b54c3530f4c49310fffd3114c4d3154c593144c613174c6531a4c7531c4c7931b4c7d3204c893234c97fff4c913284c9932a4cb93274ca532b4cb13304cbd3324cc532d4ccd3364cd13374ce533a4ced33d4cf13354d0133f4cf93424d113414d0d34548f502c3874c0c27ec7ea17643c806dffff4d193484d253474d2d34a4d313504d353554d513524d453574d393534d5935b4d7135d4d6935f4d6535efffd3584d813624d913614d8d3674da53684da93654dad36c4db93704dc936d4dd13714dbd3754dcd3764ded3774de13794de937c4df923640b4e1c302c9fa1fa45d80f1c1b64e0537f4e0d3824e013844e153864e1d3894e2138a4e37fff4e2d38c4e4138e4e3d3914e493934e57fff4e5939b4e6139a4e5d39e4e6539c4e753a04e8d39f4e993a24e953a44e853a74ea93a84ea53ac4eb53b14eb93b24ebd3b34ec13b54ed13b848e102e3880c0f27f87ed17703cb06ebfff4ef13b64edd3b94eed3ba4ef93c04ef53bf4f053c44f153c34f193c74f293c84f353c94f313d0fffd3cf4f2d3d14f4d3ce4f793d24f6d3d64f5d3d44f7d3d54f753da4f613dc4f813e14f8d3e44f953e74fa13e64fad3ea4fa53e24fb93ec4fb523e40bce223044a001fbc5de0f341bcfffd3ef4fd13f24fc53f54fcd3f64fdd3f84fe93fb50193fe4ff53f94ff13ff5005400500940450154035027fff503140a503940b503540f504141150494135051415505d418505941b506541c508541d507d42450694275089425508142350a142948fd030387cc0e27f47ec176c3ca06e7fff509942c50ad42f50a94aa50c94ab52b14ad52b94b152c94af52c14b452cd4b752d54b852e94b652e54bf52f54bc5303fff52ed4c152f94c253114c353194c7532d4c853254cc53154cf53354ca53414ce534d4d253554d153514d653654d850b52254050e032fc89e11f405bf0eb819dfffd4da536d4dc53754de535d4e0537d4e2538d4e153954e753914e653a14e953a94eb53b54ee53b3fff53bd4f053c94f553c54f453d94f353e94fc53e14f753ed4f954014fd53fd4fe54095015411503541550c54195075429508542550e543d43149010313890c1328087f117803cf06f950dfffd50b54415115449515544d514545d5165461519547951a546d51d54715205485522547d52354a15275491525fffd52a54a552b54b152654b553054cd52f54c953154b953454dd53554e553854f553b54e953f54d9540550553e54f154550dd23b40a8e1930209f71f985d50f101b3fffd2425511543551954255255485529547552d54d553154f554155155395525551555554d556555d244556555afffd55d556155c556d55e5581561557d56355895665591565559d56955ad56a55b156855b957055c956f55b557355c557555d14384905034388cc1228047f0177c3ce06f7fff55dd57955e157a55ed57655f557c55f957f5601582560d58556115815619587562558a5621591fffd58b5631594563958d564158f5649595566d596564d5975669598566559c567d59d56855a456815a356795a256955a656a15a756a55ab50e924340c8e2130409ff1fb85dd0f301bb56abfff56b15b056b55ae56bd5b256d15b156cd5b556dd5b656ed5b856e95b956f55bc56fd5c056fbfff57115c357155c257055c6571d5c957215cb57315ca57355ce573d5d157495d557415da57515d6575d5d8576d5d357715d957795dd578143949150333894c14280c7f217843d006fd5e15797fff578d5df579d5e257a15ea57995e957c55e457b15eb57b55ee57c15f257bd5f457d95f957cffff57dd5f857ed5fc57f95fa58015fd57d55ff58116015809605581d608580d60b5835606582560a583960f584960c5859610585161350ed24740d8e263054a041fcc5e20f441c0fffd61758556195845618586d61d588561c5869622588d61e5881624589561f589962a589d62b58b962958b1628fffd62d58bd63058c563258cd63458dd63558e163658e563a58ed63e58fd64258f563c590164359116475921641592d65259294404919038389cc1628147f4178c3d20705649fffd64f593964c5935650594d65159516555959657596565a596d65f5aed6bc5af56bf5af96c15b03fff5b096c55b0d6c45b1d6c85b256c65b296cb5b316cf5b456cd5b396d05b496d35b516d55b5d6d95b696d65b616db5b756dc5b7966250f524b40d4e293060a071fd85e50f501c35b7d6e0599bfff5b856e25b916e75b996e35b956ec5ba56ea5bad6e85bb96f25bb56f75bbd6f15bcd6f059616f4fffd6f65bd56fe5be57005bed6f85be96fc5bf57015c096ff5c0d7045c157085c197075c297095c2d70d5c4d70f5c3170e598143e492103738a0c1728187f517903d30709408fffd42e510543c50d943050fd4445115442510d4465121447512944e513d44951414515149453fffd4565151457513143350794074fc13d94f093ab4e5137d4d9934f4ce13214c292f34b712c54ab97105c457125c517165c557175c61664515524a40e8e2a3064a081fdc5e60f541c45c6571afffd71b5c7171f5c8571d5c8971e5c817235c997245ca57275cad7255ca172c5cbd72e5ccffff5cb57305ca97325cd97355cd17395cc573c5ce173d5cf973f5ce97375d017415d117465ced7425d0d7485d157495d1d74d5d29750598d458492503b38d8c25285080317c83e1074174f5d3174b5d3bfff5d717515d517525d617535d5d7565d657555d6975b5d7975d5d997615d8175ffffd7655d897645d8d76a5d9d7685da576b5db17705db976f5dc576d5dd17765de17725dd57735df977a5ddd7795df17825ded77d5e01665516524f40e4e2d3070a0b1fe85e90f601c7fffd45b5e157835dfd7875e117865e217815e357895e3d78a5e3178b5e4178e5e457935e497965e5145a5e5ffff5e617955e6579a5e7179e5e6d79d5e7d7a05e857a25e917a35e997a55ea57aa5e9d7ac5ebd7ad5ec17a85ec57ab5ecd7b2598545d493104438ccc22284480017bc3de0737fff5eb97b45ef17b55ed97b85edd7bb5ee57bd5efd7be5ee97c05f057c25f257c35f197c85f157c7fffd7cb5f117ca5f317cd5f457cf5f397d25f417d95f517d35f557d65f5d7d85f697dc5f6d7dd5f797e05f897e15f8d7df5f957e85f916675195254410ce323084a101ffc5ee0f741ccfffd7e65f9d7ea5fa57eb5fb17ed5fc17ee5fc57ef5fc97f35fd17f75fd97f85fd57fa5fe57fd5ff17fb5ff97fffffd800600580360198026011805601d808602d809603180d603980f604180a6045812605581360518176059819606981859a145c493503c38acc1a28247f8179c3d6071581dfffd81b607d81c60818216079822608d8246099825609d82860b582960ad82a60b182e60bd83060c583260cd83460dbfff610d83760d583860e583a60f583f60f983b61098406105844611d83c6115846612584b612184c612984d613964550d12234048e012fc09df1f385bd0eb019bfffd84f6149851614d85061518586165855616985b617185d617986061858656191863619d866617d86261a186afffd86c61ad87361c187163358cc61c98d0633d8ce63458d5634d8d4637d8d763498d863598d9636d8da63798dc637587859a545e493903d38b0c1b28287f917a03d7071bfff638d8e063918e2639d8e863958e663ad8e963b18ea63b58f163b98ef63c98f363d98f063e98f4fffd8f763f18f563e58fb64098fd63fd8fe6401901640d90464219076415906642590b643190a643590e644d9116441912645191661e966a51992554118e353090a1320085f10f801cffffd915645d919646191b647991d647191a6481923647d92164959286489924649d92964ad92f64abfff64b992d64c992c64c193164cd93564d193764d993864e593b64e994064f193e650d94164fd945651d94265259466511948652987459ad467495903e38d0c23284880117c03df073994cfffd94d652d94e6549951655594f6541956655d9536575958656995b657d95c656595e659d960fffd9616589965658d96465a996665a596c65c196f65cd96d65c996865ad95464f5926643d8f8638596e65dd97165d197965d597861d966e51a125c4114e3a30a4a18201c5f60f941d461d587f65e997efffd97f660197c660997665ed97d6611981660d9866615987662198b66299896637fff61dd879663198f664598e6641996665d99266519986669993667199b6655999668199d667d9a466799a566859a266999a766a187b59b545f496504838dcc26285480417cc3e207459a9fffd87c66ad9a366a99ac66e59ad66b99af66c59b066c99b366d19b566d99b766ed9b866e99bffffd9be62299bc67019c367059bd67099c567199c767119c867319c9672d9ca67359ce67419cf674d9d167499d4675d9d567599d861f566f51ad25a411ce38309ca1620145f40f8c1d2fffd25767659da676d9dd67719de677d9e567859e067899e467999e3679d9ec67a59eb67a99ed67bbfff67a125867bd9f067c59f267cd9f667d19f567dd9f867e59fa67ed9fd68099ff67f1a0367f9a006819a096805a046815a08682988159c546d497504938ecc2a286480817dc3e60757fff61a5a07682da0d684da0e6845a0c683da126855a166851a106861a1a685da196879a1c6875a21fffda1b6881a1f61b9a256889a24689da2668a1a2a688da2d68b1a2b68a5a2f68b9a3068d1a3368c5a3868d5a3268d9a3768e5a3c622d66c51b125b4128e3930a0a1720185f50f901d3fffda3b68fda3e68e9a4168f5a406909a466911a43691da456921a496931a4d692da4a6939a506947fff6951a4f694da576949a566955a5a6961a59697da5b6975a606971a616989a636979a6b6991a656999a6769a9a6c69b5a6e69c988759d9469498504c38fcc2e287480c17ec3ea0767fff5975a6969d1a6f69c1a7369d9a7769e1a7169f1a7569edadd69e5a816a21ade6b7dae16b81ae36a0d6796b91ae2fffdae56b99ae76ba5aea6ba1aeb6bbdaee6bb1af36bb5af56bc1af16bc9af86bd1af96bd9af76bedafa6bf5a7a61bd65e513523c40ace1a30249f81f9c5d60f141b4fffdafc6bf9aff6c01b016c09b066c0db046c21b056c1db0b6c25b0a6c31b0d6c39b156c3db106c49b146c47fff6c59b136c5db196c61b1a6c71b1b6c79b1d6c7db236c81b216c91b276c99b226ca5b286cb5b2a6cb1b256cadb2e69fd88859dd46e497d04e38f4c2c286c80a17e43e8075db2ffffdb316cc1b336cc9b346ce1b366cd5b376ce9b396d09b3b6cf1b3d6cfdb3e6d01b416d0db47fffdb446d19b486d15b4d6d29b4e6d2db516d25b4f6d49b506d51b536d31b5c6d55b5d6d59b576d69b5b6d61b626d79b596d7da8261f968051a925e4134e3c30aca1a20245f80f9c1d66d87fff6d81b646d95b666d8db686da9b6b6d9db716da5b6e6dc1b6c6dd5b6d6dbdb726dcdb786ddffff6de5b766de9b746df1b7f6dedb7e6df5b826e01b836e11b896e15b8c6e19b876e05b8a6e21b8b6e35b8f6e49b8e6e4db956a1188959e146f498904b3900c2f287880d17f03eb076bfff6a010506e41b966e51b916e61b996e69b9b6e5db9d6e71b9e6e81b9f6e85ba36ea9ba46e95ba64145babfffda856ea5ba86e89bb06e9dbac6eb9bad6ec5bb36ebdbb56ec9bb46eddbb66eedbb96ee1bba6ef5bbf6ef1bc26ef9a87623167a51c92634148e4130c0a1f20385fd0fb01db6a25bc6fffdbc46f01bc16f1dbc36f15bc86f29bcb6f25bcc6f3dbcd6f49bd36f39bd06f51bd16f5bfff6a19bd56f69bd76f61bd96f85bdc6f7dbdd6f6dbde6f81be56f89be36f91be66fa5be86f9dbeb6fa9bef6fc1bec6fb5bf56a2988d59f147449a5058391cc362894814180c3f207854606fbbfff59c1bf16fcdbf26fd9bf46fe1bf96fe9bfb6fddbfc6ff5bfe6ffdc027001c037005c0851e9c0459effff7019c057025c077029c0e702dc0c7035c0f7041c11704dc147055c167049c1c7065c18705dc1a706dc1d707da8b6201672518525040fce2e3074a0c1fec5ea0f641c87079c21fffda7d7089c207091c25709dc2370a1c2d70a9c2c70adc2670a5c2e70bdc3070cdc3170c9c346a31c3670d7fff70e1c3770f1c3f70edc3d70e5c3a70f9c457105c42710dc407111c487129c46711dc4d712dc507131c4969f986d597144b48e90293860c0727d87e517503c306c988ffffda8d713d8827139c527145c53715dc547155c587159c5c7165c5e717dc607175c5a716dc62fffda8e62498837185c647195c6d7199c63719dc6871a5c6c71adc6a71bdc7271b9c7371d1c7071c5c7e71ddc7571edc7671f1a8f623968d51f126b4168e4930e0a2720586050fd01e3fffdc7f7201c7d7205c82720dc877221c867229c857211c89722dc8c724dc8f7239c907249c947245c98fffdcee73c1cef73d1cf173c9cf373ddcf873d9cf573edd0673e5cfa73f5cfe73fdcfc7401d017425d077409d08740dc966a4589059f947049910533908c31288080f17f83ed0771c97742ffff7429a907431d057435d0e7441d11743dd127451d137459d177455d1a7465d187471d1d6a6bfff7481c957479d1f748dd227491d257499d2c7485d2874a5d2774add2a74b5d2e74d1d2f74c1d3174d5d3374d9d377265a98624567d51f926d4170e4b30e8a2920606070fd81e5fffdd3b7269d3874e5d3d74f1d3a7519d4174fdd3e7501d447509d47750dd457529d48752dd4c7535d4f726ffff7541d4e754dd517549d557559d577551d597569d5b7561d5d7579d5f7571d61758dd647589d65759dd6675a1c9c6a4989359fd471498104f38f8c2d287080b17e83e90761ca975b1d6b75a5d6d75a9d6e75bdd73fffdd7175c9d7075d5d7475d9d7975edd7875e9d7c75fdd7dfffdc9d7605d84760dd82761dd857601d8675f9d897621d8b7629d8d7631d907645d92764dd94763dd957661d977659d99727da93625168351f526c416ce4a30e4a28205c6060fd41e46271d9c766bfff766dd9f7675da17679da07689da876a5da3769ddaa76b1dab7699da476b5dae76bd89efffddb176c1db276e5db376d1dba76d9db776eddb576e1dc076f5dbe770ddbf7705dc27719dc57711dc97721dc7772dca06a758a05a1147f49b905d3930c3b28a881918203f7079bfff5a098977729dcd773ddcc7739dd07755dd77751dd67749dd17775dda7765ddb7761ddc7779de0625568efffdddf7789de37791de57799de777a1de177a5dec77added77c5def77c1dee77cddf277d1df577e9df677e1dfc72b9a99625968651cd2664154e4430cca2220446000fbc1defffdc9e77dddf977eddff77f9e027801e057811e037821e06781de09782de0a7835e0e783de0c7847fff72a9e107849e16784de15785de197851e1f77f5e1b7869e1e7875e1c7885e227881e237899e24789de2878a9e2b78b1ca36a718a15a3d48149c105f3938c3d28b081b18283f907a1a94fffdca17895e2e78a5e3178b5e3278c1e3378d9e3478e5e3578e1e3b78f1e3778e9e4078f9e3d6a6dca278fffff7905e43791de427915e447921e49792de4c7939e4d7941e4a7945e4f7949e557951e537965e5a795de5e7295a95621167351892514100e2f3078a0d1ff05eb0f681c9fffde58797de62798df017991e657bfde607999f007c09f047c0de697c15f067c21f097c1df0a7c51e61fffdf0c7c2df0d7c39f1a7c41f127c45f167c5df197c6df1e7c7df1c7c61f207c75f237c95f227c91f277ca1f29799dcab6a798995a4d48249c5060393cc3e28b481c182c3fa07a5f21fffdf2b7cb5f2e7cbdf307cc5f327cd5f337cd1f367ce1f397cedf377ce9f3c7cf9f3f7d11f42fffdf407d19f477d15f497d2df4c7d29f4d7d21f517d39f537d5df507d65f527d55f5c7d3df567d79f5b7d81f5f7d75e6872b1a9f627d690520126f4178e4d30f0a2b20686090fe01e779abfff6159f637d85f627d95f647d9df667da1f697db1f737db5f6a7db9f707dd1f727dd9f757ddd8a37de1e6c7de5f7afffdf7f7df1f7b7e05f7d7df9f857e11f807e25f837e31f8d7e1df8b7e3df8a7e4df917e51f8e79b5c7869a1857591943548910133808bf127807cf16f83ad0673fff5a05aa072c1e6b7e49e6e79c9f957e59f907e69f9b7e5dfa07e61f9e7e85f9c7e8dfa77e89fa46a89691fffde7079d5cad7ea5e717e95fa67ea9fa87eadfac7eb9fad7ec9faf7ec5fb57ee1fb97ecdfb77ef1fbd7ee9e7672bdaa3626968551dd2674158e4530d0a2320486010fc01df79ddfbbfffdfbe7efdfc279e1fc07f0dfc17f15fc67f3dfc87f25fca7f11fcc7f39fd07f45fd27f51e7979bffff7f5dfd67f65fdc7f4dfd57f69fd87f7dfdb7f75fc77ec1f997e09f6b7d51f3d7c99f0f7f8dfe07f79fe579f1cb36a998985a1d4754995054390cc32288481017fc3ee0777fff7f85e7a7f99fe77fa1fea7fb1fef7fb5feb7fa5ff67fb9ff07fd1ff57fc9ff37fc5ff78442321fffde8c7fe20007fea0017ff1ffe7ff600280120037ffe005801a007802200c802a3238026127803a00d8ce6016802de7b72d5aa56289692520d2724184e5030fca2e207460c0fec1eafffe00f6296011804e015805201a8062017806e01c806601d80aa021808e01e808201f808a02680918a4fffe02580ae02880b203380c202e80c60298049ffb7f91fcd7ed9f9f7e21f717d69f437cb1f1580b6112855603279f5cb16abd8a75a5148549d10633948c4128c081f18383fd07b3fff6a85e7e7a35c8d80be03680de03480e611580e211180d603b84a213f85023228c9233a8cee325fffdaa779fde8e72ca03a80f2042810e0448106045845a129850e12b84fa3388cf234f812233e8c9e0468d42144811de8072d1aa4629969552112734188e513100a2f207860d0ff01ebfffdcb672e204a812604b813604f813204e8142051814a053815a054850a0588452057855a15784b3fff72e9cb7816605a816e11a817a05f844e05c817611b84661c8845e1188476159857214184aa11c847a35385ba0607a15cb96ac18aa5a6548849dd0663954c4428cc822184440007bffff6acde56730206180fde5c796e0638482065847e122848612f84b612584ba131852e14784ce1346adffff7a41e927a3dcbb8192137818a066819e13084ca13584da14584f2138852614c851a14d84e61488d4615881c9e917305ab162a169752192754190e533108a31208060f0ff81edfffe074729207081be14a7a4e14f853a153854215a856e15d857a15f8d561618dfa3528d9a3958e01cbc7a5207dfffe0718582075859216c859e16285aa170860e16d866a1b18d9e36c8dba3578d02329859636887260737a59ca86a5d88659d5464494d04238c4c20283c7fe17b43dc072daa8fffde9772f9e9981a206a858e16f85c617685ca173859a17785e217485d618185ea19c8616224fffdcc26aa5e837a5607685f617985ee18481de17e85f2188867a186861e1898632190862a191862e18e8e5219b81e5e987315ab262ad69a5225278419ce563114a34208c61210041f0fffe18d864e192863e195867e19886821a4869619d86ca1b48e5a1a1868e37d8daa3698e625338e6a1a2fffe194869a1a9869e1a886aa1b686ae1b386b21b5877e1ca872e3818e5e37f8dae3548cf632694e63ab87820787a6dcca6ad18ac5a6d48a49e5068395cc4628d4824184c40207c5e9cfffdca67a7a07a821e07c820a08686be1b786e21b986ee1c086fe1ba86f61bc86fa53487061c2730e06b7a6bfff7a8e07b82221c381fa089871a1cc87361ce873e1d187421d487561d3875e1d6874a5328eb21f68229ea5729da966215674518d2524104e30307ca0e1ff45ec0f6c1cafffde9d80f5ea78eba1da822e1d9878e1e8878a1d887923838e165508eb63c48f0a3af8f6654a9525ea6fffdeaa81021e58786080879e1e68d6e1e987aa1ec8dca32d8f163b08e66389952e5608d1253695363e187ae08c7aa1cc46ad98a95a6148749d90653950c4328c882118403ff07b9688fffdaaa7a92090823609d7aa61ee87b61ef87de1f087e21fb959e1f987f257887fa57b963e577fffdaba5a25eab8249e82823e1fd82461f187ea2008842201883e5d3883620e8846579958e54c94d65918f6a2268281ebb7339ab862b5696522d27a41a4e58311ca362094614100c1f27ab3fff7af2093828a09e827e20287fe2038812207881a20588aa57e884a2279642592969e5619697fff81b5ead7abe0a1825a0a788a21f488a6232882e22b8ca221388ba231889659595ea564955653e96a63c388d60b47ae9ccb6ad58af5a7148d49f106b3968c4928e0827185840507d3fff6ae5eae885debe828e22c88b623d88be3b188c223388d23b388ee3c88e0a3c68f723db8f763e5fffdabc7a05ebf88f20a588fa23f8906240890e242891e2448f7a3ca8ed239d8e1a36f8d623418caa5a88f8a2488291ec1731dac862dd69e525528441cce623144a4020bc61e10341fcfffdeb07acdcc687760aa8252245892a246958a253894a25489aa59a8cc233f960e5b196fa5a6963bfff7331ed27a1a0b68342214895a255895e259896232b8dc2269975226b96aa59395f2565953a53796b24098a020b57ac5cd96b318bb5aa94994a210773998c5529108331888411080232e82dffff82e24078f1ded18f3a40d902a5bd8f2e40891ea40f96fe41097025d69812603976a5bcfffdebd82e635689b63b282f236d8d0a3848d1e3c9902e39b8f7e5d797065ad965a57f95a255194ea60691ee26f8339ed37321ac962e16a7525928541d0e633148a4120c061f10381fd81ba08efffe099829a06982ae09582a20ba82a60ac82ee0be82b60af83060e282f60cb82fe0e38393fff83a20cc83020ae825e08381b205580fa0278041ff97f89fcb7ed1f9d7e19f6f7d61f417ca9f13980639c8a620e57a7dcd76b198b55a914934a090713980c4f28f882d187040b07e9e87fffdabb839e2088312215886a21b8dce56c886239e885a5d8970e3a397be5df97b65d597ae5eafffdabe7b560cd83a6219887e249896a26e908625b903a60590e25d9970a5ab965257d959a54f94e25ee913e28283f1e887369aca62e56a8525d28641d4e64314ca4220c4620103c1fefffe22251e20c388da21e887621c892e27488e624c89b227089c627289ce2858a122818a0e2868a1e289fffd47683162b08a6628889d625c893e238888620a87ce1dc87161ae865e18085a615284ee124976e47c8b1a0ea7b5dcc96afd8ae5a7548c49ed06a3964c4828dc826185440407cde89733609889dbfff8a2e2978ede29b8d163d18a7e3cc9156454914e4529146450919a44e913644c736ffff8935eb48a720ec8abe47e897640c90d641e904e2b28f9a3cf8ee23a08e2a3758d723488cc660291622c78399ed6733dac162c169f523927d41b0e5b3128a3920a061710181f5fffe250899a0cf8992263898a2618a9625f897a27b8a2a2a089e629e8a762c98b8229a8b7a2dd8a8a2e1fffe0d28b162ae8a9a28d89e2260894623a888e20c87d61de871e1b0866618285ae15484f612697c64638b720eb7b51cd06af58b25a8549049fd06e3974c4c28ec82a186440807de436fffe4146aae439910607f90de43a90f25ec90ee43d90fa5f0981e60998d263398ca63198c262ffffe3596ab63b58e1e3e0821247d9046456907e3d290fe60b97d25dd971a5af966258195aa55394f2635919230a83e5ec47371acb62e96a6526128741d8e653150a4320c862110401ff89fe26789f7fff8a3227789ea2a18ac628e8ad62b38ad22fc8ada2fa8be62f88bde2f68bd62f48bce30dfffe2df8b222b78a9228f89f2265893a237888220987ca1db87121ad865a17f85a215184ea123982247f8c020ef7b61cd36b098b15a8148f49f906d3970c4b28e8829186040707dbfff6b01ea07a860c283462ca8ae22cd8d7a5c48b2e6228d7e5f2987e61e987661c986e61a9866618fffdac37b0a0c68ae5e84834e2cc89a22e5908e63691a260e97de5e097265b2966e58495b655694fe620920230f83f9ed97375ace62f56a9526d28a41e4e68315ca4620d4624104c20271ebfff8269e8a82722a38fa227e8a9e637994a2a89942376993a64d993264b992a6499922647991bfff7b020d58b3e2bb71e609b8a422e2919642098e6624983e5f697865ca96ce59c961656e955e540994e4828c2e0fa7b6dcd86b1d8b65a954944a0d0723984c5028fc82e187440c07ee3a18352422909242590abfff909a5f8989669790a2695909e6939a4a6269a4268f9a3a63b9a3268bfffe3ba835a3a48e32416910a4849166467995263c98a261197ea5e397225b5967a58795c2559950a69190ae30e83f5ec37379acd62f16ab526928941e0e673158a4520d06231048201fffe0ed83fe2ce8b4a2d18e363ff8b4e3fd8ff22d08f8e3f98fe23f78fda3f58fd23f38fca3f18fc3fff83ba2e3831e2c18bee292920646a915e44090a64128b523e48f363b68e7e3888dc635a8d0e32c98fe3fb8c4610079cdce16b418bf5ab149d4a3107b39a8c59292083718984150813fff8361cd183c60f08aaa42e90b62ab91c246f91ba46d91b246b92be46992b64ac92ae48592a64a8fffdcd2835e0c883ce2e68bfa48991ce45b911242f905e4008fa63d38eee3a58e3a3778d823498cca63d92ba310840dedc7389ad163016ae527928d41f0e6b3168a4920e062710582055a2e0dbfffe2ac836a2ba97322bd99ae66a99a62e4999e3bc9996664998e6629986660997e65e99756af83cbfff8b562bc8c561049a5a29492ce65198ea62398325f5977a5c796c2599960a56b955253d99a24458b9e0df7b15cbd6ab189b5a2947949a10573918c35289081318083f10781eb6fffe2be8bae2e9906245c91ca30c921e486927249b920e4999262497925a4959252493924a491fffdeb58baa2d88b0a4b08bfe48891c645a910e42c90563fa8f9e3d08ee63a28e2e3748d763468cbe66d926a3128405edf737dad363096b1528128f41f8e6d3170a4b20e86291060207fffdec88ab60de8aa60c9995a2d69a6268d98366c49b0e3ea9b066c09afe6be9af66bc9aee6ba9ae5eda8c0bfff832a0fb8c5e2919a664a099b265598fa62798425f9978a5cb96d259d961a56f95625419b224aa8bb20dc7b19cbf6ab989d5a3147b49a90593920c37289881518103f3078bfff7b2a2d983662d78bb669a9b1a6f59bd26f39bca6f191766ef9bba6ed9bb26eb9baa6e99ba26e7fffe3017b1e2da83826c28a5a69492c6666993e638988660a97ce5dc97165ae965e58095a655294ee6f092763138409ede7381acf62f96ad527128b41e8e693160a4720d862510502037b27fff91d22fd83d23039a126839a0a6819a0267f99fa67d99f267b99ea67999e267799da67599d3fff7b823049bda2bf9b1e0f59a724b299ba6579902629984a5fb97925cd96da59f9622571956a5439a1649e8c521057b2dce36b498c15ac149f4a3907d39b0c5b292883918a04170819cd4fffdee18b6e0f692de4e693964e4938e4e293864e0937e4de93764dc936e4da93664d8935e4d67393fff7b362f0841a4b5927e48b91e2461911a43390724018fba3d78f023a98e4a37b8d9234d8cda6f8939e30883ddee27355ac462cd6a2524528041bce5e3134a3c20ac61a10241f8fffe40582c62c383764d0933e4ce8ffa4cc932e4ca93264c8931e4c693164c4930e4c293064c092fffff8c160e193a20b392da4a1922a475917a44790c2419900a3eb8f523bd8e9a38f8de23618d2a3339a6e4cd8c621077b31ce56b518c35ac94a14a4107f39b8c5d293083b18a841908224b4fffe4b992e24ba9b2a6c99bde7239c8a6c59c8271f9c7a71d9c7271b9c6a7199c627179c5a715fffe44a92326fb93466cd928a69f9a22671996a64398b261597fa5e797425b9968a58b95d255d951a72492f63198421eb27399ad563116b352892914200e6f3178a4d20f062b1068209fffe2959ada29382066b39aca6b19ac26af9aba6ad9ab26ab9aaa6a99aa26a79a9a6a59a926a39a8bfff9c862e89be62c09b2e0859a7668699be658990662a984e5fc97965ce96de5a09626572956e5449ad248f8c5a1097b75ce76b598c55ad14a34a4908139c0c5f293883d18b041b082bfff929a3078c1a4a394564d4944e5129446510943e50e943650c942e50a9426508941e50694165048c6bfff8bba4e9934a4bb929248d91da45f9122431906a4038fb23d58efa3a78e423798d8a34b8cd2725945230983e1ee37359ac562d16a3524928141c0e5f3138a3d20b061b10281f9fffdeb87addee47b99ee57be1ef77bd9ef57bd1ef37bc9ef17bc1eef7bb9eed7bb1eeb7ba9ee97ba3fff7b9decf7ae5ea27a2de747975e4678bde187805dea774ddbc7695d8e75ddd607525d32746dd049c9a4eb8c6e10a7be5ce86b5d8c65ad54a44a4d08239c4c60293c83e18b441c082ffff9409ece94024ff93fa4fd93f24fb93ea4f993e24f793da4f593d24f393ca4f193c24ef93ba4edfffe5167b424ea934e4bc929648e91de4609126432906e4048fb63d68efe3a88e4637a8d8e34c8cd6727940631c842defa73a5ad8631d6b65295294420ce723184a5020fc62e107420cfffe2f19c4a2ef9c4270f9c3a70d9c3270b9c2a7099c227079c1a7059c127039c0a7019c026ff9bfbfff9ca62f29bf62c49b3e6b89a8668a99ce65c991662e985e60097a65d296ee5a49636576957e5489c525188c7a10d7bf1ceb6b698c95ae14a74a5908539d0c63294884118c041f083a6e6fffe6e482c26e29b866e09b7e6de9b766dc9b6e6da9b666d89b5e6d69b566d49b4e6d29b466d0fffe7289c466fa82ca6cc9ad669e9a1e670996664298ae61497f65e6973e5b8968658a95ce55c95166e3945e31d8431efb73a9ad963216b752992954210e733188a51210062f107820dfffe51994be52e94b652c94ae52a94a6528949e5269496524948e5229486520947e51e947651c946ffff946a50393b24d592fa4a79242479918a44b90d241d901a3ef8f623c18eaa3938df23658d3a3379cae5318c8210f7bf9ced6b718cb5ae94a94a6108739d8c65295084318c84210842742fffe7409cfe73e9cf673c9cee73a9ce67389cde7369cd67349cce7329cc67309cbe72e9cb672cfffe72a9c4e6fc9b966ce9ade6a09a26672996e64498b661697fe5e897465ba968e58c95d655e951e74194c231f8439efd73b1adb63296b952a12974218e753190a532108631108020f
open Friedland.Binary.PivotSteps
def mask := geometric 10051 10400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n81 := eval% (catRows 10051 (row 19 23 23 P) 81 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n81eq : catRows 10051 (row 19 23 23 P) 81 0 = block0n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block81n81 := eval% (catRows 10051 (row 19 23 23 P) 81 81)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block81n81eq : catRows 10051 (row 19 23 23 P) 81 81 = block81n81 := by decide +kernel
def block0n162 := block0n81 + (block81n81 <<< 814131)
theorem block0n162eq : catRows 10051 (row 19 23 23 P) 162 0 = block0n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 0 block0n81 block81n81 block0n81eq block81n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block162n81 := eval% (catRows 10051 (row 19 23 23 P) 81 162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block162n81eq : catRows 10051 (row 19 23 23 P) 81 162 = block162n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block243n82 := eval% (catRows 10051 (row 19 23 23 P) 82 243)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block243n82eq : catRows 10051 (row 19 23 23 P) 82 243 = block243n82 := by decide +kernel
def block162n163 := block162n81 + (block243n82 <<< 814131)
theorem block162n163eq : catRows 10051 (row 19 23 23 P) 163 162 = block162n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 162 block162n81 block243n82 block162n81eq block243n82eq
def block0n325 := block0n162 + (block162n163 <<< 1628262)
theorem block0n325eq : catRows 10051 (row 19 23 23 P) 325 0 = block0n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 0 block0n162 block162n163 block0n162eq block162n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block325n81 := eval% (catRows 10051 (row 19 23 23 P) 81 325)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block325n81eq : catRows 10051 (row 19 23 23 P) 81 325 = block325n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block406n81 := eval% (catRows 10051 (row 19 23 23 P) 81 406)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block406n81eq : catRows 10051 (row 19 23 23 P) 81 406 = block406n81 := by decide +kernel
def block325n162 := block325n81 + (block406n81 <<< 814131)
theorem block325n162eq : catRows 10051 (row 19 23 23 P) 162 325 = block325n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 325 block325n81 block406n81 block325n81eq block406n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block487n81 := eval% (catRows 10051 (row 19 23 23 P) 81 487)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block487n81eq : catRows 10051 (row 19 23 23 P) 81 487 = block487n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block568n82 := eval% (catRows 10051 (row 19 23 23 P) 82 568)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block568n82eq : catRows 10051 (row 19 23 23 P) 82 568 = block568n82 := by decide +kernel
def block487n163 := block487n81 + (block568n82 <<< 814131)
theorem block487n163eq : catRows 10051 (row 19 23 23 P) 163 487 = block487n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 487 block487n81 block568n82 block487n81eq block568n82eq
def block325n325 := block325n162 + (block487n163 <<< 1628262)
theorem block325n325eq : catRows 10051 (row 19 23 23 P) 325 325 = block325n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 325 block325n162 block487n163 block325n162eq block487n163eq
def block0n650 := block0n325 + (block325n325 <<< 3266575)
theorem block0n650eq : catRows 10051 (row 19 23 23 P) 650 0 = block0n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 0 block0n325 block325n325 block0n325eq block325n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block650n81 := eval% (catRows 10051 (row 19 23 23 P) 81 650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block650n81eq : catRows 10051 (row 19 23 23 P) 81 650 = block650n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block731n81 := eval% (catRows 10051 (row 19 23 23 P) 81 731)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block731n81eq : catRows 10051 (row 19 23 23 P) 81 731 = block731n81 := by decide +kernel
def block650n162 := block650n81 + (block731n81 <<< 814131)
theorem block650n162eq : catRows 10051 (row 19 23 23 P) 162 650 = block650n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 650 block650n81 block731n81 block650n81eq block731n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block812n81 := eval% (catRows 10051 (row 19 23 23 P) 81 812)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block812n81eq : catRows 10051 (row 19 23 23 P) 81 812 = block812n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block893n82 := eval% (catRows 10051 (row 19 23 23 P) 82 893)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block893n82eq : catRows 10051 (row 19 23 23 P) 82 893 = block893n82 := by decide +kernel
def block812n163 := block812n81 + (block893n82 <<< 814131)
theorem block812n163eq : catRows 10051 (row 19 23 23 P) 163 812 = block812n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 812 block812n81 block893n82 block812n81eq block893n82eq
def block650n325 := block650n162 + (block812n163 <<< 1628262)
theorem block650n325eq : catRows 10051 (row 19 23 23 P) 325 650 = block650n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 650 block650n162 block812n163 block650n162eq block812n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block975n81 := eval% (catRows 10051 (row 19 23 23 P) 81 975)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block975n81eq : catRows 10051 (row 19 23 23 P) 81 975 = block975n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1056n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1056)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1056n81eq : catRows 10051 (row 19 23 23 P) 81 1056 = block1056n81 := by decide +kernel
def block975n162 := block975n81 + (block1056n81 <<< 814131)
theorem block975n162eq : catRows 10051 (row 19 23 23 P) 162 975 = block975n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 975 block975n81 block1056n81 block975n81eq block1056n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1137n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1137n81eq : catRows 10051 (row 19 23 23 P) 81 1137 = block1137n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1218n82 := eval% (catRows 10051 (row 19 23 23 P) 82 1218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1218n82eq : catRows 10051 (row 19 23 23 P) 82 1218 = block1218n82 := by decide +kernel
def block1137n163 := block1137n81 + (block1218n82 <<< 814131)
theorem block1137n163eq : catRows 10051 (row 19 23 23 P) 163 1137 = block1137n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 1137 block1137n81 block1218n82 block1137n81eq block1218n82eq
def block975n325 := block975n162 + (block1137n163 <<< 1628262)
theorem block975n325eq : catRows 10051 (row 19 23 23 P) 325 975 = block975n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 975 block975n162 block1137n163 block975n162eq block1137n163eq
def block650n650 := block650n325 + (block975n325 <<< 3266575)
theorem block650n650eq : catRows 10051 (row 19 23 23 P) 650 650 = block650n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 650 block650n325 block975n325 block650n325eq block975n325eq
def block0n1300 := block0n650 + (block650n650 <<< 6533150)
theorem block0n1300eq : catRows 10051 (row 19 23 23 P) 1300 0 = block0n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 0 block0n650 block650n650 block0n650eq block650n650eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1300n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1300n81eq : catRows 10051 (row 19 23 23 P) 81 1300 = block1300n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1381n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1381)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1381n81eq : catRows 10051 (row 19 23 23 P) 81 1381 = block1381n81 := by decide +kernel
def block1300n162 := block1300n81 + (block1381n81 <<< 814131)
theorem block1300n162eq : catRows 10051 (row 19 23 23 P) 162 1300 = block1300n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 1300 block1300n81 block1381n81 block1300n81eq block1381n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1462n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1462)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1462n81eq : catRows 10051 (row 19 23 23 P) 81 1462 = block1462n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1543n82 := eval% (catRows 10051 (row 19 23 23 P) 82 1543)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1543n82eq : catRows 10051 (row 19 23 23 P) 82 1543 = block1543n82 := by decide +kernel
def block1462n163 := block1462n81 + (block1543n82 <<< 814131)
theorem block1462n163eq : catRows 10051 (row 19 23 23 P) 163 1462 = block1462n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 1462 block1462n81 block1543n82 block1462n81eq block1543n82eq
def block1300n325 := block1300n162 + (block1462n163 <<< 1628262)
theorem block1300n325eq : catRows 10051 (row 19 23 23 P) 325 1300 = block1300n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 1300 block1300n162 block1462n163 block1300n162eq block1462n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1625n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1625)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1625n81eq : catRows 10051 (row 19 23 23 P) 81 1625 = block1625n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1706n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1706)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1706n81eq : catRows 10051 (row 19 23 23 P) 81 1706 = block1706n81 := by decide +kernel
def block1625n162 := block1625n81 + (block1706n81 <<< 814131)
theorem block1625n162eq : catRows 10051 (row 19 23 23 P) 162 1625 = block1625n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 1625 block1625n81 block1706n81 block1625n81eq block1706n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1787n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1787)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1787n81eq : catRows 10051 (row 19 23 23 P) 81 1787 = block1787n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1868n82 := eval% (catRows 10051 (row 19 23 23 P) 82 1868)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1868n82eq : catRows 10051 (row 19 23 23 P) 82 1868 = block1868n82 := by decide +kernel
def block1787n163 := block1787n81 + (block1868n82 <<< 814131)
theorem block1787n163eq : catRows 10051 (row 19 23 23 P) 163 1787 = block1787n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 1787 block1787n81 block1868n82 block1787n81eq block1868n82eq
def block1625n325 := block1625n162 + (block1787n163 <<< 1628262)
theorem block1625n325eq : catRows 10051 (row 19 23 23 P) 325 1625 = block1625n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 1625 block1625n162 block1787n163 block1625n162eq block1787n163eq
def block1300n650 := block1300n325 + (block1625n325 <<< 3266575)
theorem block1300n650eq : catRows 10051 (row 19 23 23 P) 650 1300 = block1300n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 1300 block1300n325 block1625n325 block1300n325eq block1625n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1950n81 := eval% (catRows 10051 (row 19 23 23 P) 81 1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1950n81eq : catRows 10051 (row 19 23 23 P) 81 1950 = block1950n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2031n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2031)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2031n81eq : catRows 10051 (row 19 23 23 P) 81 2031 = block2031n81 := by decide +kernel
def block1950n162 := block1950n81 + (block2031n81 <<< 814131)
theorem block1950n162eq : catRows 10051 (row 19 23 23 P) 162 1950 = block1950n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 1950 block1950n81 block2031n81 block1950n81eq block2031n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2112n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2112)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2112n81eq : catRows 10051 (row 19 23 23 P) 81 2112 = block2112n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2193n82 := eval% (catRows 10051 (row 19 23 23 P) 82 2193)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2193n82eq : catRows 10051 (row 19 23 23 P) 82 2193 = block2193n82 := by decide +kernel
def block2112n163 := block2112n81 + (block2193n82 <<< 814131)
theorem block2112n163eq : catRows 10051 (row 19 23 23 P) 163 2112 = block2112n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 2112 block2112n81 block2193n82 block2112n81eq block2193n82eq
def block1950n325 := block1950n162 + (block2112n163 <<< 1628262)
theorem block1950n325eq : catRows 10051 (row 19 23 23 P) 325 1950 = block1950n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 1950 block1950n162 block2112n163 block1950n162eq block2112n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2275n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2275)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2275n81eq : catRows 10051 (row 19 23 23 P) 81 2275 = block2275n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2356n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2356)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2356n81eq : catRows 10051 (row 19 23 23 P) 81 2356 = block2356n81 := by decide +kernel
def block2275n162 := block2275n81 + (block2356n81 <<< 814131)
theorem block2275n162eq : catRows 10051 (row 19 23 23 P) 162 2275 = block2275n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 2275 block2275n81 block2356n81 block2275n81eq block2356n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2437n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2437)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2437n81eq : catRows 10051 (row 19 23 23 P) 81 2437 = block2437n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2518n82 := eval% (catRows 10051 (row 19 23 23 P) 82 2518)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2518n82eq : catRows 10051 (row 19 23 23 P) 82 2518 = block2518n82 := by decide +kernel
def block2437n163 := block2437n81 + (block2518n82 <<< 814131)
theorem block2437n163eq : catRows 10051 (row 19 23 23 P) 163 2437 = block2437n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 2437 block2437n81 block2518n82 block2437n81eq block2518n82eq
def block2275n325 := block2275n162 + (block2437n163 <<< 1628262)
theorem block2275n325eq : catRows 10051 (row 19 23 23 P) 325 2275 = block2275n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 2275 block2275n162 block2437n163 block2275n162eq block2437n163eq
def block1950n650 := block1950n325 + (block2275n325 <<< 3266575)
theorem block1950n650eq : catRows 10051 (row 19 23 23 P) 650 1950 = block1950n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 1950 block1950n325 block2275n325 block1950n325eq block2275n325eq
def block1300n1300 := block1300n650 + (block1950n650 <<< 6533150)
theorem block1300n1300eq : catRows 10051 (row 19 23 23 P) 1300 1300 = block1300n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 1300 block1300n650 block1950n650 block1300n650eq block1950n650eq
def block0n2600 := block0n1300 + (block1300n1300 <<< 13066300)
theorem block0n2600eq : catRows 10051 (row 19 23 23 P) 2600 0 = block0n2600 :=
  PivotSteps.join 10051 (row 19 23 23 P) 1300 1300 0 block0n1300 block1300n1300 block0n1300eq block1300n1300eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2600n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2600)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2600n81eq : catRows 10051 (row 19 23 23 P) 81 2600 = block2600n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2681n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2681n81eq : catRows 10051 (row 19 23 23 P) 81 2681 = block2681n81 := by decide +kernel
def block2600n162 := block2600n81 + (block2681n81 <<< 814131)
theorem block2600n162eq : catRows 10051 (row 19 23 23 P) 162 2600 = block2600n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 2600 block2600n81 block2681n81 block2600n81eq block2681n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2762n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2762)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2762n81eq : catRows 10051 (row 19 23 23 P) 81 2762 = block2762n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2843n82 := eval% (catRows 10051 (row 19 23 23 P) 82 2843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2843n82eq : catRows 10051 (row 19 23 23 P) 82 2843 = block2843n82 := by decide +kernel
def block2762n163 := block2762n81 + (block2843n82 <<< 814131)
theorem block2762n163eq : catRows 10051 (row 19 23 23 P) 163 2762 = block2762n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 2762 block2762n81 block2843n82 block2762n81eq block2843n82eq
def block2600n325 := block2600n162 + (block2762n163 <<< 1628262)
theorem block2600n325eq : catRows 10051 (row 19 23 23 P) 325 2600 = block2600n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 2600 block2600n162 block2762n163 block2600n162eq block2762n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2925n81 := eval% (catRows 10051 (row 19 23 23 P) 81 2925)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2925n81eq : catRows 10051 (row 19 23 23 P) 81 2925 = block2925n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3006n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3006)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3006n81eq : catRows 10051 (row 19 23 23 P) 81 3006 = block3006n81 := by decide +kernel
def block2925n162 := block2925n81 + (block3006n81 <<< 814131)
theorem block2925n162eq : catRows 10051 (row 19 23 23 P) 162 2925 = block2925n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 2925 block2925n81 block3006n81 block2925n81eq block3006n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3087n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3087)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3087n81eq : catRows 10051 (row 19 23 23 P) 81 3087 = block3087n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3168n82 := eval% (catRows 10051 (row 19 23 23 P) 82 3168)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3168n82eq : catRows 10051 (row 19 23 23 P) 82 3168 = block3168n82 := by decide +kernel
def block3087n163 := block3087n81 + (block3168n82 <<< 814131)
theorem block3087n163eq : catRows 10051 (row 19 23 23 P) 163 3087 = block3087n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 3087 block3087n81 block3168n82 block3087n81eq block3168n82eq
def block2925n325 := block2925n162 + (block3087n163 <<< 1628262)
theorem block2925n325eq : catRows 10051 (row 19 23 23 P) 325 2925 = block2925n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 2925 block2925n162 block3087n163 block2925n162eq block3087n163eq
def block2600n650 := block2600n325 + (block2925n325 <<< 3266575)
theorem block2600n650eq : catRows 10051 (row 19 23 23 P) 650 2600 = block2600n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 2600 block2600n325 block2925n325 block2600n325eq block2925n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3250n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3250)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3250n81eq : catRows 10051 (row 19 23 23 P) 81 3250 = block3250n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3331n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3331n81eq : catRows 10051 (row 19 23 23 P) 81 3331 = block3331n81 := by decide +kernel
def block3250n162 := block3250n81 + (block3331n81 <<< 814131)
theorem block3250n162eq : catRows 10051 (row 19 23 23 P) 162 3250 = block3250n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 3250 block3250n81 block3331n81 block3250n81eq block3331n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3412n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3412)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3412n81eq : catRows 10051 (row 19 23 23 P) 81 3412 = block3412n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3493n82 := eval% (catRows 10051 (row 19 23 23 P) 82 3493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3493n82eq : catRows 10051 (row 19 23 23 P) 82 3493 = block3493n82 := by decide +kernel
def block3412n163 := block3412n81 + (block3493n82 <<< 814131)
theorem block3412n163eq : catRows 10051 (row 19 23 23 P) 163 3412 = block3412n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 3412 block3412n81 block3493n82 block3412n81eq block3493n82eq
def block3250n325 := block3250n162 + (block3412n163 <<< 1628262)
theorem block3250n325eq : catRows 10051 (row 19 23 23 P) 325 3250 = block3250n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 3250 block3250n162 block3412n163 block3250n162eq block3412n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3575n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3575n81eq : catRows 10051 (row 19 23 23 P) 81 3575 = block3575n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3656n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3656n81eq : catRows 10051 (row 19 23 23 P) 81 3656 = block3656n81 := by decide +kernel
def block3575n162 := block3575n81 + (block3656n81 <<< 814131)
theorem block3575n162eq : catRows 10051 (row 19 23 23 P) 162 3575 = block3575n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 3575 block3575n81 block3656n81 block3575n81eq block3656n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3737n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3737)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3737n81eq : catRows 10051 (row 19 23 23 P) 81 3737 = block3737n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3818n82 := eval% (catRows 10051 (row 19 23 23 P) 82 3818)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3818n82eq : catRows 10051 (row 19 23 23 P) 82 3818 = block3818n82 := by decide +kernel
def block3737n163 := block3737n81 + (block3818n82 <<< 814131)
theorem block3737n163eq : catRows 10051 (row 19 23 23 P) 163 3737 = block3737n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 3737 block3737n81 block3818n82 block3737n81eq block3818n82eq
def block3575n325 := block3575n162 + (block3737n163 <<< 1628262)
theorem block3575n325eq : catRows 10051 (row 19 23 23 P) 325 3575 = block3575n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 3575 block3575n162 block3737n163 block3575n162eq block3737n163eq
def block3250n650 := block3250n325 + (block3575n325 <<< 3266575)
theorem block3250n650eq : catRows 10051 (row 19 23 23 P) 650 3250 = block3250n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 3250 block3250n325 block3575n325 block3250n325eq block3575n325eq
def block2600n1300 := block2600n650 + (block3250n650 <<< 6533150)
theorem block2600n1300eq : catRows 10051 (row 19 23 23 P) 1300 2600 = block2600n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 2600 block2600n650 block3250n650 block2600n650eq block3250n650eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3900n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3900n81eq : catRows 10051 (row 19 23 23 P) 81 3900 = block3900n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3981n81 := eval% (catRows 10051 (row 19 23 23 P) 81 3981)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3981n81eq : catRows 10051 (row 19 23 23 P) 81 3981 = block3981n81 := by decide +kernel
def block3900n162 := block3900n81 + (block3981n81 <<< 814131)
theorem block3900n162eq : catRows 10051 (row 19 23 23 P) 162 3900 = block3900n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 3900 block3900n81 block3981n81 block3900n81eq block3981n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4062n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4062)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4062n81eq : catRows 10051 (row 19 23 23 P) 81 4062 = block4062n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4143n82 := eval% (catRows 10051 (row 19 23 23 P) 82 4143)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4143n82eq : catRows 10051 (row 19 23 23 P) 82 4143 = block4143n82 := by decide +kernel
def block4062n163 := block4062n81 + (block4143n82 <<< 814131)
theorem block4062n163eq : catRows 10051 (row 19 23 23 P) 163 4062 = block4062n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 4062 block4062n81 block4143n82 block4062n81eq block4143n82eq
def block3900n325 := block3900n162 + (block4062n163 <<< 1628262)
theorem block3900n325eq : catRows 10051 (row 19 23 23 P) 325 3900 = block3900n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 3900 block3900n162 block4062n163 block3900n162eq block4062n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4225n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4225)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4225n81eq : catRows 10051 (row 19 23 23 P) 81 4225 = block4225n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4306n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4306)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4306n81eq : catRows 10051 (row 19 23 23 P) 81 4306 = block4306n81 := by decide +kernel
def block4225n162 := block4225n81 + (block4306n81 <<< 814131)
theorem block4225n162eq : catRows 10051 (row 19 23 23 P) 162 4225 = block4225n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 4225 block4225n81 block4306n81 block4225n81eq block4306n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4387n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4387)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4387n81eq : catRows 10051 (row 19 23 23 P) 81 4387 = block4387n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4468n82 := eval% (catRows 10051 (row 19 23 23 P) 82 4468)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4468n82eq : catRows 10051 (row 19 23 23 P) 82 4468 = block4468n82 := by decide +kernel
def block4387n163 := block4387n81 + (block4468n82 <<< 814131)
theorem block4387n163eq : catRows 10051 (row 19 23 23 P) 163 4387 = block4387n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 4387 block4387n81 block4468n82 block4387n81eq block4468n82eq
def block4225n325 := block4225n162 + (block4387n163 <<< 1628262)
theorem block4225n325eq : catRows 10051 (row 19 23 23 P) 325 4225 = block4225n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 4225 block4225n162 block4387n163 block4225n162eq block4387n163eq
def block3900n650 := block3900n325 + (block4225n325 <<< 3266575)
theorem block3900n650eq : catRows 10051 (row 19 23 23 P) 650 3900 = block3900n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 3900 block3900n325 block4225n325 block3900n325eq block4225n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4550n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4550)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4550n81eq : catRows 10051 (row 19 23 23 P) 81 4550 = block4550n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4631n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4631)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4631n81eq : catRows 10051 (row 19 23 23 P) 81 4631 = block4631n81 := by decide +kernel
def block4550n162 := block4550n81 + (block4631n81 <<< 814131)
theorem block4550n162eq : catRows 10051 (row 19 23 23 P) 162 4550 = block4550n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 4550 block4550n81 block4631n81 block4550n81eq block4631n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4712n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4712)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4712n81eq : catRows 10051 (row 19 23 23 P) 81 4712 = block4712n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4793n82 := eval% (catRows 10051 (row 19 23 23 P) 82 4793)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4793n82eq : catRows 10051 (row 19 23 23 P) 82 4793 = block4793n82 := by decide +kernel
def block4712n163 := block4712n81 + (block4793n82 <<< 814131)
theorem block4712n163eq : catRows 10051 (row 19 23 23 P) 163 4712 = block4712n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 4712 block4712n81 block4793n82 block4712n81eq block4793n82eq
def block4550n325 := block4550n162 + (block4712n163 <<< 1628262)
theorem block4550n325eq : catRows 10051 (row 19 23 23 P) 325 4550 = block4550n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 4550 block4550n162 block4712n163 block4550n162eq block4712n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4875n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4875)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4875n81eq : catRows 10051 (row 19 23 23 P) 81 4875 = block4875n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4956n81 := eval% (catRows 10051 (row 19 23 23 P) 81 4956)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4956n81eq : catRows 10051 (row 19 23 23 P) 81 4956 = block4956n81 := by decide +kernel
def block4875n162 := block4875n81 + (block4956n81 <<< 814131)
theorem block4875n162eq : catRows 10051 (row 19 23 23 P) 162 4875 = block4875n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 4875 block4875n81 block4956n81 block4875n81eq block4956n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5037n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5037)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5037n81eq : catRows 10051 (row 19 23 23 P) 81 5037 = block5037n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5118n82 := eval% (catRows 10051 (row 19 23 23 P) 82 5118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5118n82eq : catRows 10051 (row 19 23 23 P) 82 5118 = block5118n82 := by decide +kernel
def block5037n163 := block5037n81 + (block5118n82 <<< 814131)
theorem block5037n163eq : catRows 10051 (row 19 23 23 P) 163 5037 = block5037n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 5037 block5037n81 block5118n82 block5037n81eq block5118n82eq
def block4875n325 := block4875n162 + (block5037n163 <<< 1628262)
theorem block4875n325eq : catRows 10051 (row 19 23 23 P) 325 4875 = block4875n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 4875 block4875n162 block5037n163 block4875n162eq block5037n163eq
def block4550n650 := block4550n325 + (block4875n325 <<< 3266575)
theorem block4550n650eq : catRows 10051 (row 19 23 23 P) 650 4550 = block4550n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 4550 block4550n325 block4875n325 block4550n325eq block4875n325eq
def block3900n1300 := block3900n650 + (block4550n650 <<< 6533150)
theorem block3900n1300eq : catRows 10051 (row 19 23 23 P) 1300 3900 = block3900n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 3900 block3900n650 block4550n650 block3900n650eq block4550n650eq
def block2600n2600 := block2600n1300 + (block3900n1300 <<< 13066300)
theorem block2600n2600eq : catRows 10051 (row 19 23 23 P) 2600 2600 = block2600n2600 :=
  PivotSteps.join 10051 (row 19 23 23 P) 1300 1300 2600 block2600n1300 block3900n1300 block2600n1300eq block3900n1300eq
def block0n5200 := block0n2600 + (block2600n2600 <<< 26132600)
theorem block0n5200eq : catRows 10051 (row 19 23 23 P) 5200 0 = block0n5200 :=
  PivotSteps.join 10051 (row 19 23 23 P) 2600 2600 0 block0n2600 block2600n2600 block0n2600eq block2600n2600eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5200n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5200n81eq : catRows 10051 (row 19 23 23 P) 81 5200 = block5200n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5281n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5281)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5281n81eq : catRows 10051 (row 19 23 23 P) 81 5281 = block5281n81 := by decide +kernel
def block5200n162 := block5200n81 + (block5281n81 <<< 814131)
theorem block5200n162eq : catRows 10051 (row 19 23 23 P) 162 5200 = block5200n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 5200 block5200n81 block5281n81 block5200n81eq block5281n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5362n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5362)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5362n81eq : catRows 10051 (row 19 23 23 P) 81 5362 = block5362n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5443n82 := eval% (catRows 10051 (row 19 23 23 P) 82 5443)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5443n82eq : catRows 10051 (row 19 23 23 P) 82 5443 = block5443n82 := by decide +kernel
def block5362n163 := block5362n81 + (block5443n82 <<< 814131)
theorem block5362n163eq : catRows 10051 (row 19 23 23 P) 163 5362 = block5362n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 5362 block5362n81 block5443n82 block5362n81eq block5443n82eq
def block5200n325 := block5200n162 + (block5362n163 <<< 1628262)
theorem block5200n325eq : catRows 10051 (row 19 23 23 P) 325 5200 = block5200n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 5200 block5200n162 block5362n163 block5200n162eq block5362n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5525n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5525)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5525n81eq : catRows 10051 (row 19 23 23 P) 81 5525 = block5525n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5606n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5606)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5606n81eq : catRows 10051 (row 19 23 23 P) 81 5606 = block5606n81 := by decide +kernel
def block5525n162 := block5525n81 + (block5606n81 <<< 814131)
theorem block5525n162eq : catRows 10051 (row 19 23 23 P) 162 5525 = block5525n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 5525 block5525n81 block5606n81 block5525n81eq block5606n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5687n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5687)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5687n81eq : catRows 10051 (row 19 23 23 P) 81 5687 = block5687n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5768n82 := eval% (catRows 10051 (row 19 23 23 P) 82 5768)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5768n82eq : catRows 10051 (row 19 23 23 P) 82 5768 = block5768n82 := by decide +kernel
def block5687n163 := block5687n81 + (block5768n82 <<< 814131)
theorem block5687n163eq : catRows 10051 (row 19 23 23 P) 163 5687 = block5687n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 5687 block5687n81 block5768n82 block5687n81eq block5768n82eq
def block5525n325 := block5525n162 + (block5687n163 <<< 1628262)
theorem block5525n325eq : catRows 10051 (row 19 23 23 P) 325 5525 = block5525n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 5525 block5525n162 block5687n163 block5525n162eq block5687n163eq
def block5200n650 := block5200n325 + (block5525n325 <<< 3266575)
theorem block5200n650eq : catRows 10051 (row 19 23 23 P) 650 5200 = block5200n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 5200 block5200n325 block5525n325 block5200n325eq block5525n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5850n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5850)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5850n81eq : catRows 10051 (row 19 23 23 P) 81 5850 = block5850n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5931n81 := eval% (catRows 10051 (row 19 23 23 P) 81 5931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5931n81eq : catRows 10051 (row 19 23 23 P) 81 5931 = block5931n81 := by decide +kernel
def block5850n162 := block5850n81 + (block5931n81 <<< 814131)
theorem block5850n162eq : catRows 10051 (row 19 23 23 P) 162 5850 = block5850n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 5850 block5850n81 block5931n81 block5850n81eq block5931n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6012n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6012)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6012n81eq : catRows 10051 (row 19 23 23 P) 81 6012 = block6012n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6093n82 := eval% (catRows 10051 (row 19 23 23 P) 82 6093)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6093n82eq : catRows 10051 (row 19 23 23 P) 82 6093 = block6093n82 := by decide +kernel
def block6012n163 := block6012n81 + (block6093n82 <<< 814131)
theorem block6012n163eq : catRows 10051 (row 19 23 23 P) 163 6012 = block6012n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 6012 block6012n81 block6093n82 block6012n81eq block6093n82eq
def block5850n325 := block5850n162 + (block6012n163 <<< 1628262)
theorem block5850n325eq : catRows 10051 (row 19 23 23 P) 325 5850 = block5850n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 5850 block5850n162 block6012n163 block5850n162eq block6012n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6175n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6175)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6175n81eq : catRows 10051 (row 19 23 23 P) 81 6175 = block6175n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6256n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6256n81eq : catRows 10051 (row 19 23 23 P) 81 6256 = block6256n81 := by decide +kernel
def block6175n162 := block6175n81 + (block6256n81 <<< 814131)
theorem block6175n162eq : catRows 10051 (row 19 23 23 P) 162 6175 = block6175n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 6175 block6175n81 block6256n81 block6175n81eq block6256n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6337n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6337)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6337n81eq : catRows 10051 (row 19 23 23 P) 81 6337 = block6337n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6418n82 := eval% (catRows 10051 (row 19 23 23 P) 82 6418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6418n82eq : catRows 10051 (row 19 23 23 P) 82 6418 = block6418n82 := by decide +kernel
def block6337n163 := block6337n81 + (block6418n82 <<< 814131)
theorem block6337n163eq : catRows 10051 (row 19 23 23 P) 163 6337 = block6337n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 6337 block6337n81 block6418n82 block6337n81eq block6418n82eq
def block6175n325 := block6175n162 + (block6337n163 <<< 1628262)
theorem block6175n325eq : catRows 10051 (row 19 23 23 P) 325 6175 = block6175n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 6175 block6175n162 block6337n163 block6175n162eq block6337n163eq
def block5850n650 := block5850n325 + (block6175n325 <<< 3266575)
theorem block5850n650eq : catRows 10051 (row 19 23 23 P) 650 5850 = block5850n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 5850 block5850n325 block6175n325 block5850n325eq block6175n325eq
def block5200n1300 := block5200n650 + (block5850n650 <<< 6533150)
theorem block5200n1300eq : catRows 10051 (row 19 23 23 P) 1300 5200 = block5200n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 5200 block5200n650 block5850n650 block5200n650eq block5850n650eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6500n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6500)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6500n81eq : catRows 10051 (row 19 23 23 P) 81 6500 = block6500n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6581n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6581)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6581n81eq : catRows 10051 (row 19 23 23 P) 81 6581 = block6581n81 := by decide +kernel
def block6500n162 := block6500n81 + (block6581n81 <<< 814131)
theorem block6500n162eq : catRows 10051 (row 19 23 23 P) 162 6500 = block6500n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 6500 block6500n81 block6581n81 block6500n81eq block6581n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6662n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6662)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6662n81eq : catRows 10051 (row 19 23 23 P) 81 6662 = block6662n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6743n82 := eval% (catRows 10051 (row 19 23 23 P) 82 6743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6743n82eq : catRows 10051 (row 19 23 23 P) 82 6743 = block6743n82 := by decide +kernel
def block6662n163 := block6662n81 + (block6743n82 <<< 814131)
theorem block6662n163eq : catRows 10051 (row 19 23 23 P) 163 6662 = block6662n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 6662 block6662n81 block6743n82 block6662n81eq block6743n82eq
def block6500n325 := block6500n162 + (block6662n163 <<< 1628262)
theorem block6500n325eq : catRows 10051 (row 19 23 23 P) 325 6500 = block6500n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 6500 block6500n162 block6662n163 block6500n162eq block6662n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6825n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6825)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6825n81eq : catRows 10051 (row 19 23 23 P) 81 6825 = block6825n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6906n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6906)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6906n81eq : catRows 10051 (row 19 23 23 P) 81 6906 = block6906n81 := by decide +kernel
def block6825n162 := block6825n81 + (block6906n81 <<< 814131)
theorem block6825n162eq : catRows 10051 (row 19 23 23 P) 162 6825 = block6825n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 6825 block6825n81 block6906n81 block6825n81eq block6906n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6987n81 := eval% (catRows 10051 (row 19 23 23 P) 81 6987)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6987n81eq : catRows 10051 (row 19 23 23 P) 81 6987 = block6987n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7068n82 := eval% (catRows 10051 (row 19 23 23 P) 82 7068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7068n82eq : catRows 10051 (row 19 23 23 P) 82 7068 = block7068n82 := by decide +kernel
def block6987n163 := block6987n81 + (block7068n82 <<< 814131)
theorem block6987n163eq : catRows 10051 (row 19 23 23 P) 163 6987 = block6987n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 6987 block6987n81 block7068n82 block6987n81eq block7068n82eq
def block6825n325 := block6825n162 + (block6987n163 <<< 1628262)
theorem block6825n325eq : catRows 10051 (row 19 23 23 P) 325 6825 = block6825n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 6825 block6825n162 block6987n163 block6825n162eq block6987n163eq
def block6500n650 := block6500n325 + (block6825n325 <<< 3266575)
theorem block6500n650eq : catRows 10051 (row 19 23 23 P) 650 6500 = block6500n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 6500 block6500n325 block6825n325 block6500n325eq block6825n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7150n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7150n81eq : catRows 10051 (row 19 23 23 P) 81 7150 = block7150n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7231n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7231n81eq : catRows 10051 (row 19 23 23 P) 81 7231 = block7231n81 := by decide +kernel
def block7150n162 := block7150n81 + (block7231n81 <<< 814131)
theorem block7150n162eq : catRows 10051 (row 19 23 23 P) 162 7150 = block7150n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 7150 block7150n81 block7231n81 block7150n81eq block7231n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7312n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7312)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7312n81eq : catRows 10051 (row 19 23 23 P) 81 7312 = block7312n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7393n82 := eval% (catRows 10051 (row 19 23 23 P) 82 7393)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7393n82eq : catRows 10051 (row 19 23 23 P) 82 7393 = block7393n82 := by decide +kernel
def block7312n163 := block7312n81 + (block7393n82 <<< 814131)
theorem block7312n163eq : catRows 10051 (row 19 23 23 P) 163 7312 = block7312n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 7312 block7312n81 block7393n82 block7312n81eq block7393n82eq
def block7150n325 := block7150n162 + (block7312n163 <<< 1628262)
theorem block7150n325eq : catRows 10051 (row 19 23 23 P) 325 7150 = block7150n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 7150 block7150n162 block7312n163 block7150n162eq block7312n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7475n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7475)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7475n81eq : catRows 10051 (row 19 23 23 P) 81 7475 = block7475n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7556n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7556)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7556n81eq : catRows 10051 (row 19 23 23 P) 81 7556 = block7556n81 := by decide +kernel
def block7475n162 := block7475n81 + (block7556n81 <<< 814131)
theorem block7475n162eq : catRows 10051 (row 19 23 23 P) 162 7475 = block7475n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 7475 block7475n81 block7556n81 block7475n81eq block7556n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7637n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7637)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7637n81eq : catRows 10051 (row 19 23 23 P) 81 7637 = block7637n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7718n82 := eval% (catRows 10051 (row 19 23 23 P) 82 7718)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7718n82eq : catRows 10051 (row 19 23 23 P) 82 7718 = block7718n82 := by decide +kernel
def block7637n163 := block7637n81 + (block7718n82 <<< 814131)
theorem block7637n163eq : catRows 10051 (row 19 23 23 P) 163 7637 = block7637n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 7637 block7637n81 block7718n82 block7637n81eq block7718n82eq
def block7475n325 := block7475n162 + (block7637n163 <<< 1628262)
theorem block7475n325eq : catRows 10051 (row 19 23 23 P) 325 7475 = block7475n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 7475 block7475n162 block7637n163 block7475n162eq block7637n163eq
def block7150n650 := block7150n325 + (block7475n325 <<< 3266575)
theorem block7150n650eq : catRows 10051 (row 19 23 23 P) 650 7150 = block7150n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 7150 block7150n325 block7475n325 block7150n325eq block7475n325eq
def block6500n1300 := block6500n650 + (block7150n650 <<< 6533150)
theorem block6500n1300eq : catRows 10051 (row 19 23 23 P) 1300 6500 = block6500n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 6500 block6500n650 block7150n650 block6500n650eq block7150n650eq
def block5200n2600 := block5200n1300 + (block6500n1300 <<< 13066300)
theorem block5200n2600eq : catRows 10051 (row 19 23 23 P) 2600 5200 = block5200n2600 :=
  PivotSteps.join 10051 (row 19 23 23 P) 1300 1300 5200 block5200n1300 block6500n1300 block5200n1300eq block6500n1300eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7800n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7800)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7800n81eq : catRows 10051 (row 19 23 23 P) 81 7800 = block7800n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7881n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7881n81eq : catRows 10051 (row 19 23 23 P) 81 7881 = block7881n81 := by decide +kernel
def block7800n162 := block7800n81 + (block7881n81 <<< 814131)
theorem block7800n162eq : catRows 10051 (row 19 23 23 P) 162 7800 = block7800n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 7800 block7800n81 block7881n81 block7800n81eq block7881n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7962n81 := eval% (catRows 10051 (row 19 23 23 P) 81 7962)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7962n81eq : catRows 10051 (row 19 23 23 P) 81 7962 = block7962n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8043n82 := eval% (catRows 10051 (row 19 23 23 P) 82 8043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8043n82eq : catRows 10051 (row 19 23 23 P) 82 8043 = block8043n82 := by decide +kernel
def block7962n163 := block7962n81 + (block8043n82 <<< 814131)
theorem block7962n163eq : catRows 10051 (row 19 23 23 P) 163 7962 = block7962n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 7962 block7962n81 block8043n82 block7962n81eq block8043n82eq
def block7800n325 := block7800n162 + (block7962n163 <<< 1628262)
theorem block7800n325eq : catRows 10051 (row 19 23 23 P) 325 7800 = block7800n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 7800 block7800n162 block7962n163 block7800n162eq block7962n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8125n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8125n81eq : catRows 10051 (row 19 23 23 P) 81 8125 = block8125n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8206n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8206n81eq : catRows 10051 (row 19 23 23 P) 81 8206 = block8206n81 := by decide +kernel
def block8125n162 := block8125n81 + (block8206n81 <<< 814131)
theorem block8125n162eq : catRows 10051 (row 19 23 23 P) 162 8125 = block8125n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 8125 block8125n81 block8206n81 block8125n81eq block8206n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8287n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8287)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8287n81eq : catRows 10051 (row 19 23 23 P) 81 8287 = block8287n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8368n82 := eval% (catRows 10051 (row 19 23 23 P) 82 8368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8368n82eq : catRows 10051 (row 19 23 23 P) 82 8368 = block8368n82 := by decide +kernel
def block8287n163 := block8287n81 + (block8368n82 <<< 814131)
theorem block8287n163eq : catRows 10051 (row 19 23 23 P) 163 8287 = block8287n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 8287 block8287n81 block8368n82 block8287n81eq block8368n82eq
def block8125n325 := block8125n162 + (block8287n163 <<< 1628262)
theorem block8125n325eq : catRows 10051 (row 19 23 23 P) 325 8125 = block8125n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 8125 block8125n162 block8287n163 block8125n162eq block8287n163eq
def block7800n650 := block7800n325 + (block8125n325 <<< 3266575)
theorem block7800n650eq : catRows 10051 (row 19 23 23 P) 650 7800 = block7800n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 7800 block7800n325 block8125n325 block7800n325eq block8125n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8450n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8450n81eq : catRows 10051 (row 19 23 23 P) 81 8450 = block8450n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8531n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8531)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8531n81eq : catRows 10051 (row 19 23 23 P) 81 8531 = block8531n81 := by decide +kernel
def block8450n162 := block8450n81 + (block8531n81 <<< 814131)
theorem block8450n162eq : catRows 10051 (row 19 23 23 P) 162 8450 = block8450n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 8450 block8450n81 block8531n81 block8450n81eq block8531n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8612n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8612)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8612n81eq : catRows 10051 (row 19 23 23 P) 81 8612 = block8612n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8693n82 := eval% (catRows 10051 (row 19 23 23 P) 82 8693)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8693n82eq : catRows 10051 (row 19 23 23 P) 82 8693 = block8693n82 := by decide +kernel
def block8612n163 := block8612n81 + (block8693n82 <<< 814131)
theorem block8612n163eq : catRows 10051 (row 19 23 23 P) 163 8612 = block8612n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 8612 block8612n81 block8693n82 block8612n81eq block8693n82eq
def block8450n325 := block8450n162 + (block8612n163 <<< 1628262)
theorem block8450n325eq : catRows 10051 (row 19 23 23 P) 325 8450 = block8450n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 8450 block8450n162 block8612n163 block8450n162eq block8612n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8775n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8775)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8775n81eq : catRows 10051 (row 19 23 23 P) 81 8775 = block8775n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8856n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8856)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8856n81eq : catRows 10051 (row 19 23 23 P) 81 8856 = block8856n81 := by decide +kernel
def block8775n162 := block8775n81 + (block8856n81 <<< 814131)
theorem block8775n162eq : catRows 10051 (row 19 23 23 P) 162 8775 = block8775n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 8775 block8775n81 block8856n81 block8775n81eq block8856n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8937n81 := eval% (catRows 10051 (row 19 23 23 P) 81 8937)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8937n81eq : catRows 10051 (row 19 23 23 P) 81 8937 = block8937n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9018n82 := eval% (catRows 10051 (row 19 23 23 P) 82 9018)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9018n82eq : catRows 10051 (row 19 23 23 P) 82 9018 = block9018n82 := by decide +kernel
def block8937n163 := block8937n81 + (block9018n82 <<< 814131)
theorem block8937n163eq : catRows 10051 (row 19 23 23 P) 163 8937 = block8937n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 8937 block8937n81 block9018n82 block8937n81eq block9018n82eq
def block8775n325 := block8775n162 + (block8937n163 <<< 1628262)
theorem block8775n325eq : catRows 10051 (row 19 23 23 P) 325 8775 = block8775n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 8775 block8775n162 block8937n163 block8775n162eq block8937n163eq
def block8450n650 := block8450n325 + (block8775n325 <<< 3266575)
theorem block8450n650eq : catRows 10051 (row 19 23 23 P) 650 8450 = block8450n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 8450 block8450n325 block8775n325 block8450n325eq block8775n325eq
def block7800n1300 := block7800n650 + (block8450n650 <<< 6533150)
theorem block7800n1300eq : catRows 10051 (row 19 23 23 P) 1300 7800 = block7800n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 7800 block7800n650 block8450n650 block7800n650eq block8450n650eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9100n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9100n81eq : catRows 10051 (row 19 23 23 P) 81 9100 = block9100n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9181n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9181)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9181n81eq : catRows 10051 (row 19 23 23 P) 81 9181 = block9181n81 := by decide +kernel
def block9100n162 := block9100n81 + (block9181n81 <<< 814131)
theorem block9100n162eq : catRows 10051 (row 19 23 23 P) 162 9100 = block9100n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 9100 block9100n81 block9181n81 block9100n81eq block9181n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9262n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9262)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9262n81eq : catRows 10051 (row 19 23 23 P) 81 9262 = block9262n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9343n82 := eval% (catRows 10051 (row 19 23 23 P) 82 9343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9343n82eq : catRows 10051 (row 19 23 23 P) 82 9343 = block9343n82 := by decide +kernel
def block9262n163 := block9262n81 + (block9343n82 <<< 814131)
theorem block9262n163eq : catRows 10051 (row 19 23 23 P) 163 9262 = block9262n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 9262 block9262n81 block9343n82 block9262n81eq block9343n82eq
def block9100n325 := block9100n162 + (block9262n163 <<< 1628262)
theorem block9100n325eq : catRows 10051 (row 19 23 23 P) 325 9100 = block9100n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 9100 block9100n162 block9262n163 block9100n162eq block9262n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9425n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9425n81eq : catRows 10051 (row 19 23 23 P) 81 9425 = block9425n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9506n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9506)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9506n81eq : catRows 10051 (row 19 23 23 P) 81 9506 = block9506n81 := by decide +kernel
def block9425n162 := block9425n81 + (block9506n81 <<< 814131)
theorem block9425n162eq : catRows 10051 (row 19 23 23 P) 162 9425 = block9425n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 9425 block9425n81 block9506n81 block9425n81eq block9506n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9587n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9587)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9587n81eq : catRows 10051 (row 19 23 23 P) 81 9587 = block9587n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9668n82 := eval% (catRows 10051 (row 19 23 23 P) 82 9668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9668n82eq : catRows 10051 (row 19 23 23 P) 82 9668 = block9668n82 := by decide +kernel
def block9587n163 := block9587n81 + (block9668n82 <<< 814131)
theorem block9587n163eq : catRows 10051 (row 19 23 23 P) 163 9587 = block9587n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 9587 block9587n81 block9668n82 block9587n81eq block9668n82eq
def block9425n325 := block9425n162 + (block9587n163 <<< 1628262)
theorem block9425n325eq : catRows 10051 (row 19 23 23 P) 325 9425 = block9425n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 9425 block9425n162 block9587n163 block9425n162eq block9587n163eq
def block9100n650 := block9100n325 + (block9425n325 <<< 3266575)
theorem block9100n650eq : catRows 10051 (row 19 23 23 P) 650 9100 = block9100n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 9100 block9100n325 block9425n325 block9100n325eq block9425n325eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9750n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9750)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9750n81eq : catRows 10051 (row 19 23 23 P) 81 9750 = block9750n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9831n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9831)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9831n81eq : catRows 10051 (row 19 23 23 P) 81 9831 = block9831n81 := by decide +kernel
def block9750n162 := block9750n81 + (block9831n81 <<< 814131)
theorem block9750n162eq : catRows 10051 (row 19 23 23 P) 162 9750 = block9750n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 9750 block9750n81 block9831n81 block9750n81eq block9831n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9912n81 := eval% (catRows 10051 (row 19 23 23 P) 81 9912)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9912n81eq : catRows 10051 (row 19 23 23 P) 81 9912 = block9912n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9993n82 := eval% (catRows 10051 (row 19 23 23 P) 82 9993)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9993n82eq : catRows 10051 (row 19 23 23 P) 82 9993 = block9993n82 := by decide +kernel
def block9912n163 := block9912n81 + (block9993n82 <<< 814131)
theorem block9912n163eq : catRows 10051 (row 19 23 23 P) 163 9912 = block9912n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 9912 block9912n81 block9993n82 block9912n81eq block9993n82eq
def block9750n325 := block9750n162 + (block9912n163 <<< 1628262)
theorem block9750n325eq : catRows 10051 (row 19 23 23 P) 325 9750 = block9750n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 9750 block9750n162 block9912n163 block9750n162eq block9912n163eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10075n81 := eval% (catRows 10051 (row 19 23 23 P) 81 10075)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10075n81eq : catRows 10051 (row 19 23 23 P) 81 10075 = block10075n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10156n81 := eval% (catRows 10051 (row 19 23 23 P) 81 10156)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10156n81eq : catRows 10051 (row 19 23 23 P) 81 10156 = block10156n81 := by decide +kernel
def block10075n162 := block10075n81 + (block10156n81 <<< 814131)
theorem block10075n162eq : catRows 10051 (row 19 23 23 P) 162 10075 = block10075n162 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 81 10075 block10075n81 block10156n81 block10075n81eq block10156n81eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10237n81 := eval% (catRows 10051 (row 19 23 23 P) 81 10237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10237n81eq : catRows 10051 (row 19 23 23 P) 81 10237 = block10237n81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10318n82 := eval% (catRows 10051 (row 19 23 23 P) 82 10318)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10318n82eq : catRows 10051 (row 19 23 23 P) 82 10318 = block10318n82 := by decide +kernel
def block10237n163 := block10237n81 + (block10318n82 <<< 814131)
theorem block10237n163eq : catRows 10051 (row 19 23 23 P) 163 10237 = block10237n163 :=
  PivotSteps.join 10051 (row 19 23 23 P) 81 82 10237 block10237n81 block10318n82 block10237n81eq block10318n82eq
def block10075n325 := block10075n162 + (block10237n163 <<< 1628262)
theorem block10075n325eq : catRows 10051 (row 19 23 23 P) 325 10075 = block10075n325 :=
  PivotSteps.join 10051 (row 19 23 23 P) 162 163 10075 block10075n162 block10237n163 block10075n162eq block10237n163eq
def block9750n650 := block9750n325 + (block10075n325 <<< 3266575)
theorem block9750n650eq : catRows 10051 (row 19 23 23 P) 650 9750 = block9750n650 :=
  PivotSteps.join 10051 (row 19 23 23 P) 325 325 9750 block9750n325 block10075n325 block9750n325eq block10075n325eq
def block9100n1300 := block9100n650 + (block9750n650 <<< 6533150)
theorem block9100n1300eq : catRows 10051 (row 19 23 23 P) 1300 9100 = block9100n1300 :=
  PivotSteps.join 10051 (row 19 23 23 P) 650 650 9100 block9100n650 block9750n650 block9100n650eq block9750n650eq
def block7800n2600 := block7800n1300 + (block9100n1300 <<< 13066300)
theorem block7800n2600eq : catRows 10051 (row 19 23 23 P) 2600 7800 = block7800n2600 :=
  PivotSteps.join 10051 (row 19 23 23 P) 1300 1300 7800 block7800n1300 block9100n1300 block7800n1300eq block9100n1300eq
def block5200n5200 := block5200n2600 + (block7800n2600 <<< 26132600)
theorem block5200n5200eq : catRows 10051 (row 19 23 23 P) 5200 5200 = block5200n5200 :=
  PivotSteps.join 10051 (row 19 23 23 P) 2600 2600 5200 block5200n2600 block7800n2600 block5200n2600eq block7800n2600eq
def block0n10400 := block0n5200 + (block5200n5200 <<< 52265200)
theorem block0n10400eq : catRows 10051 (row 19 23 23 P) 10400 0 = block0n10400 :=
  PivotSteps.join 10051 (row 19 23 23 P) 5200 5200 0 block0n5200 block5200n5200 block0n5200eq block5200n5200eq
def initialWord := block0n10400
theorem initialEq : catRows 10051 (row 19 23 23 P) 10400 0 = initialWord := block0n10400eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 10051 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 10051 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 10051 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 10051 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 10051 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 10051 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 10051 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 10051 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 10051 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 10051 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 10051 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 10051 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 10051 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 10051 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 10051 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 10051 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 10051 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 10051 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 10051 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 10051 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 10051 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 10051 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 10051 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 10051 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 10051 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 10051 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 10051 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 10051 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 10051 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 10051 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 10051 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 10051 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 10051 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 10051 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 10051 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 10051 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 10051 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 10051 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 10051 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 10051 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 10051 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 10051 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 10051 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 10051 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 10051 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 10051 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 10051 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 10051 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 10051 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 10051 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 10051 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 10051 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 10051 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 10051 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 10051 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 10051 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 10051 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 10051 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 10051 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 10051 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 10051 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 10051 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 10051 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 10051 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 10051 mask 11 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 10051 mask 11 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 10051 mask 11 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 10051 mask 11 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 10051 mask 11 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 10051 mask 11 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 10051 mask 11 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 10051 mask 11 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 10051 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 10051 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 10051 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 10051 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 10051 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 10051 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 10051 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 10051 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 10051 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 10051 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 10051 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 10051 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 10051 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 10051 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 10051 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 10051 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 10051 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 10051 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 10051 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 10051 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 10051 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 10051 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 10051 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 10051 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 10051 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 10051 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 10051 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 10051 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 10051 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 10051 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 10051 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 10051 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 10051 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 10051 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 10051 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 10051 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 10051 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 10051 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 10051 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 10051 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 10051 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 10051 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 10051 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 10051 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 10051 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 10051 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 10051 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 10051 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 10051 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 10051 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 10051 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 10051 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 10051 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 10051 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 10051 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 10051 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 10051 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 10051 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 10051 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 10051 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 10051 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 10051 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 10051 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 10051 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 10051 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 10051 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 10051 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 10051 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 10051 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 10051 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 10051 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 10051 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 10051 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 10051 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 10051 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 10051 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 10051 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 10051 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 10051 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 10051 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 10051 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 10051 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 10051 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 10051 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 10051 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 10051 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 10051 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 10051 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 10051 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 10051 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 10051 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 10051 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 10051 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 10051 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 10051 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 10051 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 10051 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 10051 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 10051 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 10051 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 10051 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 10051 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 10051 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 10051 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 10051 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 10051 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 10051 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 10051 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 10051 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 10051 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 10051 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 10051 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 10051 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 10051 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 10051 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 10051 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 10051 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 10051 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 10051 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 10051 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 10051 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 10051 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 10051 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 10051 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 10051 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 10051 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 10051 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 10051 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 10051 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 10051 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 10051 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 10051 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 10051 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 10051 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 10051 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 10051 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 10051 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 10051 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 10051 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 10051 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 10051 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 10051 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 10051 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 10051 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 10051 mask 12 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 10051 mask 12 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 10051 mask 12 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 10051 mask 12 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 10051 mask 12 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 10051 mask 12 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 10051 mask 12 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 10051 mask 12 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 10051 mask 12 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 10051 mask 12 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 10051 mask 12 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 10051 mask 12 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 10051 mask 12 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 10051 mask 12 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 10051 mask 12 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 10051 mask 12 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 10051 mask 12 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 10051 mask 12 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 10051 mask 12 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 10051 mask 12 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 10051 mask 12 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 10051 mask 12 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 10051 mask 12 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 10051 mask 12 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 10051 mask 12 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 10051 mask 12 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 10051 mask 12 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 10051 mask 12 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 10051 mask 12 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 10051 mask 12 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 10051 mask 12 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 10051 mask 12 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 10051 mask 12 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 10051 mask 12 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 10051 mask 12 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 10051 mask 12 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 10051 mask 12 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 10051 mask 12 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 10051 mask 12 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 10051 mask 12 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 10051 mask 12 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 10051 mask 12 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 10051 mask 12 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 10051 mask 12 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 10051 mask 12 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 10051 mask 12 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 10051 mask 12 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 10051 mask 12 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 10051 mask 12 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 10051 mask 12 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 10051 mask 12 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 10051 mask 12 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 10051 mask 12 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 10051 mask 12 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 10051 mask 12 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 10051 mask 12 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 10051 mask 12 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 10051 mask 12 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 10051 mask 12 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 10051 mask 12 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 10051 mask 12 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 10051 mask 12 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 10051 mask 12 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 10051 mask 12 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 10051 mask 12 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 10051 mask 12 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 10051 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 10051 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 10051 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 10051 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 10051 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 10051 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 10051 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 10051 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 10051 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 10051 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 10051 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 10051 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 10051 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 10051 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 10051 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 10051 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 10051 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 10051 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 10051 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 10051 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 10051 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 10051 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 10051 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 10051 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 10051 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 10051 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 10051 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 10051 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 10051 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 10051 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 10051 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 10051 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 10051 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 10051 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 10051 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 10051 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 10051 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 10051 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 10051 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 10051 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 10051 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 10051 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 10051 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 10051 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 10051 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 10051 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 10051 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 10051 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 10051 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 10051 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 10051 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 10051 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 10051 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 10051 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 10051 mask 13 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 10051 mask 13 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 10051 mask 13 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 10051 mask 13 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 10051 mask 13 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 10051 mask 13 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 10051 mask 13 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 10051 mask 13 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 10051 mask 13 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 10051 mask 13 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 10051 mask 13 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 10051 mask 13 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 10051 mask 13 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 10051 mask 13 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 10051 mask 13 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 10051 mask 13 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 10051 mask 13 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 10051 mask 13 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 10051 mask 13 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 10051 mask 13 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 10051 mask 13 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 10051 mask 13 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 10051 mask 13 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 10051 mask 13 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 10051 mask 13 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 10051 mask 13 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 10051 mask 13 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 10051 mask 13 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 10051 mask 13 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 10051 mask 13 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 10051 mask 13 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 10051 mask 13 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 10051 mask 13 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 10051 mask 13 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 10051 mask 13 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 10051 mask 13 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 10051 mask 13 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 10051 mask 13 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 10051 mask 13 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 10051 mask 13 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 10051 mask 13 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 10051 mask 13 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 10051 mask 13 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 10051 mask 13 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 10051 mask 13 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 10051 mask 13 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 10051 mask 13 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 10051 mask 13 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 10051 mask 13 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 10051 mask 13 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 10051 mask 13 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 10051 mask 13 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 10051 mask 13 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 10051 mask 13 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 10051 mask 13 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 10051 mask 13 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 10051 mask 13 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 10051 mask 13 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 10051 mask 13 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 10051 mask 13 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 10051 mask 13 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 10051 mask 13 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 10051 mask 13 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 10051 mask 13 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 10051 mask 13 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 10051 mask 13 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 10051 mask 13 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 10051 mask 13 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 10051 mask 13 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 10051 mask 13 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 10051 mask 13 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 10051 mask 13 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 10051 mask 13 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 10051 mask 13 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 10051 mask 13 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 10051 mask 13 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 10051 mask 13 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 10051 mask 13 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 10051 mask 13 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 10051 mask 13 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 10051 mask 13 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 10051 mask 13 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 10051 mask 13 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 10051 mask 13 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 10051 mask 13 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 10051 mask 13 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 10051 mask 13 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 10051 mask 13 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 10051 mask 13 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 10051 mask 13 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 10051 mask 13 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 10051 mask 13 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 10051 mask 14 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 10051 mask 14 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 10051 mask 14 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 10051 mask 14 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 10051 mask 14 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 10051 mask 14 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 10051 mask 14 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 10051 mask 14 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 10051 mask 14 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 10051 mask 14 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 10051 mask 14 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 10051 mask 14 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 10051 mask 14 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 10051 mask 14 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 10051 mask 14 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 10051 mask 14 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 10051 mask 14 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 10051 mask 14 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 10051 mask 14 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 10051 mask 14 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 10051 mask 14 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 10051 mask 14 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 10051 mask 14 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 10051 mask 14 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 10051 mask 14 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 10051 mask 14 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 10051 mask 14 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 10051 mask 14 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 10051 mask 14 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 10051 mask 14 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 10051 mask 14 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 10051 mask 14 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 10051 mask 14 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 10051 mask 14 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 10051 mask 14 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 10051 mask 14 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 10051 mask 14 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 10051 mask 14 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 10051 mask 14 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 10051 mask 14 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 10051 mask 14 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 10051 mask 14 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 10051 mask 14 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 10051 mask 14 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 10051 mask 14 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 10051 mask 14 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 10051 mask 14 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 10051 mask 14 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 10051 mask 14 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 10051 mask 14 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 10051 mask 14 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 10051 mask 14 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 10051 mask 14 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 10051 mask 14 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 10051 mask 14 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 10051 mask 14 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 10051 mask 14 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 10051 mask 14 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 10051 mask 14 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 10051 mask 14 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 10051 mask 14 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 10051 mask 14 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 10051 mask 14 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 10051 mask 14 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 10051 mask 14 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 10051 mask 14 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 10051 mask 14 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 10051 mask 14 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 10051 mask 14 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 10051 mask 14 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 10051 mask 14 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 10051 mask 14 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 10051 mask 14 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 10051 mask 14 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 10051 mask 14 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 10051 mask 14 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 10051 mask 15 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 10051 mask 15 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 10051 mask 15 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 10051 mask 15 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 10051 mask 15 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 10051 mask 15 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 10051 mask 15 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 10051 mask 15 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 10051 mask 15 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 10051 mask 15 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 10051 mask 15 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 10051 mask 15 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 10051 mask 15 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 10051 mask 15 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 10051 mask 15 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 10051 mask 15 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 10051 mask 15 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 10051 mask 15 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 10051 mask 15 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 10051 mask 15 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 10051 mask 15 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 10051 mask 15 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 10051 mask 15 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 10051 mask 15 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 10051 mask 15 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 10051 mask 15 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 10051 mask 15 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 10051 mask 15 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 10051 mask 15 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 10051 mask 15 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 10051 mask 15 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 10051 mask 15 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 10051 mask 15 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 10051 mask 15 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 10051 mask 15 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 10051 mask 15 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 10051 mask 15 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 10051 mask 15 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 10051 mask 15 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 10051 mask 15 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 10051 mask 15 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 10051 mask 15 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 10051 mask 15 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 10051 mask 15 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 10051 mask 15 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 10051 mask 15 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 10051 mask 15 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 10051 mask 15 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 10051 mask 15 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 10051 mask 15 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 10051 mask 15 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 10051 mask 15 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 10051 mask 15 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 10051 mask 15 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 10051 mask 15 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 10051 mask 15 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 10051 mask 15 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 10051 mask 15 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 10051 mask 15 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 10051 mask 15 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 10051 mask 15 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 10051 mask 15 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 10051 mask 16 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 10051 mask 16 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 10051 mask 16 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 10051 mask 16 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 10051 mask 16 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 10051 mask 16 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 10051 mask 16 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 10051 mask 16 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 10051 mask 16 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 10051 mask 16 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 10051 mask 16 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 10051 mask 16 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 10051 mask 16 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 10051 mask 16 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 10051 mask 16 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 10051 mask 16 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 10051 mask 16 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 10051 mask 16 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 10051 mask 16 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 10051 mask 16 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 10051 mask 16 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 10051 mask 16 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 10051 mask 16 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 10051 mask 16 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 10051 mask 16 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 10051 mask 16 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 10051 mask 16 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 10051 mask 16 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 10051 mask 16 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 10051 mask 16 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 10051 mask 16 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 10051 mask 16 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 10051 mask 16 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 10051 mask 16 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 10051 mask 16 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 10051 mask 16 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 10051 mask 16 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 10051 mask 16 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 10051 mask 16 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 10051 mask 16 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 10051 mask 16 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 10051 mask 16 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 10051 mask 16 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 10051 mask 16 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 10051 mask 16 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 10051 mask 16 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 10051 mask 16 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 10051 mask 16 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 10051 mask 16 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 10051 mask 16 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 10051 mask 17 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 10051 mask 17 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 10051 mask 17 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 10051 mask 17 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 10051 mask 17 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 10051 mask 17 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 10051 mask 17 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 10051 mask 17 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 10051 mask 17 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 10051 mask 17 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 10051 mask 17 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 10051 mask 17 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 10051 mask 17 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 10051 mask 17 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 10051 mask 17 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 10051 mask 17 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 10051 mask 17 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 10051 mask 17 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 10051 mask 17 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 10051 mask 17 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 10051 mask 17 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 10051 mask 17 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 10051 mask 17 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 10051 mask 17 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 10051 mask 17 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 10051 mask 17 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 10051 mask 17 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 10051 mask 17 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 10051 mask 17 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 10051 mask 17 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 10051 mask 17 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 10051 mask 17 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 10051 mask 17 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 10051 mask 17 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 10051 mask 17 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 10051 mask 17 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 10051 mask 17 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 10051 mask 17 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 10051 mask 17 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 10051 mask 17 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 10051 mask 17 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 10051 mask 17 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 10051 mask 18 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 10051 mask 18 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 10051 mask 18 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 10051 mask 18 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 10051 mask 18 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 10051 mask 18 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 10051 mask 18 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 10051 mask 18 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 10051 mask 18 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 10051 mask 18 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 10051 mask 18 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 10051 mask 18 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 10051 mask 18 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 10051 mask 18 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 10051 mask 18 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 10051 mask 18 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 10051 mask 18 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 10051 mask 18 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 10051 mask 18 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 10051 mask 18 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 10051 mask 18 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 10051 mask 18 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 10051 mask 18 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 10051 mask 18 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 10051 mask 18 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 10051 mask 18 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 10051 mask 18 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 10051 mask 18 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 10051 mask 18 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 10051 mask 18 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 10051 mask 18 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 10051 mask 18 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 10051 mask 18 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 10051 mask 18 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 10051 mask 18 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 10051 mask 18 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 10051 mask 19 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 10051 mask 19 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 10051 mask 19 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 10051 mask 19 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 10051 mask 19 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 10051 mask 19 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 10051 mask 19 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 10051 mask 19 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 10051 mask 19 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 10051 mask 19 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 10051 mask 19 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 10051 mask 19 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 10051 mask 19 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 10051 mask 19 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 10051 mask 19 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 10051 mask 19 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 10051 mask 19 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 10051 mask 19 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 10051 mask 19 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 10051 mask 19 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 10051 mask 19 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 10051 mask 19 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 10051 mask 19 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 10051 mask 19 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 10051 mask 19 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 10051 mask 19 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 10051 mask 19 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 10051 mask 19 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 10051 mask 19 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 10051 mask 19 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 10051 mask 19 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 10051 mask 19 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 10051 mask 20 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 10051 mask 20 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 10051 mask 20 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 10051 mask 20 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 10051 mask 20 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 10051 mask 20 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 10051 mask 20 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 10051 mask 20 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 10051 mask 20 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 10051 mask 20 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 10051 mask 20 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 10051 mask 20 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 10051 mask 20 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 10051 mask 20 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 10051 mask 20 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 10051 mask 20 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 10051 mask 20 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 10051 mask 20 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 10051 mask 20 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 10051 mask 20 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 10051 mask 20 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 10051 mask 20 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 10051 mask 20 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 10051 mask 20 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 10051 mask 20 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 10051 mask 20 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 10051 mask 21 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 10051 mask 21 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 10051 mask 21 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 10051 mask 21 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 10051 mask 21 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 10051 mask 21 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 10051 mask 21 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 10051 mask 21 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 10051 mask 21 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 10051 mask 21 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 10051 mask 21 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 10051 mask 21 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 10051 mask 21 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 10051 mask 21 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 10051 mask 21 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 10051 mask 21 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 10051 mask 21 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 10051 mask 21 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 10051 mask 21 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 10051 mask 21 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 10051 mask 21 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 10051 mask 21 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 10051 mask 22 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 10051 mask 22 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 10051 mask 22 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 10051 mask 22 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 10051 mask 22 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 10051 mask 22 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 10051 mask 22 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 10051 mask 22 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 10051 mask 22 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 10051 mask 22 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 10051 mask 22 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 10051 mask 22 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 10051 mask 22 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 10051 mask 22 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 10051 mask 22 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 10051 mask 22 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 10051 mask 22 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 10051 mask 22 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 10051 mask 22 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 10051 mask 22 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 10051 mask 23 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 10051 mask 23 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 10051 mask 23 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 10051 mask 23 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 10051 mask 23 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 10051 mask 23 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 10051 mask 23 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 10051 mask 23 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 10051 mask 23 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 10051 mask 23 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 10051 mask 23 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 10051 mask 23 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 10051 mask 23 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 10051 mask 23 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 10051 mask 23 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 10051 mask 23 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 10051 mask 23 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 10051 mask 23 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 10051 mask 24 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 10051 mask 24 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 10051 mask 24 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 10051 mask 24 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 10051 mask 24 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 10051 mask 24 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 10051 mask 24 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 10051 mask 24 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 10051 mask 24 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 10051 mask 24 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 10051 mask 24 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 10051 mask 24 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 10051 mask 24 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 10051 mask 24 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 10051 mask 24 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 10051 mask 24 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 10051 mask 25 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 10051 mask 25 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 10051 mask 25 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 10051 mask 25 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 10051 mask 25 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 10051 mask 25 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 10051 mask 25 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 10051 mask 25 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 10051 mask 25 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 10051 mask 25 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 10051 mask 25 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 10051 mask 25 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 10051 mask 25 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 10051 mask 25 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 10051 mask 26 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 10051 mask 26 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 10051 mask 26 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 10051 mask 26 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 10051 mask 26 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 10051 mask 26 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 10051 mask 26 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 10051 mask 26 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 10051 mask 26 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 10051 mask 26 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 10051 mask 26 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 10051 mask 26 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 10051 mask 27 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 10051 mask 27 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 10051 mask 27 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 10051 mask 27 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 10051 mask 27 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 10051 mask 27 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 10051 mask 27 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 10051 mask 27 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 10051 mask 27 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 10051 mask 27 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 10051 mask 28 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 10051 mask 28 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 10051 mask 28 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 10051 mask 28 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 10051 mask 28 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 10051 mask 28 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 10051 mask 28 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 10051 mask 28 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 10051 mask 28 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 10051 mask 28 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 10051 mask 29 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 10051 mask 29 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 10051 mask 29 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 10051 mask 29 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 10051 mask 29 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 10051 mask 29 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 10051 mask 29 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 10051 mask 29 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 10051 mask 30 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 10051 mask 30 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 10051 mask 30 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 10051 mask 30 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 10051 mask 30 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 10051 mask 30 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 10051 mask 30 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 10051 mask 30 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 10051 mask 31 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 10051 mask 31 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 10051 mask 31 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 10051 mask 31 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 10051 mask 31 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 10051 mask 31 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 10051 mask 31 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 10051 mask 31 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 10051 mask 32 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 10051 mask 32 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 10051 mask 32 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 10051 mask 32 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 10051 mask 32 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 10051 mask 32 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 10051 mask 33 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 10051 mask 33 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 10051 mask 33 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 10051 mask 33 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 10051 mask 33 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 10051 mask 33 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 10051 mask 34 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 10051 mask 34 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 10051 mask 34 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 10051 mask 34 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 10051 mask 34 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 10051 mask 34 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 10051 mask 35 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 10051 mask 35 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 10051 mask 35 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 10051 mask 35 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 10051 mask 36 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 10051 mask 36 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 10051 mask 36 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 10051 mask 36 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 10051 mask 36 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 10051 mask 36 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 10051 mask 37 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 10051 mask 37 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 10051 mask 37 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 10051 mask 37 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 10051 mask 38 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 10051 mask 38 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 10051 mask 38 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 10051 mask 38 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 10051 mask 39 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 10051 mask 39 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 10051 mask 39 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 10051 mask 39 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 10051 mask 40 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 10051 mask 40 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 10051 mask 41 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 10051 mask 41 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 10051 mask 41 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 10051 mask 41 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 10051 mask 42 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 10051 mask 42 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 10051 mask 43 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 10051 mask 43 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 10051 mask 43 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 10051 mask 43 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 10051 mask 44 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 10051 mask 44 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 10051 mask 45 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 10051 mask 45 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 10051 mask 46 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 10051 mask 46 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 10051 mask 47 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 10051 mask 47 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 10051 mask 48 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 10051 mask 48 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 10051 mask 49 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 10051 mask 49 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 10051 mask 50 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 10051 mask 50 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 10051 mask 51 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 10051 mask 51 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 10051 mask 52 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 10051 mask 52 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 10051 mask 53 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 10051 mask 53 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 10051 mask 55 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 10051 mask 55 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 10051 mask 56 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 10051 mask 56 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 10051 mask 58 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 10051 mask 58 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 10051 mask 60 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 10051 mask 60 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 10051 mask 62 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 10051 mask 62 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 10051 mask 64 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 10051 mask 64 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 10051 mask 67 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 10051 mask 67 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 10051 mask 70 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 10051 mask 70 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 10051 mask 73 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 10051 mask 73 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 10051 mask 77 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 10051 mask 77 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 10051 mask 81 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 10051 mask 81 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 10051 mask 86 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 10051 mask 86 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 10051 mask 92 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 10051 mask 92 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 10051 mask 100 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 10051 mask 100 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 10051 mask 110 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 10051 mask 110 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 10051 mask 124 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 10051 mask 124 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 10051 mask 144 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 10051 mask 144 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 10051 mask 178 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 10051 mask 178 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 10051 mask 250 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 10051 mask 250 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 10051 mask 191 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 10051 mask 191 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 10051 mask 1 z505 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 19 23 23 160 P 10369 ops=true :=
  PivotSteps.verify_of_pass 19 23 23 160 P 10369 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 10051 mask 10 10359 z0 z1 step0 (PivotSteps.append 10051 mask 10 10349 z1 z2 step1 (PivotSteps.append 10051 mask 10 10339 z2 z3 step2 (PivotSteps.append 10051 mask 10 10329 z3 z4 step3 (PivotSteps.append 10051 mask 10 10319 z4 z5 step4 (PivotSteps.append 10051 mask 10 10309 z5 z6 step5 (PivotSteps.append 10051 mask 10 10299 z6 z7 step6 (PivotSteps.append 10051 mask 10 10289 z7 z8 step7 (PivotSteps.append 10051 mask 10 10279 z8 z9 step8 (PivotSteps.append 10051 mask 10 10269 z9 z10 step9 (PivotSteps.append 10051 mask 10 10259 z10 z11 step10 (PivotSteps.append 10051 mask 10 10249 z11 z12 step11 (PivotSteps.append 10051 mask 10 10239 z12 z13 step12 (PivotSteps.append 10051 mask 10 10229 z13 z14 step13 (PivotSteps.append 10051 mask 10 10219 z14 z15 step14 (PivotSteps.append 10051 mask 10 10209 z15 z16 step15 (PivotSteps.append 10051 mask 10 10199 z16 z17 step16 (PivotSteps.append 10051 mask 10 10189 z17 z18 step17 (PivotSteps.append 10051 mask 10 10179 z18 z19 step18 (PivotSteps.append 10051 mask 10 10169 z19 z20 step19 (PivotSteps.append 10051 mask 10 10159 z20 z21 step20 (PivotSteps.append 10051 mask 10 10149 z21 z22 step21 (PivotSteps.append 10051 mask 10 10139 z22 z23 step22 (PivotSteps.append 10051 mask 10 10129 z23 z24 step23 (PivotSteps.append 10051 mask 10 10119 z24 z25 step24 (PivotSteps.append 10051 mask 10 10109 z25 z26 step25 (PivotSteps.append 10051 mask 10 10099 z26 z27 step26 (PivotSteps.append 10051 mask 10 10089 z27 z28 step27 (PivotSteps.append 10051 mask 10 10079 z28 z29 step28 (PivotSteps.append 10051 mask 10 10069 z29 z30 step29 (PivotSteps.append 10051 mask 10 10059 z30 z31 step30 (PivotSteps.append 10051 mask 10 10049 z31 z32 step31 (PivotSteps.append 10051 mask 11 10038 z32 z33 step32 (PivotSteps.append 10051 mask 11 10027 z33 z34 step33 (PivotSteps.append 10051 mask 11 10016 z34 z35 step34 (PivotSteps.append 10051 mask 11 10005 z35 z36 step35 (PivotSteps.append 10051 mask 11 9994 z36 z37 step36 (PivotSteps.append 10051 mask 11 9983 z37 z38 step37 (PivotSteps.append 10051 mask 11 9972 z38 z39 step38 (PivotSteps.append 10051 mask 11 9961 z39 z40 step39 (PivotSteps.append 10051 mask 11 9950 z40 z41 step40 (PivotSteps.append 10051 mask 11 9939 z41 z42 step41 (PivotSteps.append 10051 mask 11 9928 z42 z43 step42 (PivotSteps.append 10051 mask 11 9917 z43 z44 step43 (PivotSteps.append 10051 mask 11 9906 z44 z45 step44 (PivotSteps.append 10051 mask 11 9895 z45 z46 step45 (PivotSteps.append 10051 mask 11 9884 z46 z47 step46 (PivotSteps.append 10051 mask 11 9873 z47 z48 step47 (PivotSteps.append 10051 mask 11 9862 z48 z49 step48 (PivotSteps.append 10051 mask 11 9851 z49 z50 step49 (PivotSteps.append 10051 mask 11 9840 z50 z51 step50 (PivotSteps.append 10051 mask 11 9829 z51 z52 step51 (PivotSteps.append 10051 mask 11 9818 z52 z53 step52 (PivotSteps.append 10051 mask 11 9807 z53 z54 step53 (PivotSteps.append 10051 mask 11 9796 z54 z55 step54 (PivotSteps.append 10051 mask 11 9785 z55 z56 step55 (PivotSteps.append 10051 mask 11 9774 z56 z57 step56 (PivotSteps.append 10051 mask 11 9763 z57 z58 step57 (PivotSteps.append 10051 mask 11 9752 z58 z59 step58 (PivotSteps.append 10051 mask 11 9741 z59 z60 step59 (PivotSteps.append 10051 mask 11 9730 z60 z61 step60 (PivotSteps.append 10051 mask 11 9719 z61 z62 step61 (PivotSteps.append 10051 mask 11 9708 z62 z63 step62 (PivotSteps.append 10051 mask 11 9697 z63 z64 step63 (PivotSteps.append 10051 mask 11 9686 z64 z65 step64 (PivotSteps.append 10051 mask 11 9675 z65 z66 step65 (PivotSteps.append 10051 mask 11 9664 z66 z67 step66 (PivotSteps.append 10051 mask 11 9653 z67 z68 step67 (PivotSteps.append 10051 mask 11 9642 z68 z69 step68 (PivotSteps.append 10051 mask 11 9631 z69 z70 step69 (PivotSteps.append 10051 mask 11 9620 z70 z71 step70 (PivotSteps.append 10051 mask 11 9609 z71 z72 step71 (PivotSteps.append 10051 mask 11 9598 z72 z73 step72 (PivotSteps.append 10051 mask 11 9587 z73 z74 step73 (PivotSteps.append 10051 mask 11 9576 z74 z75 step74 (PivotSteps.append 10051 mask 11 9565 z75 z76 step75 (PivotSteps.append 10051 mask 11 9554 z76 z77 step76 (PivotSteps.append 10051 mask 11 9543 z77 z78 step77 (PivotSteps.append 10051 mask 11 9532 z78 z79 step78 (PivotSteps.append 10051 mask 11 9521 z79 z80 step79 (PivotSteps.append 10051 mask 11 9510 z80 z81 step80 (PivotSteps.append 10051 mask 11 9499 z81 z82 step81 (PivotSteps.append 10051 mask 11 9488 z82 z83 step82 (PivotSteps.append 10051 mask 11 9477 z83 z84 step83 (PivotSteps.append 10051 mask 11 9466 z84 z85 step84 (PivotSteps.append 10051 mask 11 9455 z85 z86 step85 (PivotSteps.append 10051 mask 11 9444 z86 z87 step86 (PivotSteps.append 10051 mask 11 9433 z87 z88 step87 (PivotSteps.append 10051 mask 11 9422 z88 z89 step88 (PivotSteps.append 10051 mask 11 9411 z89 z90 step89 (PivotSteps.append 10051 mask 11 9400 z90 z91 step90 (PivotSteps.append 10051 mask 11 9389 z91 z92 step91 (PivotSteps.append 10051 mask 11 9378 z92 z93 step92 (PivotSteps.append 10051 mask 11 9367 z93 z94 step93 (PivotSteps.append 10051 mask 11 9356 z94 z95 step94 (PivotSteps.append 10051 mask 11 9345 z95 z96 step95 (PivotSteps.append 10051 mask 11 9334 z96 z97 step96 (PivotSteps.append 10051 mask 11 9323 z97 z98 step97 (PivotSteps.append 10051 mask 11 9312 z98 z99 step98 (PivotSteps.append 10051 mask 11 9301 z99 z100 step99 (PivotSteps.append 10051 mask 11 9290 z100 z101 step100 (PivotSteps.append 10051 mask 11 9279 z101 z102 step101 (PivotSteps.append 10051 mask 11 9268 z102 z103 step102 (PivotSteps.append 10051 mask 11 9257 z103 z104 step103 (PivotSteps.append 10051 mask 11 9246 z104 z105 step104 (PivotSteps.append 10051 mask 11 9235 z105 z106 step105 (PivotSteps.append 10051 mask 11 9224 z106 z107 step106 (PivotSteps.append 10051 mask 11 9213 z107 z108 step107 (PivotSteps.append 10051 mask 12 9201 z108 z109 step108 (PivotSteps.append 10051 mask 12 9189 z109 z110 step109 (PivotSteps.append 10051 mask 12 9177 z110 z111 step110 (PivotSteps.append 10051 mask 12 9165 z111 z112 step111 (PivotSteps.append 10051 mask 12 9153 z112 z113 step112 (PivotSteps.append 10051 mask 12 9141 z113 z114 step113 (PivotSteps.append 10051 mask 12 9129 z114 z115 step114 (PivotSteps.append 10051 mask 12 9117 z115 z116 step115 (PivotSteps.append 10051 mask 12 9105 z116 z117 step116 (PivotSteps.append 10051 mask 12 9093 z117 z118 step117 (PivotSteps.append 10051 mask 12 9081 z118 z119 step118 (PivotSteps.append 10051 mask 12 9069 z119 z120 step119 (PivotSteps.append 10051 mask 12 9057 z120 z121 step120 (PivotSteps.append 10051 mask 12 9045 z121 z122 step121 (PivotSteps.append 10051 mask 12 9033 z122 z123 step122 (PivotSteps.append 10051 mask 12 9021 z123 z124 step123 (PivotSteps.append 10051 mask 12 9009 z124 z125 step124 (PivotSteps.append 10051 mask 12 8997 z125 z126 step125 (PivotSteps.append 10051 mask 12 8985 z126 z127 step126 (PivotSteps.append 10051 mask 12 8973 z127 z128 step127 (PivotSteps.append 10051 mask 12 8961 z128 z129 step128 (PivotSteps.append 10051 mask 12 8949 z129 z130 step129 (PivotSteps.append 10051 mask 12 8937 z130 z131 step130 (PivotSteps.append 10051 mask 12 8925 z131 z132 step131 (PivotSteps.append 10051 mask 12 8913 z132 z133 step132 (PivotSteps.append 10051 mask 12 8901 z133 z134 step133 (PivotSteps.append 10051 mask 12 8889 z134 z135 step134 (PivotSteps.append 10051 mask 12 8877 z135 z136 step135 (PivotSteps.append 10051 mask 12 8865 z136 z137 step136 (PivotSteps.append 10051 mask 12 8853 z137 z138 step137 (PivotSteps.append 10051 mask 12 8841 z138 z139 step138 (PivotSteps.append 10051 mask 12 8829 z139 z140 step139 (PivotSteps.append 10051 mask 12 8817 z140 z141 step140 (PivotSteps.append 10051 mask 12 8805 z141 z142 step141 (PivotSteps.append 10051 mask 12 8793 z142 z143 step142 (PivotSteps.append 10051 mask 12 8781 z143 z144 step143 (PivotSteps.append 10051 mask 12 8769 z144 z145 step144 (PivotSteps.append 10051 mask 12 8757 z145 z146 step145 (PivotSteps.append 10051 mask 12 8745 z146 z147 step146 (PivotSteps.append 10051 mask 12 8733 z147 z148 step147 (PivotSteps.append 10051 mask 12 8721 z148 z149 step148 (PivotSteps.append 10051 mask 12 8709 z149 z150 step149 (PivotSteps.append 10051 mask 12 8697 z150 z151 step150 (PivotSteps.append 10051 mask 12 8685 z151 z152 step151 (PivotSteps.append 10051 mask 12 8673 z152 z153 step152 (PivotSteps.append 10051 mask 12 8661 z153 z154 step153 (PivotSteps.append 10051 mask 12 8649 z154 z155 step154 (PivotSteps.append 10051 mask 12 8637 z155 z156 step155 (PivotSteps.append 10051 mask 12 8625 z156 z157 step156 (PivotSteps.append 10051 mask 12 8613 z157 z158 step157 (PivotSteps.append 10051 mask 12 8601 z158 z159 step158 (PivotSteps.append 10051 mask 12 8589 z159 z160 step159 (PivotSteps.append 10051 mask 12 8577 z160 z161 step160 (PivotSteps.append 10051 mask 12 8565 z161 z162 step161 (PivotSteps.append 10051 mask 12 8553 z162 z163 step162 (PivotSteps.append 10051 mask 12 8541 z163 z164 step163 (PivotSteps.append 10051 mask 12 8529 z164 z165 step164 (PivotSteps.append 10051 mask 12 8517 z165 z166 step165 (PivotSteps.append 10051 mask 12 8505 z166 z167 step166 (PivotSteps.append 10051 mask 12 8493 z167 z168 step167 (PivotSteps.append 10051 mask 13 8480 z168 z169 step168 (PivotSteps.append 10051 mask 13 8467 z169 z170 step169 (PivotSteps.append 10051 mask 13 8454 z170 z171 step170 (PivotSteps.append 10051 mask 13 8441 z171 z172 step171 (PivotSteps.append 10051 mask 13 8428 z172 z173 step172 (PivotSteps.append 10051 mask 13 8415 z173 z174 step173 (PivotSteps.append 10051 mask 13 8402 z174 z175 step174 (PivotSteps.append 10051 mask 13 8389 z175 z176 step175 (PivotSteps.append 10051 mask 13 8376 z176 z177 step176 (PivotSteps.append 10051 mask 13 8363 z177 z178 step177 (PivotSteps.append 10051 mask 13 8350 z178 z179 step178 (PivotSteps.append 10051 mask 13 8337 z179 z180 step179 (PivotSteps.append 10051 mask 13 8324 z180 z181 step180 (PivotSteps.append 10051 mask 13 8311 z181 z182 step181 (PivotSteps.append 10051 mask 13 8298 z182 z183 step182 (PivotSteps.append 10051 mask 13 8285 z183 z184 step183 (PivotSteps.append 10051 mask 13 8272 z184 z185 step184 (PivotSteps.append 10051 mask 13 8259 z185 z186 step185 (PivotSteps.append 10051 mask 13 8246 z186 z187 step186 (PivotSteps.append 10051 mask 13 8233 z187 z188 step187 (PivotSteps.append 10051 mask 13 8220 z188 z189 step188 (PivotSteps.append 10051 mask 13 8207 z189 z190 step189 (PivotSteps.append 10051 mask 13 8194 z190 z191 step190 (PivotSteps.append 10051 mask 13 8181 z191 z192 step191 (PivotSteps.append 10051 mask 13 8168 z192 z193 step192 (PivotSteps.append 10051 mask 13 8155 z193 z194 step193 (PivotSteps.append 10051 mask 13 8142 z194 z195 step194 (PivotSteps.append 10051 mask 13 8129 z195 z196 step195 (PivotSteps.append 10051 mask 13 8116 z196 z197 step196 (PivotSteps.append 10051 mask 13 8103 z197 z198 step197 (PivotSteps.append 10051 mask 13 8090 z198 z199 step198 (PivotSteps.append 10051 mask 13 8077 z199 z200 step199 (PivotSteps.append 10051 mask 13 8064 z200 z201 step200 (PivotSteps.append 10051 mask 13 8051 z201 z202 step201 (PivotSteps.append 10051 mask 13 8038 z202 z203 step202 (PivotSteps.append 10051 mask 13 8025 z203 z204 step203 (PivotSteps.append 10051 mask 13 8012 z204 z205 step204 (PivotSteps.append 10051 mask 13 7999 z205 z206 step205 (PivotSteps.append 10051 mask 13 7986 z206 z207 step206 (PivotSteps.append 10051 mask 13 7973 z207 z208 step207 (PivotSteps.append 10051 mask 13 7960 z208 z209 step208 (PivotSteps.append 10051 mask 13 7947 z209 z210 step209 (PivotSteps.append 10051 mask 13 7934 z210 z211 step210 (PivotSteps.append 10051 mask 13 7921 z211 z212 step211 (PivotSteps.append 10051 mask 13 7908 z212 z213 step212 (PivotSteps.append 10051 mask 13 7895 z213 z214 step213 (PivotSteps.append 10051 mask 14 7881 z214 z215 step214 (PivotSteps.append 10051 mask 14 7867 z215 z216 step215 (PivotSteps.append 10051 mask 14 7853 z216 z217 step216 (PivotSteps.append 10051 mask 14 7839 z217 z218 step217 (PivotSteps.append 10051 mask 14 7825 z218 z219 step218 (PivotSteps.append 10051 mask 14 7811 z219 z220 step219 (PivotSteps.append 10051 mask 14 7797 z220 z221 step220 (PivotSteps.append 10051 mask 14 7783 z221 z222 step221 (PivotSteps.append 10051 mask 14 7769 z222 z223 step222 (PivotSteps.append 10051 mask 14 7755 z223 z224 step223 (PivotSteps.append 10051 mask 14 7741 z224 z225 step224 (PivotSteps.append 10051 mask 14 7727 z225 z226 step225 (PivotSteps.append 10051 mask 14 7713 z226 z227 step226 (PivotSteps.append 10051 mask 14 7699 z227 z228 step227 (PivotSteps.append 10051 mask 14 7685 z228 z229 step228 (PivotSteps.append 10051 mask 14 7671 z229 z230 step229 (PivotSteps.append 10051 mask 14 7657 z230 z231 step230 (PivotSteps.append 10051 mask 14 7643 z231 z232 step231 (PivotSteps.append 10051 mask 14 7629 z232 z233 step232 (PivotSteps.append 10051 mask 14 7615 z233 z234 step233 (PivotSteps.append 10051 mask 14 7601 z234 z235 step234 (PivotSteps.append 10051 mask 14 7587 z235 z236 step235 (PivotSteps.append 10051 mask 14 7573 z236 z237 step236 (PivotSteps.append 10051 mask 14 7559 z237 z238 step237 (PivotSteps.append 10051 mask 14 7545 z238 z239 step238 (PivotSteps.append 10051 mask 14 7531 z239 z240 step239 (PivotSteps.append 10051 mask 14 7517 z240 z241 step240 (PivotSteps.append 10051 mask 14 7503 z241 z242 step241 (PivotSteps.append 10051 mask 14 7489 z242 z243 step242 (PivotSteps.append 10051 mask 14 7475 z243 z244 step243 (PivotSteps.append 10051 mask 14 7461 z244 z245 step244 (PivotSteps.append 10051 mask 14 7447 z245 z246 step245 (PivotSteps.append 10051 mask 14 7433 z246 z247 step246 (PivotSteps.append 10051 mask 14 7419 z247 z248 step247 (PivotSteps.append 10051 mask 14 7405 z248 z249 step248 (PivotSteps.append 10051 mask 14 7391 z249 z250 step249 (PivotSteps.append 10051 mask 14 7377 z250 z251 step250 (PivotSteps.append 10051 mask 14 7363 z251 z252 step251 (PivotSteps.append 10051 mask 15 7348 z252 z253 step252 (PivotSteps.append 10051 mask 15 7333 z253 z254 step253 (PivotSteps.append 10051 mask 15 7318 z254 z255 step254 (PivotSteps.append 10051 mask 15 7303 z255 z256 step255 (PivotSteps.append 10051 mask 15 7288 z256 z257 step256 (PivotSteps.append 10051 mask 15 7273 z257 z258 step257 (PivotSteps.append 10051 mask 15 7258 z258 z259 step258 (PivotSteps.append 10051 mask 15 7243 z259 z260 step259 (PivotSteps.append 10051 mask 15 7228 z260 z261 step260 (PivotSteps.append 10051 mask 15 7213 z261 z262 step261 (PivotSteps.append 10051 mask 15 7198 z262 z263 step262 (PivotSteps.append 10051 mask 15 7183 z263 z264 step263 (PivotSteps.append 10051 mask 15 7168 z264 z265 step264 (PivotSteps.append 10051 mask 15 7153 z265 z266 step265 (PivotSteps.append 10051 mask 15 7138 z266 z267 step266 (PivotSteps.append 10051 mask 15 7123 z267 z268 step267 (PivotSteps.append 10051 mask 15 7108 z268 z269 step268 (PivotSteps.append 10051 mask 15 7093 z269 z270 step269 (PivotSteps.append 10051 mask 15 7078 z270 z271 step270 (PivotSteps.append 10051 mask 15 7063 z271 z272 step271 (PivotSteps.append 10051 mask 15 7048 z272 z273 step272 (PivotSteps.append 10051 mask 15 7033 z273 z274 step273 (PivotSteps.append 10051 mask 15 7018 z274 z275 step274 (PivotSteps.append 10051 mask 15 7003 z275 z276 step275 (PivotSteps.append 10051 mask 15 6988 z276 z277 step276 (PivotSteps.append 10051 mask 15 6973 z277 z278 step277 (PivotSteps.append 10051 mask 15 6958 z278 z279 step278 (PivotSteps.append 10051 mask 15 6943 z279 z280 step279 (PivotSteps.append 10051 mask 15 6928 z280 z281 step280 (PivotSteps.append 10051 mask 15 6913 z281 z282 step281 (PivotSteps.append 10051 mask 15 6898 z282 z283 step282 (PivotSteps.append 10051 mask 16 6882 z283 z284 step283 (PivotSteps.append 10051 mask 16 6866 z284 z285 step284 (PivotSteps.append 10051 mask 16 6850 z285 z286 step285 (PivotSteps.append 10051 mask 16 6834 z286 z287 step286 (PivotSteps.append 10051 mask 16 6818 z287 z288 step287 (PivotSteps.append 10051 mask 16 6802 z288 z289 step288 (PivotSteps.append 10051 mask 16 6786 z289 z290 step289 (PivotSteps.append 10051 mask 16 6770 z290 z291 step290 (PivotSteps.append 10051 mask 16 6754 z291 z292 step291 (PivotSteps.append 10051 mask 16 6738 z292 z293 step292 (PivotSteps.append 10051 mask 16 6722 z293 z294 step293 (PivotSteps.append 10051 mask 16 6706 z294 z295 step294 (PivotSteps.append 10051 mask 16 6690 z295 z296 step295 (PivotSteps.append 10051 mask 16 6674 z296 z297 step296 (PivotSteps.append 10051 mask 16 6658 z297 z298 step297 (PivotSteps.append 10051 mask 16 6642 z298 z299 step298 (PivotSteps.append 10051 mask 16 6626 z299 z300 step299 (PivotSteps.append 10051 mask 16 6610 z300 z301 step300 (PivotSteps.append 10051 mask 16 6594 z301 z302 step301 (PivotSteps.append 10051 mask 16 6578 z302 z303 step302 (PivotSteps.append 10051 mask 16 6562 z303 z304 step303 (PivotSteps.append 10051 mask 16 6546 z304 z305 step304 (PivotSteps.append 10051 mask 16 6530 z305 z306 step305 (PivotSteps.append 10051 mask 16 6514 z306 z307 step306 (PivotSteps.append 10051 mask 16 6498 z307 z308 step307 (PivotSteps.append 10051 mask 17 6481 z308 z309 step308 (PivotSteps.append 10051 mask 17 6464 z309 z310 step309 (PivotSteps.append 10051 mask 17 6447 z310 z311 step310 (PivotSteps.append 10051 mask 17 6430 z311 z312 step311 (PivotSteps.append 10051 mask 17 6413 z312 z313 step312 (PivotSteps.append 10051 mask 17 6396 z313 z314 step313 (PivotSteps.append 10051 mask 17 6379 z314 z315 step314 (PivotSteps.append 10051 mask 17 6362 z315 z316 step315 (PivotSteps.append 10051 mask 17 6345 z316 z317 step316 (PivotSteps.append 10051 mask 17 6328 z317 z318 step317 (PivotSteps.append 10051 mask 17 6311 z318 z319 step318 (PivotSteps.append 10051 mask 17 6294 z319 z320 step319 (PivotSteps.append 10051 mask 17 6277 z320 z321 step320 (PivotSteps.append 10051 mask 17 6260 z321 z322 step321 (PivotSteps.append 10051 mask 17 6243 z322 z323 step322 (PivotSteps.append 10051 mask 17 6226 z323 z324 step323 (PivotSteps.append 10051 mask 17 6209 z324 z325 step324 (PivotSteps.append 10051 mask 17 6192 z325 z326 step325 (PivotSteps.append 10051 mask 17 6175 z326 z327 step326 (PivotSteps.append 10051 mask 17 6158 z327 z328 step327 (PivotSteps.append 10051 mask 17 6141 z328 z329 step328 (PivotSteps.append 10051 mask 18 6123 z329 z330 step329 (PivotSteps.append 10051 mask 18 6105 z330 z331 step330 (PivotSteps.append 10051 mask 18 6087 z331 z332 step331 (PivotSteps.append 10051 mask 18 6069 z332 z333 step332 (PivotSteps.append 10051 mask 18 6051 z333 z334 step333 (PivotSteps.append 10051 mask 18 6033 z334 z335 step334 (PivotSteps.append 10051 mask 18 6015 z335 z336 step335 (PivotSteps.append 10051 mask 18 5997 z336 z337 step336 (PivotSteps.append 10051 mask 18 5979 z337 z338 step337 (PivotSteps.append 10051 mask 18 5961 z338 z339 step338 (PivotSteps.append 10051 mask 18 5943 z339 z340 step339 (PivotSteps.append 10051 mask 18 5925 z340 z341 step340 (PivotSteps.append 10051 mask 18 5907 z341 z342 step341 (PivotSteps.append 10051 mask 18 5889 z342 z343 step342 (PivotSteps.append 10051 mask 18 5871 z343 z344 step343 (PivotSteps.append 10051 mask 18 5853 z344 z345 step344 (PivotSteps.append 10051 mask 18 5835 z345 z346 step345 (PivotSteps.append 10051 mask 18 5817 z346 z347 step346 (PivotSteps.append 10051 mask 19 5798 z347 z348 step347 (PivotSteps.append 10051 mask 19 5779 z348 z349 step348 (PivotSteps.append 10051 mask 19 5760 z349 z350 step349 (PivotSteps.append 10051 mask 19 5741 z350 z351 step350 (PivotSteps.append 10051 mask 19 5722 z351 z352 step351 (PivotSteps.append 10051 mask 19 5703 z352 z353 step352 (PivotSteps.append 10051 mask 19 5684 z353 z354 step353 (PivotSteps.append 10051 mask 19 5665 z354 z355 step354 (PivotSteps.append 10051 mask 19 5646 z355 z356 step355 (PivotSteps.append 10051 mask 19 5627 z356 z357 step356 (PivotSteps.append 10051 mask 19 5608 z357 z358 step357 (PivotSteps.append 10051 mask 19 5589 z358 z359 step358 (PivotSteps.append 10051 mask 19 5570 z359 z360 step359 (PivotSteps.append 10051 mask 19 5551 z360 z361 step360 (PivotSteps.append 10051 mask 19 5532 z361 z362 step361 (PivotSteps.append 10051 mask 19 5513 z362 z363 step362 (PivotSteps.append 10051 mask 20 5493 z363 z364 step363 (PivotSteps.append 10051 mask 20 5473 z364 z365 step364 (PivotSteps.append 10051 mask 20 5453 z365 z366 step365 (PivotSteps.append 10051 mask 20 5433 z366 z367 step366 (PivotSteps.append 10051 mask 20 5413 z367 z368 step367 (PivotSteps.append 10051 mask 20 5393 z368 z369 step368 (PivotSteps.append 10051 mask 20 5373 z369 z370 step369 (PivotSteps.append 10051 mask 20 5353 z370 z371 step370 (PivotSteps.append 10051 mask 20 5333 z371 z372 step371 (PivotSteps.append 10051 mask 20 5313 z372 z373 step372 (PivotSteps.append 10051 mask 20 5293 z373 z374 step373 (PivotSteps.append 10051 mask 20 5273 z374 z375 step374 (PivotSteps.append 10051 mask 20 5253 z375 z376 step375 (PivotSteps.append 10051 mask 21 5232 z376 z377 step376 (PivotSteps.append 10051 mask 21 5211 z377 z378 step377 (PivotSteps.append 10051 mask 21 5190 z378 z379 step378 (PivotSteps.append 10051 mask 21 5169 z379 z380 step379 (PivotSteps.append 10051 mask 21 5148 z380 z381 step380 (PivotSteps.append 10051 mask 21 5127 z381 z382 step381 (PivotSteps.append 10051 mask 21 5106 z382 z383 step382 (PivotSteps.append 10051 mask 21 5085 z383 z384 step383 (PivotSteps.append 10051 mask 21 5064 z384 z385 step384 (PivotSteps.append 10051 mask 21 5043 z385 z386 step385 (PivotSteps.append 10051 mask 21 5022 z386 z387 step386 (PivotSteps.append 10051 mask 22 5000 z387 z388 step387 (PivotSteps.append 10051 mask 22 4978 z388 z389 step388 (PivotSteps.append 10051 mask 22 4956 z389 z390 step389 (PivotSteps.append 10051 mask 22 4934 z390 z391 step390 (PivotSteps.append 10051 mask 22 4912 z391 z392 step391 (PivotSteps.append 10051 mask 22 4890 z392 z393 step392 (PivotSteps.append 10051 mask 22 4868 z393 z394 step393 (PivotSteps.append 10051 mask 22 4846 z394 z395 step394 (PivotSteps.append 10051 mask 22 4824 z395 z396 step395 (PivotSteps.append 10051 mask 22 4802 z396 z397 step396 (PivotSteps.append 10051 mask 23 4779 z397 z398 step397 (PivotSteps.append 10051 mask 23 4756 z398 z399 step398 (PivotSteps.append 10051 mask 23 4733 z399 z400 step399 (PivotSteps.append 10051 mask 23 4710 z400 z401 step400 (PivotSteps.append 10051 mask 23 4687 z401 z402 step401 (PivotSteps.append 10051 mask 23 4664 z402 z403 step402 (PivotSteps.append 10051 mask 23 4641 z403 z404 step403 (PivotSteps.append 10051 mask 23 4618 z404 z405 step404 (PivotSteps.append 10051 mask 23 4595 z405 z406 step405 (PivotSteps.append 10051 mask 24 4571 z406 z407 step406 (PivotSteps.append 10051 mask 24 4547 z407 z408 step407 (PivotSteps.append 10051 mask 24 4523 z408 z409 step408 (PivotSteps.append 10051 mask 24 4499 z409 z410 step409 (PivotSteps.append 10051 mask 24 4475 z410 z411 step410 (PivotSteps.append 10051 mask 24 4451 z411 z412 step411 (PivotSteps.append 10051 mask 24 4427 z412 z413 step412 (PivotSteps.append 10051 mask 24 4403 z413 z414 step413 (PivotSteps.append 10051 mask 25 4378 z414 z415 step414 (PivotSteps.append 10051 mask 25 4353 z415 z416 step415 (PivotSteps.append 10051 mask 25 4328 z416 z417 step416 (PivotSteps.append 10051 mask 25 4303 z417 z418 step417 (PivotSteps.append 10051 mask 25 4278 z418 z419 step418 (PivotSteps.append 10051 mask 25 4253 z419 z420 step419 (PivotSteps.append 10051 mask 25 4228 z420 z421 step420 (PivotSteps.append 10051 mask 26 4202 z421 z422 step421 (PivotSteps.append 10051 mask 26 4176 z422 z423 step422 (PivotSteps.append 10051 mask 26 4150 z423 z424 step423 (PivotSteps.append 10051 mask 26 4124 z424 z425 step424 (PivotSteps.append 10051 mask 26 4098 z425 z426 step425 (PivotSteps.append 10051 mask 26 4072 z426 z427 step426 (PivotSteps.append 10051 mask 27 4045 z427 z428 step427 (PivotSteps.append 10051 mask 27 4018 z428 z429 step428 (PivotSteps.append 10051 mask 27 3991 z429 z430 step429 (PivotSteps.append 10051 mask 27 3964 z430 z431 step430 (PivotSteps.append 10051 mask 27 3937 z431 z432 step431 (PivotSteps.append 10051 mask 28 3909 z432 z433 step432 (PivotSteps.append 10051 mask 28 3881 z433 z434 step433 (PivotSteps.append 10051 mask 28 3853 z434 z435 step434 (PivotSteps.append 10051 mask 28 3825 z435 z436 step435 (PivotSteps.append 10051 mask 28 3797 z436 z437 step436 (PivotSteps.append 10051 mask 29 3768 z437 z438 step437 (PivotSteps.append 10051 mask 29 3739 z438 z439 step438 (PivotSteps.append 10051 mask 29 3710 z439 z440 step439 (PivotSteps.append 10051 mask 29 3681 z440 z441 step440 (PivotSteps.append 10051 mask 30 3651 z441 z442 step441 (PivotSteps.append 10051 mask 30 3621 z442 z443 step442 (PivotSteps.append 10051 mask 30 3591 z443 z444 step443 (PivotSteps.append 10051 mask 30 3561 z444 z445 step444 (PivotSteps.append 10051 mask 31 3530 z445 z446 step445 (PivotSteps.append 10051 mask 31 3499 z446 z447 step446 (PivotSteps.append 10051 mask 31 3468 z447 z448 step447 (PivotSteps.append 10051 mask 31 3437 z448 z449 step448 (PivotSteps.append 10051 mask 32 3405 z449 z450 step449 (PivotSteps.append 10051 mask 32 3373 z450 z451 step450 (PivotSteps.append 10051 mask 32 3341 z451 z452 step451 (PivotSteps.append 10051 mask 33 3308 z452 z453 step452 (PivotSteps.append 10051 mask 33 3275 z453 z454 step453 (PivotSteps.append 10051 mask 33 3242 z454 z455 step454 (PivotSteps.append 10051 mask 34 3208 z455 z456 step455 (PivotSteps.append 10051 mask 34 3174 z456 z457 step456 (PivotSteps.append 10051 mask 34 3140 z457 z458 step457 (PivotSteps.append 10051 mask 35 3105 z458 z459 step458 (PivotSteps.append 10051 mask 35 3070 z459 z460 step459 (PivotSteps.append 10051 mask 36 3034 z460 z461 step460 (PivotSteps.append 10051 mask 36 2998 z461 z462 step461 (PivotSteps.append 10051 mask 36 2962 z462 z463 step462 (PivotSteps.append 10051 mask 37 2925 z463 z464 step463 (PivotSteps.append 10051 mask 37 2888 z464 z465 step464 (PivotSteps.append 10051 mask 38 2850 z465 z466 step465 (PivotSteps.append 10051 mask 38 2812 z466 z467 step466 (PivotSteps.append 10051 mask 39 2773 z467 z468 step467 (PivotSteps.append 10051 mask 39 2734 z468 z469 step468 (PivotSteps.append 10051 mask 40 2694 z469 z470 step469 (PivotSteps.append 10051 mask 41 2653 z470 z471 step470 (PivotSteps.append 10051 mask 41 2612 z471 z472 step471 (PivotSteps.append 10051 mask 42 2570 z472 z473 step472 (PivotSteps.append 10051 mask 43 2527 z473 z474 step473 (PivotSteps.append 10051 mask 43 2484 z474 z475 step474 (PivotSteps.append 10051 mask 44 2440 z475 z476 step475 (PivotSteps.append 10051 mask 45 2395 z476 z477 step476 (PivotSteps.append 10051 mask 46 2349 z477 z478 step477 (PivotSteps.append 10051 mask 47 2302 z478 z479 step478 (PivotSteps.append 10051 mask 48 2254 z479 z480 step479 (PivotSteps.append 10051 mask 49 2205 z480 z481 step480 (PivotSteps.append 10051 mask 50 2155 z481 z482 step481 (PivotSteps.append 10051 mask 51 2104 z482 z483 step482 (PivotSteps.append 10051 mask 52 2052 z483 z484 step483 (PivotSteps.append 10051 mask 53 1999 z484 z485 step484 (PivotSteps.append 10051 mask 55 1944 z485 z486 step485 (PivotSteps.append 10051 mask 56 1888 z486 z487 step486 (PivotSteps.append 10051 mask 58 1830 z487 z488 step487 (PivotSteps.append 10051 mask 60 1770 z488 z489 step488 (PivotSteps.append 10051 mask 62 1708 z489 z490 step489 (PivotSteps.append 10051 mask 64 1644 z490 z491 step490 (PivotSteps.append 10051 mask 67 1577 z491 z492 step491 (PivotSteps.append 10051 mask 70 1507 z492 z493 step492 (PivotSteps.append 10051 mask 73 1434 z493 z494 step493 (PivotSteps.append 10051 mask 77 1357 z494 z495 step494 (PivotSteps.append 10051 mask 81 1276 z495 z496 step495 (PivotSteps.append 10051 mask 86 1190 z496 z497 step496 (PivotSteps.append 10051 mask 92 1098 z497 z498 step497 (PivotSteps.append 10051 mask 100 998 z498 z499 step498 (PivotSteps.append 10051 mask 110 888 z499 z500 step499 (PivotSteps.append 10051 mask 124 764 z500 z501 step500 (PivotSteps.append 10051 mask 144 620 z501 z502 step501 (PivotSteps.append 10051 mask 178 442 z502 z503 step502 (PivotSteps.append 10051 mask 250 192 z503 z504 step503 (PivotSteps.append 10051 mask 191 1 z504 z505 step504 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex10051

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness10051 : BoundedSquare 19 23 :=
  LiftTwo.bounded 19 23 Ex10051.P 10369 Ex10051.ops (by decide) (by decide) Ex10051.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness10051
