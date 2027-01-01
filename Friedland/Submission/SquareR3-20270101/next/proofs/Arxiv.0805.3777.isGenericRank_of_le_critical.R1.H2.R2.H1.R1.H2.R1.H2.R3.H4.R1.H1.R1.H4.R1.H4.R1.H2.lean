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
namespace Friedland.Binary.Ex11109
def P : Array Point := #[(1770881,4377093,2817873),(807918,6808436,6199317),(1589546,1975532,383330),(1866977,7126005,4566083),(882003,1805240,2356219),(84902,7508132,1131100),(542988,5699845,2014360),(2024727,4947611,6393518),(1072221,6922811,7995429),(1019065,7967206,4041859),(849209,3518378,2954683),(1925677,4862835,5118189),(1643745,2308636,2414895),(1740328,3779598,5648918),(636093,4132693,3013199),(2029624,5538540,4951609),(999497,5378749,7943222),(750884,8357217,7482165),(1223441,5873918,5316263),(1869948,7691861,7161979),(1904451,8241476,5209971),(458108,6654894,1110185),(1058406,2997817,6003051),(292079,690995,2602965),(591057,2720634,3254925),(293069,5140398,6278755),(1585037,967624,3476391),(198875,4080590,6953341),(1296814,4924740,5459582),(1676469,5286060,677155),(525350,2812453,12787),(2070433,7089025,4987673),(1907877,1597014,1613210),(1116867,2038731,5860137),(2061051,135972,2805165),(1478854,6136177,1342847),(1699149,2273632,2008367),(1262281,982594,1871481),(1891980,5916764,5346894),(308201,1849358,3759232),(650427,3121068,3176331),(207122,6665446,5958848),(1530569,1430105,7343584),(154650,2789516,5652037),(1885001,3574648,4766000),(1783573,6844376,7336154),(1434419,521709,3476293),(692474,843958,264623),(990156,6569275,3374461),(1174015,1227744,7312251),(211186,7174967,5887374),(741955,5852486,4760304),(910525,1835206,3508339),(663113,379451,6477564),(1281123,6854502,5554902),(1343066,4813938,5947574),(1914723,5320109,392417),(428821,7633768,1389783),(2027121,7856097,3735885),(1158727,4481178,535918),(1000363,5051373,2174554),(928396,5709196,5884745),(1814687,620731,1322771),(1093358,223949,3744379),(546292,1043910,4425605),(130610,5326766,7423461),(1688266,1581426,4087481),(1926161,5086336,7617191),(1150706,6963268,4709406),(1920980,4831444,5066530),(29448,1004079,6337466),(195606,3281703,581),(1509331,767825,7414483),(1761799,3104959,326403),(836394,6994795,4148861),(1489510,8225170,2734216),(1729826,973466,2617735),(1646365,305279,7027446),(1401219,5079338,3916576),(1311278,181501,418231),(2397,1632348,6786769),(1283242,8061715,6901475),(1035108,8142754,7340169),(1736575,1551658,8171988),(1819495,6023972,6815031),(698636,1039308,3482426),(511519,4020104,1577070),(1531506,1766444,4601673),(682003,6099821,8383746),(1475646,6717150,8078547),(1825511,512418,5310734),(132088,7859867,8208855),(400697,5698778,700173),(1923129,191115,7025027),(1190157,4565378,6086392),(464947,3570350,1094896),(500414,5205970,8278059),(1684737,851446,123559),(2029079,7012060,3370684),(298833,2180367,7965383),(1684390,587239,5691797),(1138733,1852451,3502119),(939461,603743,2652287),(191294,5426807,28461),(168708,2525488,1791175),(2082937,2938479,119885),(671204,3658009,6017352),(1835192,1512617,6331334),(1065229,512062,19777),(2092899,4224810,8222889),(1956295,3918581,6901572),(1026109,330333,5668702),(228711,5003679,4432088),(632180,846589,5134348),(1156092,5866348,820275),(610462,8289918,1597694),(1481767,3282263,997439),(261748,1672318,5103291),(1148067,2182156,5446434),(697829,3007780,1665277),(1708061,7586646,7328740),(1934098,6137092,2536850),(1133057,3944460,2348666),(426146,7032393,5775893),(2021316,7569077,8208381),(1676521,7704786,1528582),(1264972,4779565,840377),(1147625,1421237,3989668),(1232323,5852708,7163353),(603262,5642519,7740754),(933210,1706367,3327729),(192167,8108000,5265019),(1250505,6436985,682375),(1673392,486967,183254),(807197,6615662,2304467),(664896,5672392,7666191),(1207228,1327151,3799857),(507736,7091936,6709415),(608866,1358570,6646643),(385601,2871526,971228),(397183,4441552,7225611),(1722742,2102918,2151584),(391601,983253,1119213),(69149,5006250,5482518),(1285079,7729418,4369337),(2057935,3710400,6855785),(1377115,5583507,5459166),(545378,1466493,5410155),(999358,110762,2911292),(144883,3956281,965608),(188376,5714997,7313724),(1423388,3438536,1295538),(1588811,7550570,2335471),(273101,4774064,7140717),(1838721,7338394,155813),(313630,4266448,354819),(1936471,7696642,341109),(81038,2612599,1725837),(1766768,5443649,5712615),(168293,2996006,2178265),(1883606,3260168,4683828),(1466587,7026812,2640006),(1935845,5516485,7939839),(1739296,2104976,3077729),(1133721,1286920,7872196),(1433401,4702656,4760265),(820608,5795042,7632385),(1757131,104324,7125601),(1479087,3841599,352360),(1100112,6220777,7099782),(578047,663320,6284199)]
def ops : ℕ := 0x4000fffffff0010002000c0070014009001800b002000a00300110034015003800f0043fff00480130058014005c0180074019006c01e0080023006801c007c0240094021008802600a002a009c02900b002b00b802d00bc03000d003100cc03500e003900d803200e8037fffc03b00f004000f403e0114041010804900fc046011c0430128044012c04c012004f014004e0137fff0144052014c0540158055016005a016c057016405c0174060017c05e01840620190065018c06601a006c01a406b01a806701b806f01c007101d007201cc07601d406d01dc07901e807801fc07b01f808101f3fff01f4080020c0840208086021c085022008b022408e022808c023c08d0240093024bfff024409602540940260099025c09a026c09f027809c029409d02800a602840a2028c0a702a40aa02900ad02a00ac02b80af02ac0b202c00b302c40b502dc0b402e00b902e80bb02d80bcfffc0bd02f80c002fc0c703040c403180c203140c303200c903280cb03300cf03340d003380d1034c0d503480d703600d9035bfff03700da03780df036c0e103500dd03880e003900e7038c0e603a80e803b80eb03940ef03c80e903b00ed03c00f103d40f303d80fb03d00f703e00fa03f40fe03fffff040010303e40fc0408105040410404201070418109042c10a043410c044010f04441130448116fffc10e04501170454119046011a047011b047411e047c12004881230484124049412804a412a049812704b012b04b812f04c013104cc13204e812d04d013604d413704e013904f413c04ec13efffc14004fc1410508144050c1450518148051c149052c14a053814d053014f054415305481500567fff05581540554158055c15c056c15e057415a0584162057c1640580163059c169084c16805a8212059421405ac21108542180870216085c21e086421b0884223086821d087c2220880225059bfff089c22608a422b08c022408a822c08b422808c423208d022e08cc22f08d423608ec23708e8238090423cfffc23908f424008f82420914244090c23f091c249091824a092024c092c24e093c252094024d0944254094c2550958257096825b09702590978258097425f09842620980264099c16c099bfff099426809a426a09ac26309b026d09bc27109d426e09c027309c827409d827909e027b09f0277fffc27d09e827e09fc2810a082830a002850a102890a202860a1c28c0a3428f0a3828a0a2c2900a4c2980a542910a5c2990a482940a5829a0a7829d0a6c29c0a8429f0a9c2a20a8c2a505b7fff0a902a00aa82a60aac2a80aa42ad0ab82b10ad42ac0ad02af0acc2b00ac82b80adc2b60ae42bcfffc2ba0aec2bd0b002be0afc2c20b202c10b0c2c40b182cd0b142c70b282c90b2c2cc0b3c2d00b382d20b442d40b582d30b542d70b602d90b782dd0b682db0b702e20b7c2e70b802e10b9416f0b8ffff0b902e60ba42e80ba82eb0bb42ee0bc02ef0bc82ec0bcc2f90bc42f40be02f70bd82f50bfbfff0be82fb0bf02ff0bf43010c003020c0c3040c183050c1c3080c2430a0c2c30e0c4830c0c3c3130c343150c503100c583110c5c3190c6031a0c6c31c0c7431e0c8431f0c803220c9032305bbfff0ca03260c9432d0c9c32a0ca432b0cb032f0cb83330cc83340cc43300ce03350ce83370ce43360cf3fff0cf43400cec33e0d083430d1433f0d043480d103490d183470d2834b0d3034e0d4034f0d4434d0d483530d583540d543580d6835c0d5c35d0d6435e0d6c35f0d803610d8c3620da01700d97fff0d903670da43660da836b0db03700dbc36e0db43710dc83730de83740dd43770de037c0dd8379fffc37b0df43800df837f108c3811090422109842b10a042510a442710b042d10a842e10c443310bc43210d043010d443610dc43910e843810ec43c10f443e10fc4421110441110038305cbfff1118447110c449112044b113444a11304521138453113c45111144501150455115c458115845dfffc45b116445a1170460117c45e118446411a04621194466118c469119c46a11ac46c11b447011bc46e11c447311d047211d447711e047911d847a11ec47d11fc47e120447c12004830e181751208484fffc485121c4881224486122848f122c491123048e124048d124c49212604951250497125849afffc49f126c499127449e12704a012884a312904a112984a712a04a512a44aa12b04af12c84ae12ac4b012b44b112cc4b412d44b712d84b912f84c012e84bc12e04bd12ec4bf130c38205c44c113104c5130bfff131c4ca13204c613244cb13304cd13384cf13404d213504d513444d313584d7fffc4d913604da136c4e013744df13704e1138c4e213784e613904e513a04e9139c4eb13a84ec13b44ee13d44ef13c44f013cc4f413c84f613dc4f913f450013e04fa13f04fe13ec5020e1017313fc501140c504fffc506142050514285071430509142c50d143c50e144c512145851114405171453fff1468518145451d147051b146451f1488520148451e1490525149c529148c52614ac52814b052a14b453014b853114c853414bc53514e053314d853a14ec53714f453914f0541150038705d853e14fc5421510545fffc54315245461520547152c54d152854c1538552153c55115405531554556fffc554155c558156455a1570560157455b157855f15a0562158c56415a45611598565159c56b15b056d15a857115b856f15dc57015c857315d057515e057615e857915ec57c15f857d0e14174fffc57f1600581160858316245841614587161858a162058b163458c164058f164c592164458e1653fff165c595165859818cc63518d063d18d863818e463a18ec63c1900643191463f18dc63e1908646190464719106481930649192c64a193464e1940651193c652194c6541954659166c38a05e465afffc656195c658197065d196c65f1980662197866119906651998667198c66819a866919ac66cfffc66d19b867119bc67019d067519c867819d867319e467719ec67c19fc67d19f868019e86821a046841a246851a186831a1c6881a2868c1a3468b1a386901a446921a4c68f1a5059a0e241781a54699fffc6971a586981a6869e1a8869b1a7469f1a706a11a8c6a41a806a51a986a81a9c6aa1aac6aefffc6a91acc6ac1ac06ad1abc6b11ac86b41ad86b71ae46b81ae86b51aec6bc1af46c41af86c11afc6c01b086c51b2c6c61b206ca1b246c31b346c71b306ce1b546d11b406cf166438805dffff1b506d81b4c6d21b586d71b646da1b706dd1b6c6de1b7c6e41b806e11b886e31b946e61b9c6e8fffc6e91ba86ee1bb46ef1bc06eb1bc86f91bd06f11bb06f51bcc6fa1c046f61bdc6ff1bec6fd1c1c6fc1bf87001be07041c1870a1c147021c247031c2070d1c3870f1c5070b1c4059c0e2c17a1c4470c1c4ffff1c547121c5c7191c587181c7071a1c7471e1c6c71f1c887211c807231c907251c98727fffc7281ca472c1ca872e1cac72d1cbc7361cc87311ccc7301cdc73c1cd47391cf47341ce073a1cec73e1d0473f1d007441d0c7421d187451d287491d2c7481d1c74e1d3474c167438c05ec752fffc7531d3c7501d547511d507561d647571d6875c1d6075b1d747671d8075e1d7c7641d847621d947631da47661da076ffffc76a1db076b1db476e1dc07751dc87731dc47741ddc7761de477b1df077a1de077d1df87801e087831e0477f1e147841e1c7861e2478a1e2c78d1e3059f0e3817dfffc7881e387911e3c7921e407931e507951e607991e6c7971e5879a1e787a01e7079d1e8c7a11e8879f1e93fff1e947a61e9c7a81ea47aa1ec07ab21207ac1eb88441eb48462124847212884c212c84d2138852214084f2144853215085921548452160857216c85a215885c217c7af167838d05f3fff218885d21788602190861218c86621ac86521a086721a486a21b086d21b887821bc87021c8871fffc87321d487621e487721e887421ec87c21f887d220088121fc882220c8862210885221c88a2220889223088b224088d2238892225088f22588952244899224c89722788981ec45a00e3c17efffc89a226c8a022748a2228489f22708a322908a522988a722a88a822b08a922ac8ad22b88b022bc8b3fffc8b122d08b222dc8b522e08b622ec8ba22f08bd22e48c622fc8be23108c023048c3231c8c923288c823088cb23148ce23308d2233c8d123408cd23588d323508da23547b4168c3920607fff235c8d8236c8d923708dd23788df23808e2238c8e423a08e623848e523a48ea23c08eb239c8eefffc8ed23bc8ec23c48f523c88f423cc8f723d88f823e48fa23ec8fc23f490023f890123fc902240c90624109072424908241490a243890c24349102444912242c914243c9161ecc5a20e44180fffc918244c91e24649152470917246891b248091d247c9232488921249c92424a4925249892b24b3fff24a092a24b492f24c093524cc93124b893224d093624e493724e093b24f093d24fc93a250894324f8940251094a25049462514947252094c252494b253494e253c955254c7b5169039306089502553fff254895625449572560959256895b257896025709612574963257c9622590967259496625a896925a3fff25ac96e25b096d25bc97225cc97025c497525d097725d897825e497c25ec97f25f897d25e8981260898026109852618983261c989262098c263498b263898a1ec85a10e4017f263ffff26409912648993265099726589952660999266899b267899d267099f26809a326889a126989a5fffc9ab26a09a9269c9aa26b49ac26b89b026909af26c49b226cc9b426d49b626e09b726e89b926ec9be26f09c026fc9c326f49c527049c229609c42718a562954a59271c7b61694394060ffff2968a572970a5b2974a61297ca632980a5e299ca652998a6429a8a6929a0a6229b0a6b29cca6dfffca6e29bca7229c4a7029d4a7429d8a7729e4a7a29eca7d29e0a7c29f8a7f2a00a812a10a822a0ca852a1ca8a2a18a882a24a8b2a30a8f2a38a8d2a40a942a48a912a589c81edc5a60e541842a4ca952a63fff2a5ca9a2a6ca9c2a64a9e2a74aa02a84a9f2a8caa42a88aa72a94aa82a98aaa2aacaacfffcaa92ac4aad2ab8aaf2accab52ac0ab62ac8ab42adcab92aecab82af4aba2af0abe2afcac02b0cac12b08ac52b10ac62b24ac72b28ac82b34acb2b3cacc2b38ad027287b916a0397061bfff2b4cad22b44ad72b74ad42b60ad52b68ad62b6cad92b80ae12b70adf2b88ade2b8cae52b90ae62ba8ae7fffcae92bb0ae82bacaed2bb8aef2bc0af12bc8af32bd0af52bd8af82bdcaf92be8afc2bf8afb2c08afd2c00b032c04b042bfcb0b2c1cb052c18b082c28b092c309cd1ef05ab0e68189fffcb0d2c38b102c54b0f2c44b132c50b162c48b182c64b172c68b1b2c70b1d2c78b1f2c8cb212c8bfff2c80b262c94b242c9cb292ca0b2a2cacb2f2cb0b2d2cc0b312cc8b2e2cccb342cd8b372cd4b382d04b392ce8b3c2cf4b3f2cf8b402cecb422d10b432d18b472d14b48272c7ba16a4398061cb49fffcb4a2d30b4d2d2cb4e2d48b502d44b4f2d4cb562d50b572d54b592d60b5a2d70b642d78b5b2d88b5dfffcb612d7cb632d80b662d9cb6a2d94b6b2da0b6d2da4b6c2dc0b6e2dbcb722dc4b742dccb762dd4b772df0b782de4b7e2de8b7b2df4b812dfcb802e20b862e0c9c91ee05a70e58185fffcb822e1cb8a2e14b842e24b8b2e34b912e38b8f2e50b8c2e48b932e58b972e64b902e60b952e6bfff2e70b9d2e6cb9e2e7cba12e88ba02ea0ba52e8cba62e90ba72eb0bab2eb4baa2ec0ba92ebcbae2eccbb12ed8bb22ed0bb72ee4bbb2ee8bb52ee0bbd2ef0bc62ef8bc027387bd16b039b0628bc3fffcbbf2f04bc52f1cbc22f20bc42f24bca2f38bcc2f44bcd2f48bcb2f3cbd32f40bd42f54bd6fffcbd82f6cbda2f78bd72f70bdf2f64c673198c6831a8c6931b0c6f31b4c6b31d4c7231c0c7631b8c7131ccc7431e0c7a31ecc7731e4c7c31f4c803208c7f3204c862f809cf1ef85ad0e7018b31f8c85321cc8a3213fff320cc89322cc883234c8c3238c8f3240c933244c953248c943258c973260c993268c9c327ffff326cc9e3284ca03288ca33290ca63294c9d329cca832accaa32b0cad32b8ca932c0caf32c4cb232d0cb632e0cb532cccba32dccbe32e4cbd32ecbdd27307bb16a83990620cbf32f0cc3fffccc23300cc53324cc13310cc73318cca332cccd3320cd03330cd13338ccf3348cd5fffccd43360cd6335ccd33364cdc3368cde336ccdd337cce03390ce1338cce233a8ce5339cce83398cee33a4ceb33b0ced33c8cf033bccf133cccf533d0cf733e0cfa2f849d01efc5ae0e7418cfffccfd33d8cfc33f8cff3404cfb33e4d003408d0e3410d033418d05341cd083428d093430d0f342ffff3434d103444d15344cd143448d16345cd193468d18346cd1c3474d1e347cd203484d22348cd2534a8d273498d2834acd2d34c4d293490d2c34ccd2f34b8d3034d0be4274c7c216c43a0063cd36fffcd3834c8d3a34d4d3e34dcd3b34fcd3934f4d443500d413518d3c3508d453524d433520d4a3534d4bfffcd4c3538d47353cd513540d523550d53355cd563564d553568d5b3570d583574d5e357cd603588d613598d64358cd6a35a0d6535a4d6735b0d6e35b4d702f949d41f0c5b20e84190fffcd6b35bcd7135c8d7335d8d7435e0d7735ecd7535f0d7935e8d7e35f4d7f3608d80360cd813613fff3618d893614d8a3620d87362cd8c3634d903644d943638d8f3654d92364cd963668d9b365cd9c3660d993674d9e368cda1367cda43680da53698da736a4da236a0be327487c116c039f063bfff36acdaa36b4daf36b8dac36c0db136c8db436e4db636e8db336e0db536ecdc036dcdc136f0dbdfffcdc436f8dc33718dc236fcdc53720dc73728dcd3724dcb3738dd03730dcf3744dd2374cdd53750dd73758dd83764ddb3788ddc3768ddf3774dde378cde03784de52f889d11f005af0e7818d37a3fff3790de6379cde937acdea37b4dee37c4dec37bcdf037c8df339e4df439dce7839f0e7b39e8e7e3a03fff39fce7d3a04e823a0ce843a14e863a28e883a34e893a1ce8b3a3ce903a38e923a30e973a4ce913a54e943a58e983a64e9a3a78e9c3a84e9b3a74ea037d8be627547c416cc3a20644e9f3a88ea3fffcea73a90ea63a94eaa3aa4ea83aaceae3ab4eac3abceb13ac0eb23adceb33ad4eb4fffceb63ae0eb93ae8ebb3af0ebe3af4ebf3b00ec23b04ec53b0cec43b18ec73b20ecc3b28ecb3b38ec93b34ed03b3ced43b60ed23b5ced13b4ced53b68ed63b74df52fa09d71f185b50e901933b64edbfffcdf93b80ee13b70ede3b7cee23b8cee53b9cee63b90ee93ba8eeb3ba0eec3bb4eef3bbbfff37dcef03bc4ef53bc8ef43bccefc3bd8ef73be4efa3be0eff3becefd3bf8f003c1cf013c0cf043c08f053c18f093c20f0d3c28f0b3c38f0c3c48f0f3c44f1437e0be727587c516d03a3064bfff3c54f133c58f183c70f103c64f173c68f1b3c78f1d3c7cf203c8cf253c84f263c88f243ca0f27fffcf293ca8f2b3cb8f2d3cbcf2c3cc0f313cc8f343cd4f333cdcf363ce0f3a3ce4f3c3cecf3e3cf4f3f3d04f403d24f423d14f443d0cf4a3d18f4d3d3cf483d1cdfe2fb49dc1f2c5ba0ea4198fffcf503d2cf4c3d38f513d48f563d50f533d54f593d5cf583d68f5b3d70f603d84f5d3d7cf623d7bfff3d94f633d98f643d9cf6a3da4f683dacf6c3db4f6f3db8f713dc0f753dccf723dd8f743ddcf7b3de8f783de4f7e3df4f7c3dfcf803e10f823e04f863e0cf8537e8be927607c716d83a50650f88fffcf8a3e1cf893e30f8b3e3cf8e3e58f913e40f8d3e48f933e5cf943e60f953e68f9e3e64f9f3e77fff3e70fa23e6cfa03e84fa33e90fa63ea0fa93ea8fa73eb0fab3eb4fa53eb8fb03ebcfb13ec8fb43edcfb33ed4fb63ee4fbc3ee0fbb3ef4fbf3ee8fbe3f08dfb2fa89d91f205b70e981953f13fff3f00fc13f14fc33f18fc73f24fca3f20fcb3f30fd03f38fd13f34fcf3f48fd33f58fd43f5ffff3f60fdb3f64fda3f74fd53f9cfdc3f78fe13f7cfe23f80fe33f90fe63f94fe83fa8fe93facfed3fb0fee3fc8ff03fbcff13fd4ff63fdcff33fd0ff83fe4ffa3810bf327887d117003af067bfff3fed0023ffcffd4004ffc4000ffe400d00740250054011006402900b403100f4021088422d015fffd08e4229089423d090423108d4245095424909342510974265096426d09c426109e42690a1427d09d42810a2428d0a542910a842990a742a90a942ad0ac4034dfc2fac9da1f245b80e9c19642b50b1fffd0b042bd0ae42d10b542d90b342e50b842c90b742f90ba42ed0bd42fd0bc43050c043090c3fffd0c443150c743210c643290cc43390c9432d0cf43410cd43490d5434d0d143590d443610df435d0da43710dd43810d943790e3436d0e143910e743b50163814bf4278c7d217043b0067ffff43890e843a50e643950ea43b10ee43bd0eb43c10f143c90f343d90f743e10f943e90f443d50fb43f3fff43fd0fe43f5103440110144111054419102441d10e4421109442910c442d10f4441114443511144491134459115445d1184471119446911b447511e4038dfd2fb09db1f285b90ea0197fffd11f44811224485124448d12544a512644a912b449d12c44a113044b912d44c913144d112f44cd13544dbfff44dd13844e513a44f513b44fd140450d13e450513c450914645111494529145452d1484535147453114e454514f45491534551155455915945410113800bef27787cd16f03ab0669157456115cfffd15a457515b457915f458116245851634591167459516645a916b45a516c45a116d45bbfff45c516f45c117245cd17545dd17445d917845e517a45ed17e45f117f45f51804609183460518446251854619187462918b463118d4639188463d190405ce062fd49e41f4c5c20ec41a04645194fffd1974649195464d196466119a466519c467919d466d1a0467d1a546911a346851a846a7fff469d1a246991ac46b91ab46a91b046b51b246cd1af46d91b846d11b146dd1b946e91b546fd1bb46f11bd46f91c047051c4470d1c2471d1c547191c8472501a3824bf8279c7d617143b4068d1ca472d1ccfffd1cf47411d247351d1474d1ce475d1d447551d8476d1dd47651d647691dc47811e1fffd1de477d1e247951e6478d1e8479d1e947911eb47b51ea47c11ec47bd1f147b91f247cd1f647d51fb47dd1fa47e11fd47d11fe47e51fc48011ff48092014064e082fdc9e61f545c40ecc1a2fffd20348192054829204481d20b4825208483120d483920f4845212484d21048612144855216486521a486d217fffd21e487521c487d2224881228489922748a922b4a692994a6d29e4a7129d4a812a34a7d2a14a892a44a952a94a9d2af4a992a84aa92b048b101b3828bf927a07d717183b50693fff4ab52ac4ac52ae4add2ab4ac92b54acd2b44ae12b64ae52ba4aed2bd4af12be4b012c24b052c3fffd2c44b252bf4b152cb4b1d2c64b212ca4b3d2cc4b392cd4b412d24b452d34b512d74b612d64b652d54b692dc4b6d2dd4b812e14b792df4b892e64b8d22e4074e0c2fec9ea1f645c80edc1a6fffd2e44b952e94ba12e74bb92ea4bbd2ec4bc12f34bd12ed4bc92eb4bd52f64bfd2f84bc52f74be52fb4bf52fc4bebfff4bf93004c053024c0d3054c1130a4c1930c4c353084c253074c2d3104c3930f4c493114c4d3144c593154c5d31e4c6531d4c9531b48a5018381cbf627947d4170c3b20687fff4c6131a4c713244c9931f4c853224c8d3284c8132b4c9d3294cb132a4cb532f4cb93304cc93314cd7fff4ccd3364cd13384ce53374ce933b4cf933c4cfd3404d053434d153474d113484d0934a4d313494d1934b4cf53504d353524d3934f4d453554d592324084e102ffc9ee1f745cc0eec1aafffd3534d513574d6535b4d7935c4d693624d813634d753584d7d3654d993614d913674da136a4da7fff4dad36c4db536f4db93704dc53734dc93744dd93754ddd3784de537b4df137f4de937e4df53814e093884e013834e153864e313844e253874e3538a48b501c382cbfa27a47d8171c3b6069538b4e3938f4e413914e493934e53fff4e593984e553974e6539a4e6d39d4e7d39c4e793a04e853a34e893a54e993a4fffd3a74ea53a84ea93ac4ead3ad4eb93af4ec93b44ec13b54ec53b34ed93bb4edd3b84ef13b94ee93c04ef53be4efd3c14f113c24f0d2314080e0f2ff89ed1f705cb0ee81a9fffd3c84f193ca4f1d3c54f2d3c94f313ce4f3d3d14f4d3d04f353d54f513d94f613d64f493da4f6d3de4f5ffff4f713df4f753e04f853e34f953e24fa13e74f993e94f913ec4fb53eb4fa93f14fc93f04fb93f74fd53f84fd93ef4fcd3f94fd13fe4fe93fb48bd01e3834bfc27ac7da17243b8069ffff50053fd4ff13ff50014065009405500d4045029407502d408502540c503940f504141150494135067fff505140d5059417505541a506141f507141e506d41d5099421508d420508942450a1427509542950b542a50b142b50bd42e50c543350c143750e52354090e1330089f11f805cf0ef81ad50ed43d50f943a50e143ffffd43c510144252a94ad52b14ab52b94b052bd4b252d54b152e14b352d14b7fffd4b652e94bb52e54bc52f54bf52f94c253054c853114c753014c353154ca53194c9532d4cc53354d453394cf53414d1534d4d253594d9535d44448cd0223844c0027bc7de17343bc06ad4da5363fff53554dd538d4db53714e253794e053854df53914e853954e6539d4e953a94ec53bd4eb53b7fff53c14f453b94f153c94f553dd4f353d94fb53fd4fa53e14fe53f550053f14f9540550254115035415508541d509541950d542d50c545550a5105230407ce0e2ff49ec1f6c5ca0ee41a854395105451511543d5135449517fffd5165469518546d51c5465524547d51d547952054895215497fff549d523549952854a552c54ad52a54b952f54b553254c153154cd53654d153554dd53954e953b54e153c54f953d54fd5405505542550d544551944348d90253850c0327c87e117403bf06b9545fffd5485529549551d54b553554e5531552555154f554155355455555559558555d55a556d55d556555c557bfff558155f55855635591565559956a558956e55b556755a557255a156b55b156f55c557055d157555cd57655dd57855e957c55e557d5115234408ce1230049f01f7c5ce0ef41ac55fffff55f958155ed583560958056115865635585561d5895631588562958e564558f562d5925641594564ffff56595955661599566d597567559e567159a567d5a256915a156815a356995a856955a756a55ac56b55aa56ad5b056b95b156cd5b256bd44e48f502c386cc0a27e47e8175c3c606d7fff56d55b456d95b756e55ba56e15bc56f55bb56f95c057095bf57055c4570d5c557215c6571d5ca572d5cd573bfff57315d0573d5d157495c9574d5d5575d5de57515d657615d957695e0577d5db57755dc57855e2578d5e957915e857955e757995eb512d23a40a4e18301c9f61f945d40f0c1b2fffd5ea57b55ec57b95f157c15f557bd5f257d95f757e55f357e95f457e15fd57f95fc57fd5fb5811600fffd6065809601580d609581560b582160c581d60a583560e583d610584d6125845614585561a58616165871617587561e586561f586d62258a14474905030387cc0e27f47ec176c3ca06e5620fffd621588d6255891626589d62958a962b58b162f58b563658c563558b963258cd63458c163cfffd63858e563758ed63a590963d58fd63e59016415911648592964b592564e593d64d594164c5945652594d658595965f5b016555aed6bc5af5657513d23e40b4e1c302c9fa1fa45d80f1c1b65af96c15afd6c45b096c3fffd6c75b216c55b256cb5b296c65b396cd5b316d35b3d6d05b556d45b5d6d25b656d6fffd6d85b6d6df5b716da5b756e15b816de5b916e65b896e95b956e75ba96eb5b8d6ec5bb96ed5bcd6ef5bc16f15bd16f25bd56f85981451490102f3878c0d27f07eb17683c906e3fff5bd96f75bf96f95c056fb5be96fc5bf57025c0d7005c117055c1d70b5c197095c357085c3170afffd70e5c417125c517135c3d7155c457175c657185c6971d5c6d71c5c8171f5c797215c897235c957245c9972a5ca17275cad7295cbd72e5cc1661514123f40b8e1d30309fb1fa85d90f201b75cb1732fffd7315ccd7345cd57375ce97365ce573b5ce173c5cf573e5cfd7405d057475d097435d1574afffd7495d197485d2d74e5d3174d5d3d7555d457545d4d7575d417565d497585d757595d6975c5d797605d8d7625d857645d7d7655d99767596544648dd0263854c0427cc7e217443c006bffff5da57685da976c5dad76d5db97715dcd7705dd976f5dd17775dd57785df577b5de577a5e0577ffffd77c5df97805e157825e117885e297835e197875e3178f5e3578b5e397915e417925e517955e5d79c5e4d7985e5979e5e6d79a5e7d7995e8d662512124240c4e20303c9fe1fb45dc0f2c1bafffd7a75e957a25e857ab5e757a45ea17a65ea57ac5ea97ae5ec17b15eb57af5ec97b45ecd7b55ee17ba5ef17bd5eed7b9fffd7b65efd7be5f017c15f0d7c25f117c65f1d7c55f257ca5f217cb5f3d7cc5f417d15f497d45f4d7d65f357d85f557d7591d4364895014380cbf227847d016fc3ae06757d95f6d7dcfffd7dd5f7d7de5f697e25f817e15f997e35f917e75fa17e95fa97ed5fad7ec5fc17eefffd7ef5fcd7f25fe17f15fd57f75fd17f95fd97fa5ff58005ffd7fb5ff9802600580360158046019807602180b602580a603180e60358116049663514924540d0e233048a011fc05df0f381bdfffd80f60598146041819605d815606181b607181a607581f6085820607982260958236091827609bfff60c182b60b182d60bd83160c983560cd83660d183760e582e60ed83860e983c60f5844610183e60fd842610d8466115847612584a612184b5991454490d0323884c1027fc7ee17743cc06effff613d84d633184e6131850633d85163358ce63418d263458d363598d963618d4635d8d563698db63718de63858ddfffd8df638d8e463898e6639d8e063958e863a98eb63b58ec63a58ee63bd8f063c58f263cd8f563d18f863d98f763e58fb616d6545125238409ce1630149f41f8c5d20f041b0fffd8fc63fd8fd63e9903640190163f9905640990d6425906641d908641190a6439911643190b6443fff6451918643d9156449913645991b645d919646991c647592164819256479923647d922649192664a592764a192c64ad92d64bd93164a9852599545649210373898c1528107f317883d10703fff64c192e64d193864d593364c993664dd93b64e593c64f593a650194464f994164fd942651d946fffd9436521945652594a652d94f653594e65419526531951654d9556551958655995b6565957657195d657995a65859606589963657d9646171666515524440cce223044a001fbc5de0f341bcfffd667659d96565a996d65a196665a596b65b196e65d597065c597465bd97665cd97765c997865e597a65f3fff59a997b65fd97d65f99816609985660d980661198a661998b6621989663198d663d98e661d9916641992664d994665d99b665985359a5453491d0363894c14280c7f217843d006fd9956663fff666599a667199d668d99e667d9a466819a166959a666a19a2669d9a966ad9ac66b99aa66b7fff66bd9b166cd9b066d59b466c99b866d99bb66e99b766e59bc66f99bd67059c366fd9c267199c4671d9c067159c8672d9cc67259ce6169668515d24640d4e24304ca021fc45e00f3c1be672bfff673d9cd67419d267519d1675d9d367559d667659dc67759db67619de67819df67699e167899e4679d9e6fffd9ea678d9e567ad9e967b19ed67bd9e867c99ee67c19f567c59f767cd9f467e99f867d99f967ed9ff67f5a0267f9a0167f185959b1458492903938a0c1728187f517903d3070bfff6811a00681da05680da096821a06682da0a6835a0c6839a106845a0f6849a14684da16687da19fffda186855a1a685da1b6871a1d6879a246885a236881a256889a2668a1a2768a5a2a68ada2d68b1a3068b9a3368bda3468d5a3168dda32617966b516924940e0e273058a051fd05e30f481c1fffda3668eda3868e9a3d68e5a3c68f9a3f6909a416901a47690da4a6911a456925a46692da4c6939a486943fff6949a4f6945a556935a56695da536951a586975a5a696da59697da606979a5c6985a62698da6669a5a6469b1a6d69b9a6b69bd85d59d945b495104338c8c2128407ff17b83dd0733fff69a9a7369c1a7169c9a7469d9a7569dda7869eda7969e9a7e6a11ade6b81ae16b8da826b75adffffdae46b89ae66b95ae76ba5ae86ba9aec6badaef6bb5aee6bc1af26bc5af36bd9af46bd5af76be5afa6be1afb6bf1afd6bfdb036c05a7c617d67951652574118e353090a1320085f10f801cffffda866c09b006bf9b056c11b066c21b076c25b106c29b0c6c39b0b6c3db0d6c45b136c55b126c53fff6c59a816c5db186c7db196c6db1e6c69b1d6c71b206c8db216c89b246c99b256ca5b286ca9b2b6cb1b276cb5b2e6cc9b306cbdb336a0d86059dd466495504438ccc22284480017bc3de0737fff60a58286185855618d862619186561c986661a1869619d86a61c587061d587361d187a622187661dd879fffd87c61ad858610582a604d7fc5f957ce5edd7a05e257725d6d7445cb57165bfd6e85b45b376cc5b346cd5b366ce5b386ce9a8961e167851952564114e34308ca1220045f00f7c1ce6cfdb3b6cf1b41fffdb3d6cf9b436d01b446d09b456d1db486d25b466d31b4a6d35b4e6d41b526d3db4b6d45b536d51b55fffdb576d61b566d65b5a6d6db5d6d89b5f6d79b606d71b616d91b656d9db636db1b706d99b686da9b6b6db5b696995854590d432488501037fcbee27747cc16ec3aa0665b6efffdb6f6dd9b726dcdb716de9b746de1b756dedb7c6dddb7f6de5b816df5b806df9b836e11b85fffdb826e1db886e2db866e35b8c6e25b8a6e39b916e3db946e55b926e5db906e4db986e69b966e65ba16e6dba46e79b9c6e7dba06e89a88621d67c51ad25a4124e38309ca1620145f40f8c1d2fffd86d6e8db9d6e9dba56ea9bac6e99ba86eb5ba96eadbaf6ec9bb06eb9bb16ecdbb46ed9bb56eddbb86225bb96eebfff6eedbbc6ef5bbe6efdbc06f09bc36f05bc86f11bc66f25bc76f15bcd6f3dbca6f31bcb6f41bce6f4dbd16f55bd269f586c596944a48e5028385cc0627d47e4174c3c206c5bd4fffdbd66f5dbd86f6dbdc6f65bdd6f69bde6f81bdf6f91be26f85be36fa1be66f95be76fa5beb6fa9bed6fbbfff6fc5bec6fbdbf06fc9bf76fd9bf46fe1bf56ff9bfb6fcdbfa6ff5bf96ff1bff700dc007015c047025c017009c067021a8561ed66d517124b40e8e293060a071fd85e50f501c3702bfff701dc0f702dc0c7035c0e7045c107049c187051c137059c15705dc1a7075c197071c1b707bfff7081c237091c21709dc1f7099c227095c2970b5c2870a9c2b70b9c2f70c1c3170d1c3370b1c3270d5c3770d9c3870e5c3a70edc3c6a2d88a59e9469496104738d8c25285080317c83e10741c3dfffdc3f70f9c407105c437111c457139c477119c48712dc427129c4c7125c4d7145c507149c4ffffdc567151c587155c53715dc5a7171c597181c5b717dc5d7189c637179c687195c677185c697191c6671b1c6b71a9c6d71b9c6f71c5a8761f567b519d2594120e373098a1520105f30f881d171c1c7371edc72fffdc7671d1c7e71f5c7c71fdc8271ddc807221c817215c847219c87722dc8c720dc89fffdc8d7249c8a724dc947261cf07265cef7255cf373c5cee73c9cf673e1cf473e9cf773f5cf973edcfc73d5cff7401cfe7409c9a6a6188b59f5468496d04a38e4c28285c80617d43e4074ffff7405d05740dd067425d077421d0a7435d0b7439d107431d12743dd117455d14744dd167461d177469d197473fff7475d1f7485d1e748dd207491d2574a1d227499d2a749dd2974b1d3674add2d74c1d2e74bdd3374d1d3174d5d3b7259a8a620166f517924d40f0e2b3068a091fe05e70f581c574ddd3e74e1d3d74e5d4074e9d4174fdd4674f1d43750bfff7511d477515d4c7521d4a752dd4d7545d4efffdd4f7549d547541d557561d537559d577569d5b7565d5d7571d5e758dd61757dd6a759dd627591d667595d6875b1d6b75b9c976a3588e59fd46a497504c38ecc2a286480817dc3e60757fff75c1d7275a5d6f75b5d7175cdd7475d5d7875d9d7c75e5d7b75f5d7a75fdd7e7605d807615d837611d82761ffff7619d88762dd8a7635d89763dd917631d937651d927639d777581d4974c9d1b7411d907655d977659d987665d9a726da8c61f966e517524c40ece2a3064a081fdc5e60f541c4fffdc8e766dd9c7681c757675d9e7691da17699d9f7689da3769dda576a5dad76adda876a9daf76c3fff76c9dae76d1c8f71e9dac76e5db176d5db676e1db376dddba76eddbc76f9dbd770ddc476fddc07715dc67709dc17721dca771dc9d6a6d8905a0946c498104f38f8c2d287080b17e83e90763fff772ddcd727ddce773ddd07731dd27725dd47745dd67765dd3775ddd87755dda7771dde776ddddfffdc9c777dde07785de47789de377a1de67795de777a5dec77a9ded77addf177c1dee77bddf577c9df877cddf477dddf677e5dfb7281a9a624d68d51f126b4168e4930e0a2720586050fd01e3fffd65b7809dfc77e9dfe77fde0377f5e007811e017815e077819e08782de0c7829e09783de107837fff7849e0e785165c7845e16784de157869e177861e1c786de1d7879e227881e197885e237891e1f7895e2778a5e2678a9e2878b1caa6a3988d5a0146e497904d38f0c2b286880917e03e70759e2bfffdca278c9e2e78bde3078dde3478b5e3378e1e3178d5e3678e9e3b78e5e3c78f9e4478f5e3f7909cadfffde40790de497915e417921e46792de4c791de4a7935e4e793de517941e527951e56795de537955e58796de5a7975e5c7285a9c623167e51b525c412ce3a30a4a18201c5f60f941d4fffde5f7965e647981e5e7985e627995e6779ade66798de6a79a5e6879b1e6e79b5e7379bde7979c7fff79c1e7679d1e7279d5e7779e9e7879ede7c79f5e7e79fde817a09e807a15e837a11e877a19e8c7a21e8e7a41e927a4de8d7a3dcab6a6588f5a05470497d04e38f4c2c286c80a17e43e8075ffff7a51a907a59e957a45e987a5de9a7a6de9f7a71e997a75e9e7a81ea37c01f067c09f017c0deff6a75ea47c13fff7c15f077c21f0d7c29f097c31f117c3df1b7c2df0e7c41f137c49f147c55f197c59f177c69f187c71f1e7c89ea77279a8f61fd67551912534108e313080a0f1ff85ed0f701cb7c93fff7c7df1d7c9df207c8df217c95f287c99f297ca9f2c7cb5f2f7cb9f2b7cc1f367cc5f327cddf347cd5f337ce1f3cfffdf397ce9f3d7cf9f3b7cfdf407d11f417d1df427d21f437d15f467d2df497d35f4a7d31f4f7d41f537a25c78699d8565915434488d0123804bf0277c7ce16f43ac066df547d5ffff7d39f517d49f587d55f5a7d59f5c7d65f5b7d75f627d79f667d7df607d85f677d8df647da1f6a7da7fff7dadf657db1f6e7db5f6f7dc5f727dcdf747dc1f777dd5f767de9f787dedf7f7de5f7c7df5f827df9f837e05ea6728da916205670517d24e40f4e2c306ca0a1fe45e80f5c1c6fffdf807e15f847e19f877e21f897e49f8a7e39f917e35f8b7e3df8c7e55f937e41f9a7e5df987e67fff7e59f9c7e6df9e7e75f947e7dfa07e95fa17e8dfa67e91fa27ea1fae7e9dfaa7eadfa97eb1fb07ebdfb27ec5fad7ecdfb47aa1ca96a798a25a4548049bd05e3934c3c28ac81a18243f8079d471fffdea57ed9fb77ee5fba7ee1fb57ef1fbf7eedfc27ef5fbe7f01fc17f29fc37f11fc67f15fc7fffdea951bdfcb7f21fc97f35fcc7f39fcf7f41fd27f45fd47f4dfd57f69fd87f79fd77f59fdb7f75fe07f65fdc7f7dfe17f89eb072bdaa1624568351c92614140e3f30b8a1d20305fb0fa81d97aa9fe37f93fff7f9dfe87f95fe97fa9feb7f99fed7fb1fee7fc1fef7fc5ff27fcdff77fd5ff67fd3fff7ff5eab7fe5ff87fe9ffb7ff1ffe8005fff8002002800e0048026005801a007802a00c802200f802e010803a00d80460137ab1cac6a7d8925a3947d49b105b3928c3928a081718183f50791894fffdaa5804a0148056016805e018806601a806e01f807a020807201d808a02180920238096026fffd89f6a8202780aa02980a202c80ae03080b602e80ce03180be03280d203680de03980e203a80f203580f603e80ee0408109ead72b9aaf628d6925205270417ce4e30f4a2c206c60a0fe41e8810e045fffe03f7aba0498112046811e041812204b812a04f813a052813204d8142053815a0518163fff8165eb48156054816a05b818205d817a061817e05c818a0638196064819a06781a206a81a606b81b206f81da06e81b60717abdcb06a8d8955a1147349890513900c2f287880d17f03eb0769cb181d1cb281c3fff81c9e8b81d607381de07881e607a81ee07d81f207e821e081820a08081fe086fffdcb472ce0858225eb2822208b822a08d823a08f8232090824e0928246094825a095826a097826209d828a09e826609f8291ebb7301ab0629169352092714180e4f30f8a2d207060b0fe81e9fffe0a1829a0a582820a382a20a782a60b082ba0ab82d20b582da0b782e20bc82e60bb82fe0ba82f7fff82fa1108446112844e114845e1168456119846a118846e11c8476122847a121848211f848e127849a130849612984aa0cb7ac5cb56ac98a15a4147f49b905d3930c3b28a881918203f7079bfff84a20c184b5eba84b212e84ca13384ae13484be13584c613984de13684ea13884fa14184f2140fffdeb9850a0c2850e13d851e14484fe145852614b852214e853614a851a14c853e155854e1508546158855a15485721578339ebc72d9ab56295694520d2724184e5030fca2e207460c0fec1eafffe15a856615e82aa15d856e15f8586160858a1638592168859a16785ae16c859616a85be16e85c616d85c2172830ffff85ce17585de17885da17a85d217985ee17f85fa17d860618485f2185860e186860a187862618a86220b37a89c916a0186f597944d48f102b3868c0927e07e717583c506d218bfffe0b1863218f863618e8642191864a194865a1938662199865619b867e1a0868a19a867219d868619efffe1a582b21a4868e1a8869a1a786aa1ac86ae1b086b61b486a61b186e61af86ca1b386e21b686d61ba86ee1b7833debd72ddaa4625d68651d5264414ce4230c4a20203c5fe0fb41dcfffdcb986fe1bd86f21c086fa1c287061c387121c787221c6872e1cc87261cd872a1d3873a1d0873ffff731e1d587461d7874a1da875a1d887521dd87661db877e1de87821e1878a1e387921e5879e1e687a21e987be1eb87aa0cc7b19cc16ac589e5a3d47e49b505c392cc3a28a4818181c3f60797fff72a21ec87b61ee6a4a1f187c21f487d61f287da1fb87de1fc87e61fd87ea1f887fe1fe880e201fffdcc38801a97881a2048816202881e20c883620b8822209883a210883e211884e214884a217885a2188856219886a21b8335ebe7315ab6629d6965215274418ce523104a30207c60e0ff41ecfffe0c0887a21c887e226888221d888a2238896229889222888aa22788ba22b88b622f88c223388b223688cbfff831223188d623488de23b88e623a88f223f890223e88f6243892a24189122428916248891a247893224d89260d17afdcb86a898965a15474498d0523904c30287c80e17f43ec076dec0fffe24e83422558946250892e258894a2538952259895a25b895e25f896a25c8976260898625efffdec38356264898e26789aa26d89ae26c89a627189c226f89ba27489ce27289de27589da27889e627f89f22808a0627a8349ec57311ab7628169552112734188e513100a2f207860d0ff01eb8a1e2858a12283fffe2828a2628b8a222868c863238c923258c9e3228c9a3298ca232a8cae32c8cba28c8cc632dfffe3328cee32f8cc23338cea3358ce23398cf233d8d0633f8d023438d0a33e8d1a3448d163478d223808a3a0c67acdca46a4d88259c5460493d03e38b4c1c282c7fa17a43d8071e349fffe34c8d3e34a8d4a3518d423538d5a3548d5635a8d5e3588d6635b8d7a35c8d763608d8635f8d8e3668d9e369fffe36a8da236b8db23718dc236d8dca36e8dce36f8dd63768dde3748de237e8dea37f8e0637d8e0a28a82bdea17241a7f61b965d513123b40a8e1930209f71f985d50f101b3fffdcc28a3e3838e1a3898e163888e1238a8e2e38f8e1e38d8e4638e8e5a3948e323988e5e3958e6ffff73262918e6a3998e7a39c8e763a08e8a3a38e7e3a68e923a18e963a88eb63ab8eb23af8ec23b18eca3b68ed63b78a5e0d47b05cc66ae18a65a6d48a49e5068395cc4628d4824184c40207c7fff7b09ab3815e2688ee226289963b38ed23ae8eea3bc8ee63bd8efe3bb8f0e3c48f0a3c68f223ca6af7fff7b1e2988f1e3c98a4229c83623c58f2e3ce8f3e3d28f323cd8f423d18f5a3d48f4e3d98f6a3db8f723e08f76299838ded37329ab462a169752192754190e533108a31208060f0ff81edfffe29d8f7a28d8f7e3e58f8a3e18f8e3e78f923e68fa23e98faa3f38fae3f08fc63f28fd23f88fd629bfffe2a08fda3f78fe63fc8fea3fe90063fd8fee400900e3ec8f563be8e9e3908de63628d2e3349012745900a3ff8a6a0e27b49ccb6ae98a95a6148749d90653950c4328c882118403ff07bbfff902229e902a40f9026407903240b9036410904a40e90464139052417905641f9062420908641e8a7e42afffe422908e424909e425909a42b90a243290a642c90c242e90c642d9e8253290da75b94d64359dc653490be2a1834dec472f1aa6626968951e12674158e4530d0a2320486010fc01dffffdcc88fb641a906643a90de41690e243c90e643d90fa43f90ee4419102443910a44591124469123fff733a44c911e44d913a4499142451916644a90ce41b90163ee8f5e3c08ea63928dee3648d36336913e744914e4528a8a0e47b45cd76ae58ac5a914934a090713980c4f28f882d187040b07ea454fffdec8915a4558a8e0ad915e4588a9654b958245d952645a918254e94ce743954a75c9dce7468a9ffff7b2646682ca2a9919245c918e465919e46b91a653791ba75a94e254c9dd65619dda75d9d1e46c9e8e56391b62ae8395ed57341abf62b969d523127b41a8e593120a37209861510101f3835bfff835e46a91c246891be47291c647391d247e91ee53b91ea47c953e56591f6562952a56696420e691fffff831648192164829202484921a539921e53695ea53e950654d94ea57795e2564954253d94fe79f975a4888ad20dc7b2dcba6a9d8985a1d4764995054390cc32288481017fc3ee0777fff7b5e0e78abe2a891862b1916e45e917e496950a53c950254395165539546556955e5559512554fffded483aa2b292464938ace2b9924a4c2956255b956655c95a656b95ee58096465a8a616604a55e61b963e5d7920e2b083c1ee87361ac662d56a5525128341c8e613140a3f20b861d10301fb832a48afffe49495a22b8956a498959e56c95aa56d95ca56e96fe57195be75e9f3a7729f3e7e49f360e992562b6fffe570926a49795ce57995f2581960a57d95fa57f9f967d096167a196127749d8274896527fb97564a88aea0c77ad9ca56a5188359c9461494103f38b8c1d28307fb17a83d907224998213fff7b6227b960e47889fa58e961a593961e5929656588965e59697065999a3a5be96f65bc7b5bfff8ad62bc92a649b820e59a966259f967259b967660296825c5967a5a5969a5a196a65a796aa5ae9f9a5c092762c583b1ed97345ac062bd69e523527c41ace5a3124a38209c61610141f496ae5acfffe5ad96be5b296c25b496c65b396da5b796d65c499265b89d267779f467d29ff67a29f9ffff970a5c3971e5ca972e5c697365ce97665c8974e60598067fe9fa67d397527a49d2a7789d7e95ca5c27ea976e4aa8b1a0e87ba5cd96b1d8b75a994954a110733988c51290082f187840d07f209cfffe4ad92ae2ad92b24af8a9a5c992ba5cc977a5da97625dd97865e597825df97b65eb97aa5ec83e62c98ade4b29227fff92724b492c65e297725f0978e5e697ba5f2973e5f397be58997c696da55a5f49ff260392d62aa826de8a71e5a68615d64650d5224404ce022fc49e01f3c5be0eb419cfffe2bb97d64b097de2c797e64b397ea5f697e25fd9e2a761a5ce78d9e3a9879e2e9b3a6ca7899e222c08bdbfff92e260692da60b9822607982660a983674ba04a7ff9fae7d598327a5983a7799d8a958a5be78f984e4ba8b220d97b29cbf6aa589d5a3147b49a90593920c37289881518103f30789aa88b77fff8af648b9071ed0923260f984258a984a611979298a9852618a5ba99da672984986a61d6b21eeafffe2c192e661e8a4e4c0927a5fb986661c987e62098be621988a99ba6c2623a60a96ba5529999fa262592fe2dc836decd72f5aac626d68a51e5268415ce4630d4a24204c6020fc41e0fffe2ca989a48d8afe4c1930e4c898a262798a662a98ca630a6e263898c6959a6d29e1a6d6633a77bfff8b7a296931249f98924c6923e63498da62b98de635991a63998ea63ca7269b7a682986a5ca95ba71e7ec98ee4b78b7e0fb7b71cda6b258b65a9d4964a15074398cc522904830187c40e07f64bb8ab1ee298fa6408b2e647993264ffffe64a9a8a6749a8e7909e9a800a00e78ca056802a04e8297baffff8b8664299222a499764c5992e676997e6619dee814a0067ed9f5268b9e9e7919dea7639d32989a0626a5931e2e283b9eda7331abb62a969952212774198e553110a33208861110001ef93360fa8a57fff8a4a63d928264e9936652994674f994e750a6869ca9d3699ea72e9f8a782751a78ffff83ae2e08b324c9932a6a6995267599626639a9e67a9aa26919dfa9e4a7369b6a67e988a5c695aa78a82a9aae4d78bce0fd7b6dcdb6b298b95aa14974a190753990c532908831188040f07fbfff93b667892868048b8e677a05a81ba06682ea0b282ba15ea14a1669cca7969cfa83e9f7a0b6a0cfffe4cb8b924d99ea27649dfe7929f5e7ee9eda805a0c281aa0be9f5a0ca9c8a6c699aa60e96ca5569f9a1626aa935a2e583f9eed7371acb62e16a9526128741d8e653150a4320c862110401fffffe4a2929647691d64bc936a4a392f64ce93724d893324d1937a4d2936e4df93764e193424ee938a4e3fffe4ef93924cf92fa4a4923a477918a44b90d241d901a3ef8f623c18eaa3938df23658d3a337a7ea7d69afe4f08bde0ed7b79ccd6af18ab5a6948949e10673958c4528d0823184840107c24e0fffe2cd9395eb5994265e99826629e5a66599926669eb29e6a7da9fba7f6a0da84aa0ea77ea1093c62f47b3bfff93d26569ab267999f2667a10668c9ede7a9a8469fca79e9d0a6e69a2a62e974a576a3aa05e6a9939a2cf8321eb77299a95621167351892514100e2f3078a0d1ff05eb0f681c9fffd8ba9416655990666b98fe66899b666a99a667f99fa67d9a0a67b9aba6839af66ad9a926ba9ae7fff9412701621a6d39af26af9a4268099ba65c991662e985e5fc97a65d296ee5a49636576957e548a8ee8409c6251d8bea0fc7bb1cde6b358bc5aad49a4a25078399cc562914834188c4120806490fffe0da99666928b4268f9a4e7689d9e7669a5285ba182831a17a85da17286ea16a89ea27689c8b3bfff837e66f9b426c09bfa51b9a06870a196842a0ce820a0267f29f6e7b89eb67999e0a76b9d529fea27e715941a2f583bdedd7351ac362c96a1524127f41b8e5d3130a3b20a861910201f79803fff939e6709b066579a5a66c9a626c29afa6c49b0e6c59b1a6ee9b5a6ec9b466ea9aee6e89b9e51c9c5a6fffffe6d29b226b29a3668499ca65b991262d985a5ff97a25d196ea5a39632575957a547a85686f9ba64e88b460c97ae1ca76a5988559d1463494904138c0c1f28387fd17b03db072bfff7b7e83793ce871a1ca6caa1da873a1d2875a1de878a8b2a13a8aaa29a8a2a27a89aa25a892a237bbffff93aa7949df67ab9f668a0a01e7f0a186835a8ae81ea85ea00a7a69cea6ee9a4a636976a57ea2ea1ea6d593a62f883d1ee37349ac162c169f523927d41b0e5b3128a3920a061710181f599ce6a0fffe69e9a1669c9a6e69a9a666b19a5e6cb9a566c79ace6f29bb66c99b5e7049bbe72d9cb3fff9c5e7009bae6d89b326b09a7e68799c665a990e62c98565fe979e5d096e65a2962e5749576546a8f28a39cba51e8b9a0ff7bb9cdd6b318bb5aa94994a210773998c55291083318884110803fff8b4a6f78b5a4ec93adee19a1a6f09ec27daa74a6f1a96aa41a962a40a8f6a3ea952a53a94aa51fffdee58b9e2be93d66cd94226d49c66702a1127baa90aa30a866a02a7ae9d4a6f69a6a63e978a586a55a28a71b941e2d48401ef0737dace62f56ac526d28a41e4e68315ca4620d4624104c202fffe0de9b662c3934e4f69ee66ce9b6ea459e56a569b6aa5ca966ae2a95eae0ab7eadeab76adcab6ffff8bee0e19bd64f89b7250a9c1671c9ef6843a976a46a8bea18a8069eaa74e9bca69698ea5de960ab8e87c9cbe51f8b121017bc5ce06b3d8be5ab549c4a2d07a39a4c58291c8361894414080ffff942e7bc9efe7bb9efa7c79f0a7c4a8fea74a9ce7c0a90ea70a9bea6ea9b6a6ca9aea6aa9a6a68fffe50ca11a7f1a0daae1a0228a4a07287ba17ea5ea91ea33a872a05a7ba9d7a7029a9a64a97ba592a719f0e73094822fc8409ef57391ad363096b1528128f41f8e6d3170a4b20e86291060207fffe52194366dd9c1a7de9c1e6f4a286864a18e703a2968d3a29a8d1a3428cfa33a8cda3328cba32bfff94264f29c266de9b3e71aa2a268aa1fa867a116839a07e80b9fd27dd9f1a7af9e627819daa753a9d68d69cc65228b4e1037bc9ce16b418bf5ab949d4a3107b39a8c59292083718984150813fff83da4f9943e512a1468509a2284ea13684c9a2684aa126848a11e88ba22a889a222887a21a885fffe0f393ea71d94468d29b828a991e687fa1a2852a0ea822a0327f59f7e7c89ec679a9e0e76c9d56ae4a236734948e2fe8411ef37389ad163016af527928d41f0e6b3168a4920e06271058205fffdaab9a864f793ee880aa3e70a9a76a8caa2ea8a9c22a88aa1ea86aa16a84aa0ea82aa06a80a9fffff9439aae9bce6e2ab964fc9c2e71fa232a72a96ea44a8b6a16a7fe9e8a7469baa68e98ca5d695eaa268d49cce5258bf61057bd1ce36b498c15ac149f4a3907d39b0c5b292883918a0417081a6fbfffe2e89c367f6a08e8959bda893a24a8919c7a88fa23a900a3fe8aca3f68fca3ee8faa3e68f88ba7fff9c326f89b868d59cca8a7a242879a18a84ba0d281da01a7ef9f627c19eaa7939df27659d3aae8a3fa72094422f983c5ee0733dabe62b569c522d27a41a4e58311ca362094614100c1f2fffe2d59b9a4fe945283ba92a6df9b8eaa3aa8aaa1aa82a9faa7aa9daa72a9baa6aa99aa62a97aa5a2d7fffe4fd9cda4d5abae6b8a36a70eaa42a78a98aa4ba8d2a1da81a9efa7629c1a6aa993a5f2965aa9a9029c965158bfe0f27b9dcd66b158b45a8d4924a05070397cc4e28f482c186c40a07e66fafffe869945a301a9e6abd9c92721aa9eab9aae2ab7aadaab5aad2ab3aacaab1aac2aafaabaaad949ffff8baa7389b96ae79ad68d8aa92a8da9daa5fa922a31a86aa03a7b29d5a6fa9a7a642979a58aabba412722944e30283d5ee4734dac262c56a0523d27e41b4e5c312ca3a20a4618101c1f6fffe4a6a0363009ad2ad5ab526b7ab4aad1ab42acfab3aacdab32acbab2aac9ab22ac7ab1aac5ab13fff8bae7119be6901ab9a4a7aaf2aa5aa3aa77a982a49a8caa1ba8129eda75a9bfa6a2991a5ea963ab4e8d79cd65248c121067bd9ce56b518c35ac94a14a4107f39b8c5d293083b18a841908220f8fffe5188c0e824a3128c39ada8aaa3028bfa2fa8bda2f28bba2ea8b9a2e28b7a2da8b5a2d28b3841ffff8bb290594a28dd9ce68afa262881a1aa853a0f2825a03a7f79f827c99eca79b9e1276d9d5aabaa306726945e30583ddee67355ac462cd6a2524528041bce5e3134a3c20ac61a10241f8940ffff949a8f4a25e896a3c66e4a2b68eea3b68dba3ae8eaa3a68e8a39e8e6a3968e4a38e8e2a387fff9ca2501a40e4d4a3668c2a2ae894a1f6866a13e838a08680a9fce7dc9f167ae9e5e7809da6752abb28ec9cde52c8b6210a7be5ce86b5d8c65ad54a44a4d08239c4c60293c83e18b441c082ffffa31a8efa41e906aafab02ac06b00abfeafeabf6afcabeeafaabe6af8abdeaf6abd6af4abceaf2fffe8c5a2ba8dca3c2aeaab62ac1aaaaa93a9f2a61a93aa37a882a09a7ca9dba7129ada65a97fa5a2b06a42273b94aa2ed8421ef77399ad563116b352892914200e6f3178a4d20f062b1068209fffe519abbe6fc9c8eb1aac66b18aba6b16ac56b14ac4eb12ac46b10ac3eb0eac36b0cac2eb0aac27fff946a70f9bf6b03abbaad7ab02aa9aa4aa7ba992a4da8daa1fa8229f1a76a9c3a6b2995a5fa967ac728f29cf252b8c261097be1ce76b598c55ad14a34a4908139c0c5f293883d18b041b082a7279cf7fffa426938a4de936a4d6934a4ce932a4c6930a4be92ea4b692ca4ae92aa4a6928a49e926fffe7299c4a90aa3d68dea31e8b0a266882a1ae854a0f6826a03e7f89f867ca9ece79c9e1676e9d5eb17a4ea73a94a6306842defa73a5ad8631d6b65295294420ce723184a5020fc62e107420c8b6e2dafffe2ef8c723088c6a3198c623178c5a3158c523138c4a3118c4230f8c3a30d8c3230b8c2bfff8c1e2f08b662c28aae29489f6266893e238888620a87ce1dc87161ae865e18085a615284ee124a99690b9cfe52e8c6e10c7bedcea6b658c85add4a64a5508439ccc62294484018bc41e08362f2fffe923a48a8f3a48291fa47a91da47291ba46a919a462917a45a915a452913a44a911a44290f8c76939fffe90da3da8dfa3228b1a26a883a1b2855a0fa827a0427f99f8a7cb9ed279d9e1a76f9d62b05a49271394022f18381ecf72f9aad627168b51e92694160e4730d8a2520506030fc81e1fffe72aac76b4a9cfab48ad1eb46ad16b44ad0eb42ad06b40acfeb3eacf6b3caceeb3aace6b38acdffff9cae714ac7eb08abc6adaab0eaacaa56a7ea99ea50a8e6a22a82e9f4a7769c6a6be998a60696aad2e90c9d0252f8c7a10d7bf1ceb6b698c95ae14a74a5908539d0c63294884118c041f083ab36940ab34accffffacc6b30acbeb2eacb6b2cacaeb2aaca6b28ac9eb26ac96b24ac8eb22ac86b2094b6b49fffeb1bac12aedab5aabfaaa2a91a9eaa63a932a35a87aa07a7c29d9a70a9aba65297da59ab32a48671093fe2ee8375ecc72edaaa626568851dd2664154e4430cca2220446000fbc1defffe93ba546950a53e94ea53694ca52e94aa526948a51e946a516944a50e942a506940a4fe93ea4f7fffa4f2925a43a8f7a3828c9a2ca89ba21286da15a83fa0a28119fea7e39f327b59e7a7879dc2759ad369539d0a5318c8210f7bf9ced6b718cb5ae94a94a6108739d8c65295084318c84210842b64fffeb62ad86b60ad7eb5ead76b5cad6eb5aad66b58ad5eb56ad56b54ad4eb52ad46b50ad3eb4efffeb4cacd6b1eac1eaf0ab66ac2aaaea94a9f6a66a93ea38a886a0aa7ce9dca7169aea65e980a5a6b63a54a74194c231f8439efd73b1adb63296b952a12974218e753190a532108631108020f
open Friedland.Binary.PivotSteps
def mask := geometric 11109 11457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n89 := eval% (catRows 11109 (row 21 23 23 P) 89 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n89eq : catRows 11109 (row 21 23 23 P) 89 0 = block0n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block89n90 := eval% (catRows 11109 (row 21 23 23 P) 90 89)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block89n90eq : catRows 11109 (row 21 23 23 P) 90 89 = block89n90 := by decide +kernel
def block0n179 := block0n89 + (block89n90 <<< 988701)
theorem block0n179eq : catRows 11109 (row 21 23 23 P) 179 0 = block0n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 0 block0n89 block89n90 block0n89eq block89n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block179n89 := eval% (catRows 11109 (row 21 23 23 P) 89 179)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block179n89eq : catRows 11109 (row 21 23 23 P) 89 179 = block179n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block268n90 := eval% (catRows 11109 (row 21 23 23 P) 90 268)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block268n90eq : catRows 11109 (row 21 23 23 P) 90 268 = block268n90 := by decide +kernel
def block179n179 := block179n89 + (block268n90 <<< 988701)
theorem block179n179eq : catRows 11109 (row 21 23 23 P) 179 179 = block179n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 179 block179n89 block268n90 block179n89eq block268n90eq
def block0n358 := block0n179 + (block179n179 <<< 1988511)
theorem block0n358eq : catRows 11109 (row 21 23 23 P) 358 0 = block0n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 0 block0n179 block179n179 block0n179eq block179n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block358n89 := eval% (catRows 11109 (row 21 23 23 P) 89 358)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block358n89eq : catRows 11109 (row 21 23 23 P) 89 358 = block358n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block447n90 := eval% (catRows 11109 (row 21 23 23 P) 90 447)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block447n90eq : catRows 11109 (row 21 23 23 P) 90 447 = block447n90 := by decide +kernel
def block358n179 := block358n89 + (block447n90 <<< 988701)
theorem block358n179eq : catRows 11109 (row 21 23 23 P) 179 358 = block358n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 358 block358n89 block447n90 block358n89eq block447n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block537n89 := eval% (catRows 11109 (row 21 23 23 P) 89 537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block537n89eq : catRows 11109 (row 21 23 23 P) 89 537 = block537n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block626n90 := eval% (catRows 11109 (row 21 23 23 P) 90 626)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block626n90eq : catRows 11109 (row 21 23 23 P) 90 626 = block626n90 := by decide +kernel
def block537n179 := block537n89 + (block626n90 <<< 988701)
theorem block537n179eq : catRows 11109 (row 21 23 23 P) 179 537 = block537n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 537 block537n89 block626n90 block537n89eq block626n90eq
def block358n358 := block358n179 + (block537n179 <<< 1988511)
theorem block358n358eq : catRows 11109 (row 21 23 23 P) 358 358 = block358n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 358 block358n179 block537n179 block358n179eq block537n179eq
def block0n716 := block0n358 + (block358n358 <<< 3977022)
theorem block0n716eq : catRows 11109 (row 21 23 23 P) 716 0 = block0n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 0 block0n358 block358n358 block0n358eq block358n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block716n89 := eval% (catRows 11109 (row 21 23 23 P) 89 716)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block716n89eq : catRows 11109 (row 21 23 23 P) 89 716 = block716n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block805n90 := eval% (catRows 11109 (row 21 23 23 P) 90 805)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block805n90eq : catRows 11109 (row 21 23 23 P) 90 805 = block805n90 := by decide +kernel
def block716n179 := block716n89 + (block805n90 <<< 988701)
theorem block716n179eq : catRows 11109 (row 21 23 23 P) 179 716 = block716n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 716 block716n89 block805n90 block716n89eq block805n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block895n89 := eval% (catRows 11109 (row 21 23 23 P) 89 895)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block895n89eq : catRows 11109 (row 21 23 23 P) 89 895 = block895n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block984n90 := eval% (catRows 11109 (row 21 23 23 P) 90 984)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block984n90eq : catRows 11109 (row 21 23 23 P) 90 984 = block984n90 := by decide +kernel
def block895n179 := block895n89 + (block984n90 <<< 988701)
theorem block895n179eq : catRows 11109 (row 21 23 23 P) 179 895 = block895n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 895 block895n89 block984n90 block895n89eq block984n90eq
def block716n358 := block716n179 + (block895n179 <<< 1988511)
theorem block716n358eq : catRows 11109 (row 21 23 23 P) 358 716 = block716n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 716 block716n179 block895n179 block716n179eq block895n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1074n89 := eval% (catRows 11109 (row 21 23 23 P) 89 1074)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1074n89eq : catRows 11109 (row 21 23 23 P) 89 1074 = block1074n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1163n90 := eval% (catRows 11109 (row 21 23 23 P) 90 1163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1163n90eq : catRows 11109 (row 21 23 23 P) 90 1163 = block1163n90 := by decide +kernel
def block1074n179 := block1074n89 + (block1163n90 <<< 988701)
theorem block1074n179eq : catRows 11109 (row 21 23 23 P) 179 1074 = block1074n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 1074 block1074n89 block1163n90 block1074n89eq block1163n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1253n89 := eval% (catRows 11109 (row 21 23 23 P) 89 1253)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1253n89eq : catRows 11109 (row 21 23 23 P) 89 1253 = block1253n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1342n90 := eval% (catRows 11109 (row 21 23 23 P) 90 1342)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1342n90eq : catRows 11109 (row 21 23 23 P) 90 1342 = block1342n90 := by decide +kernel
def block1253n179 := block1253n89 + (block1342n90 <<< 988701)
theorem block1253n179eq : catRows 11109 (row 21 23 23 P) 179 1253 = block1253n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 1253 block1253n89 block1342n90 block1253n89eq block1342n90eq
def block1074n358 := block1074n179 + (block1253n179 <<< 1988511)
theorem block1074n358eq : catRows 11109 (row 21 23 23 P) 358 1074 = block1074n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 1074 block1074n179 block1253n179 block1074n179eq block1253n179eq
def block716n716 := block716n358 + (block1074n358 <<< 3977022)
theorem block716n716eq : catRows 11109 (row 21 23 23 P) 716 716 = block716n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 716 block716n358 block1074n358 block716n358eq block1074n358eq
def block0n1432 := block0n716 + (block716n716 <<< 7954044)
theorem block0n1432eq : catRows 11109 (row 21 23 23 P) 1432 0 = block0n1432 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 716 0 block0n716 block716n716 block0n716eq block716n716eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1432n89 := eval% (catRows 11109 (row 21 23 23 P) 89 1432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1432n89eq : catRows 11109 (row 21 23 23 P) 89 1432 = block1432n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1521n90 := eval% (catRows 11109 (row 21 23 23 P) 90 1521)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1521n90eq : catRows 11109 (row 21 23 23 P) 90 1521 = block1521n90 := by decide +kernel
def block1432n179 := block1432n89 + (block1521n90 <<< 988701)
theorem block1432n179eq : catRows 11109 (row 21 23 23 P) 179 1432 = block1432n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 1432 block1432n89 block1521n90 block1432n89eq block1521n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1611n89 := eval% (catRows 11109 (row 21 23 23 P) 89 1611)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1611n89eq : catRows 11109 (row 21 23 23 P) 89 1611 = block1611n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1700n90 := eval% (catRows 11109 (row 21 23 23 P) 90 1700)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1700n90eq : catRows 11109 (row 21 23 23 P) 90 1700 = block1700n90 := by decide +kernel
def block1611n179 := block1611n89 + (block1700n90 <<< 988701)
theorem block1611n179eq : catRows 11109 (row 21 23 23 P) 179 1611 = block1611n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 1611 block1611n89 block1700n90 block1611n89eq block1700n90eq
def block1432n358 := block1432n179 + (block1611n179 <<< 1988511)
theorem block1432n358eq : catRows 11109 (row 21 23 23 P) 358 1432 = block1432n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 1432 block1432n179 block1611n179 block1432n179eq block1611n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1790n89 := eval% (catRows 11109 (row 21 23 23 P) 89 1790)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1790n89eq : catRows 11109 (row 21 23 23 P) 89 1790 = block1790n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1879n90 := eval% (catRows 11109 (row 21 23 23 P) 90 1879)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1879n90eq : catRows 11109 (row 21 23 23 P) 90 1879 = block1879n90 := by decide +kernel
def block1790n179 := block1790n89 + (block1879n90 <<< 988701)
theorem block1790n179eq : catRows 11109 (row 21 23 23 P) 179 1790 = block1790n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 1790 block1790n89 block1879n90 block1790n89eq block1879n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1969n89 := eval% (catRows 11109 (row 21 23 23 P) 89 1969)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1969n89eq : catRows 11109 (row 21 23 23 P) 89 1969 = block1969n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2058n90 := eval% (catRows 11109 (row 21 23 23 P) 90 2058)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2058n90eq : catRows 11109 (row 21 23 23 P) 90 2058 = block2058n90 := by decide +kernel
def block1969n179 := block1969n89 + (block2058n90 <<< 988701)
theorem block1969n179eq : catRows 11109 (row 21 23 23 P) 179 1969 = block1969n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 1969 block1969n89 block2058n90 block1969n89eq block2058n90eq
def block1790n358 := block1790n179 + (block1969n179 <<< 1988511)
theorem block1790n358eq : catRows 11109 (row 21 23 23 P) 358 1790 = block1790n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 1790 block1790n179 block1969n179 block1790n179eq block1969n179eq
def block1432n716 := block1432n358 + (block1790n358 <<< 3977022)
theorem block1432n716eq : catRows 11109 (row 21 23 23 P) 716 1432 = block1432n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 1432 block1432n358 block1790n358 block1432n358eq block1790n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2148n89 := eval% (catRows 11109 (row 21 23 23 P) 89 2148)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2148n89eq : catRows 11109 (row 21 23 23 P) 89 2148 = block2148n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2237n90 := eval% (catRows 11109 (row 21 23 23 P) 90 2237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2237n90eq : catRows 11109 (row 21 23 23 P) 90 2237 = block2237n90 := by decide +kernel
def block2148n179 := block2148n89 + (block2237n90 <<< 988701)
theorem block2148n179eq : catRows 11109 (row 21 23 23 P) 179 2148 = block2148n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 2148 block2148n89 block2237n90 block2148n89eq block2237n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2327n89 := eval% (catRows 11109 (row 21 23 23 P) 89 2327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2327n89eq : catRows 11109 (row 21 23 23 P) 89 2327 = block2327n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2416n90 := eval% (catRows 11109 (row 21 23 23 P) 90 2416)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2416n90eq : catRows 11109 (row 21 23 23 P) 90 2416 = block2416n90 := by decide +kernel
def block2327n179 := block2327n89 + (block2416n90 <<< 988701)
theorem block2327n179eq : catRows 11109 (row 21 23 23 P) 179 2327 = block2327n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 2327 block2327n89 block2416n90 block2327n89eq block2416n90eq
def block2148n358 := block2148n179 + (block2327n179 <<< 1988511)
theorem block2148n358eq : catRows 11109 (row 21 23 23 P) 358 2148 = block2148n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 2148 block2148n179 block2327n179 block2148n179eq block2327n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2506n89 := eval% (catRows 11109 (row 21 23 23 P) 89 2506)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2506n89eq : catRows 11109 (row 21 23 23 P) 89 2506 = block2506n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2595n90 := eval% (catRows 11109 (row 21 23 23 P) 90 2595)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2595n90eq : catRows 11109 (row 21 23 23 P) 90 2595 = block2595n90 := by decide +kernel
def block2506n179 := block2506n89 + (block2595n90 <<< 988701)
theorem block2506n179eq : catRows 11109 (row 21 23 23 P) 179 2506 = block2506n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 2506 block2506n89 block2595n90 block2506n89eq block2595n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2685n89 := eval% (catRows 11109 (row 21 23 23 P) 89 2685)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2685n89eq : catRows 11109 (row 21 23 23 P) 89 2685 = block2685n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2774n90 := eval% (catRows 11109 (row 21 23 23 P) 90 2774)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2774n90eq : catRows 11109 (row 21 23 23 P) 90 2774 = block2774n90 := by decide +kernel
def block2685n179 := block2685n89 + (block2774n90 <<< 988701)
theorem block2685n179eq : catRows 11109 (row 21 23 23 P) 179 2685 = block2685n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 2685 block2685n89 block2774n90 block2685n89eq block2774n90eq
def block2506n358 := block2506n179 + (block2685n179 <<< 1988511)
theorem block2506n358eq : catRows 11109 (row 21 23 23 P) 358 2506 = block2506n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 2506 block2506n179 block2685n179 block2506n179eq block2685n179eq
def block2148n716 := block2148n358 + (block2506n358 <<< 3977022)
theorem block2148n716eq : catRows 11109 (row 21 23 23 P) 716 2148 = block2148n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 2148 block2148n358 block2506n358 block2148n358eq block2506n358eq
def block1432n1432 := block1432n716 + (block2148n716 <<< 7954044)
theorem block1432n1432eq : catRows 11109 (row 21 23 23 P) 1432 1432 = block1432n1432 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 716 1432 block1432n716 block2148n716 block1432n716eq block2148n716eq
def block0n2864 := block0n1432 + (block1432n1432 <<< 15908088)
theorem block0n2864eq : catRows 11109 (row 21 23 23 P) 2864 0 = block0n2864 :=
  PivotSteps.join 11109 (row 21 23 23 P) 1432 1432 0 block0n1432 block1432n1432 block0n1432eq block1432n1432eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2864n89 := eval% (catRows 11109 (row 21 23 23 P) 89 2864)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2864n89eq : catRows 11109 (row 21 23 23 P) 89 2864 = block2864n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2953n90 := eval% (catRows 11109 (row 21 23 23 P) 90 2953)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2953n90eq : catRows 11109 (row 21 23 23 P) 90 2953 = block2953n90 := by decide +kernel
def block2864n179 := block2864n89 + (block2953n90 <<< 988701)
theorem block2864n179eq : catRows 11109 (row 21 23 23 P) 179 2864 = block2864n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 2864 block2864n89 block2953n90 block2864n89eq block2953n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3043n89 := eval% (catRows 11109 (row 21 23 23 P) 89 3043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3043n89eq : catRows 11109 (row 21 23 23 P) 89 3043 = block3043n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3132n90 := eval% (catRows 11109 (row 21 23 23 P) 90 3132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3132n90eq : catRows 11109 (row 21 23 23 P) 90 3132 = block3132n90 := by decide +kernel
def block3043n179 := block3043n89 + (block3132n90 <<< 988701)
theorem block3043n179eq : catRows 11109 (row 21 23 23 P) 179 3043 = block3043n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 3043 block3043n89 block3132n90 block3043n89eq block3132n90eq
def block2864n358 := block2864n179 + (block3043n179 <<< 1988511)
theorem block2864n358eq : catRows 11109 (row 21 23 23 P) 358 2864 = block2864n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 2864 block2864n179 block3043n179 block2864n179eq block3043n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3222n89 := eval% (catRows 11109 (row 21 23 23 P) 89 3222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3222n89eq : catRows 11109 (row 21 23 23 P) 89 3222 = block3222n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3311n90 := eval% (catRows 11109 (row 21 23 23 P) 90 3311)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3311n90eq : catRows 11109 (row 21 23 23 P) 90 3311 = block3311n90 := by decide +kernel
def block3222n179 := block3222n89 + (block3311n90 <<< 988701)
theorem block3222n179eq : catRows 11109 (row 21 23 23 P) 179 3222 = block3222n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 3222 block3222n89 block3311n90 block3222n89eq block3311n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3401n89 := eval% (catRows 11109 (row 21 23 23 P) 89 3401)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3401n89eq : catRows 11109 (row 21 23 23 P) 89 3401 = block3401n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3490n90 := eval% (catRows 11109 (row 21 23 23 P) 90 3490)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3490n90eq : catRows 11109 (row 21 23 23 P) 90 3490 = block3490n90 := by decide +kernel
def block3401n179 := block3401n89 + (block3490n90 <<< 988701)
theorem block3401n179eq : catRows 11109 (row 21 23 23 P) 179 3401 = block3401n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 3401 block3401n89 block3490n90 block3401n89eq block3490n90eq
def block3222n358 := block3222n179 + (block3401n179 <<< 1988511)
theorem block3222n358eq : catRows 11109 (row 21 23 23 P) 358 3222 = block3222n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 3222 block3222n179 block3401n179 block3222n179eq block3401n179eq
def block2864n716 := block2864n358 + (block3222n358 <<< 3977022)
theorem block2864n716eq : catRows 11109 (row 21 23 23 P) 716 2864 = block2864n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 2864 block2864n358 block3222n358 block2864n358eq block3222n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3580n89 := eval% (catRows 11109 (row 21 23 23 P) 89 3580)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3580n89eq : catRows 11109 (row 21 23 23 P) 89 3580 = block3580n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3669n90 := eval% (catRows 11109 (row 21 23 23 P) 90 3669)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3669n90eq : catRows 11109 (row 21 23 23 P) 90 3669 = block3669n90 := by decide +kernel
def block3580n179 := block3580n89 + (block3669n90 <<< 988701)
theorem block3580n179eq : catRows 11109 (row 21 23 23 P) 179 3580 = block3580n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 3580 block3580n89 block3669n90 block3580n89eq block3669n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3759n89 := eval% (catRows 11109 (row 21 23 23 P) 89 3759)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3759n89eq : catRows 11109 (row 21 23 23 P) 89 3759 = block3759n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3848n90 := eval% (catRows 11109 (row 21 23 23 P) 90 3848)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3848n90eq : catRows 11109 (row 21 23 23 P) 90 3848 = block3848n90 := by decide +kernel
def block3759n179 := block3759n89 + (block3848n90 <<< 988701)
theorem block3759n179eq : catRows 11109 (row 21 23 23 P) 179 3759 = block3759n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 3759 block3759n89 block3848n90 block3759n89eq block3848n90eq
def block3580n358 := block3580n179 + (block3759n179 <<< 1988511)
theorem block3580n358eq : catRows 11109 (row 21 23 23 P) 358 3580 = block3580n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 3580 block3580n179 block3759n179 block3580n179eq block3759n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3938n89 := eval% (catRows 11109 (row 21 23 23 P) 89 3938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3938n89eq : catRows 11109 (row 21 23 23 P) 89 3938 = block3938n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4027n90 := eval% (catRows 11109 (row 21 23 23 P) 90 4027)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4027n90eq : catRows 11109 (row 21 23 23 P) 90 4027 = block4027n90 := by decide +kernel
def block3938n179 := block3938n89 + (block4027n90 <<< 988701)
theorem block3938n179eq : catRows 11109 (row 21 23 23 P) 179 3938 = block3938n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 3938 block3938n89 block4027n90 block3938n89eq block4027n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4117n89 := eval% (catRows 11109 (row 21 23 23 P) 89 4117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4117n89eq : catRows 11109 (row 21 23 23 P) 89 4117 = block4117n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4206n90 := eval% (catRows 11109 (row 21 23 23 P) 90 4206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4206n90eq : catRows 11109 (row 21 23 23 P) 90 4206 = block4206n90 := by decide +kernel
def block4117n179 := block4117n89 + (block4206n90 <<< 988701)
theorem block4117n179eq : catRows 11109 (row 21 23 23 P) 179 4117 = block4117n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 4117 block4117n89 block4206n90 block4117n89eq block4206n90eq
def block3938n358 := block3938n179 + (block4117n179 <<< 1988511)
theorem block3938n358eq : catRows 11109 (row 21 23 23 P) 358 3938 = block3938n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 3938 block3938n179 block4117n179 block3938n179eq block4117n179eq
def block3580n716 := block3580n358 + (block3938n358 <<< 3977022)
theorem block3580n716eq : catRows 11109 (row 21 23 23 P) 716 3580 = block3580n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 3580 block3580n358 block3938n358 block3580n358eq block3938n358eq
def block2864n1432 := block2864n716 + (block3580n716 <<< 7954044)
theorem block2864n1432eq : catRows 11109 (row 21 23 23 P) 1432 2864 = block2864n1432 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 716 2864 block2864n716 block3580n716 block2864n716eq block3580n716eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4296n89 := eval% (catRows 11109 (row 21 23 23 P) 89 4296)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4296n89eq : catRows 11109 (row 21 23 23 P) 89 4296 = block4296n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4385n90 := eval% (catRows 11109 (row 21 23 23 P) 90 4385)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4385n90eq : catRows 11109 (row 21 23 23 P) 90 4385 = block4385n90 := by decide +kernel
def block4296n179 := block4296n89 + (block4385n90 <<< 988701)
theorem block4296n179eq : catRows 11109 (row 21 23 23 P) 179 4296 = block4296n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 4296 block4296n89 block4385n90 block4296n89eq block4385n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4475n89 := eval% (catRows 11109 (row 21 23 23 P) 89 4475)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4475n89eq : catRows 11109 (row 21 23 23 P) 89 4475 = block4475n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4564n90 := eval% (catRows 11109 (row 21 23 23 P) 90 4564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4564n90eq : catRows 11109 (row 21 23 23 P) 90 4564 = block4564n90 := by decide +kernel
def block4475n179 := block4475n89 + (block4564n90 <<< 988701)
theorem block4475n179eq : catRows 11109 (row 21 23 23 P) 179 4475 = block4475n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 4475 block4475n89 block4564n90 block4475n89eq block4564n90eq
def block4296n358 := block4296n179 + (block4475n179 <<< 1988511)
theorem block4296n358eq : catRows 11109 (row 21 23 23 P) 358 4296 = block4296n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 4296 block4296n179 block4475n179 block4296n179eq block4475n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4654n89 := eval% (catRows 11109 (row 21 23 23 P) 89 4654)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4654n89eq : catRows 11109 (row 21 23 23 P) 89 4654 = block4654n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4743n90 := eval% (catRows 11109 (row 21 23 23 P) 90 4743)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4743n90eq : catRows 11109 (row 21 23 23 P) 90 4743 = block4743n90 := by decide +kernel
def block4654n179 := block4654n89 + (block4743n90 <<< 988701)
theorem block4654n179eq : catRows 11109 (row 21 23 23 P) 179 4654 = block4654n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 4654 block4654n89 block4743n90 block4654n89eq block4743n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4833n89 := eval% (catRows 11109 (row 21 23 23 P) 89 4833)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4833n89eq : catRows 11109 (row 21 23 23 P) 89 4833 = block4833n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4922n90 := eval% (catRows 11109 (row 21 23 23 P) 90 4922)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4922n90eq : catRows 11109 (row 21 23 23 P) 90 4922 = block4922n90 := by decide +kernel
def block4833n179 := block4833n89 + (block4922n90 <<< 988701)
theorem block4833n179eq : catRows 11109 (row 21 23 23 P) 179 4833 = block4833n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 4833 block4833n89 block4922n90 block4833n89eq block4922n90eq
def block4654n358 := block4654n179 + (block4833n179 <<< 1988511)
theorem block4654n358eq : catRows 11109 (row 21 23 23 P) 358 4654 = block4654n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 4654 block4654n179 block4833n179 block4654n179eq block4833n179eq
def block4296n716 := block4296n358 + (block4654n358 <<< 3977022)
theorem block4296n716eq : catRows 11109 (row 21 23 23 P) 716 4296 = block4296n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 4296 block4296n358 block4654n358 block4296n358eq block4654n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5012n89 := eval% (catRows 11109 (row 21 23 23 P) 89 5012)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5012n89eq : catRows 11109 (row 21 23 23 P) 89 5012 = block5012n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5101n90 := eval% (catRows 11109 (row 21 23 23 P) 90 5101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5101n90eq : catRows 11109 (row 21 23 23 P) 90 5101 = block5101n90 := by decide +kernel
def block5012n179 := block5012n89 + (block5101n90 <<< 988701)
theorem block5012n179eq : catRows 11109 (row 21 23 23 P) 179 5012 = block5012n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 5012 block5012n89 block5101n90 block5012n89eq block5101n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5191n89 := eval% (catRows 11109 (row 21 23 23 P) 89 5191)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5191n89eq : catRows 11109 (row 21 23 23 P) 89 5191 = block5191n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5280n90 := eval% (catRows 11109 (row 21 23 23 P) 90 5280)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5280n90eq : catRows 11109 (row 21 23 23 P) 90 5280 = block5280n90 := by decide +kernel
def block5191n179 := block5191n89 + (block5280n90 <<< 988701)
theorem block5191n179eq : catRows 11109 (row 21 23 23 P) 179 5191 = block5191n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 5191 block5191n89 block5280n90 block5191n89eq block5280n90eq
def block5012n358 := block5012n179 + (block5191n179 <<< 1988511)
theorem block5012n358eq : catRows 11109 (row 21 23 23 P) 358 5012 = block5012n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 5012 block5012n179 block5191n179 block5012n179eq block5191n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5370n89 := eval% (catRows 11109 (row 21 23 23 P) 89 5370)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5370n89eq : catRows 11109 (row 21 23 23 P) 89 5370 = block5370n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5459n90 := eval% (catRows 11109 (row 21 23 23 P) 90 5459)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5459n90eq : catRows 11109 (row 21 23 23 P) 90 5459 = block5459n90 := by decide +kernel
def block5370n179 := block5370n89 + (block5459n90 <<< 988701)
theorem block5370n179eq : catRows 11109 (row 21 23 23 P) 179 5370 = block5370n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 5370 block5370n89 block5459n90 block5370n89eq block5459n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5549n89 := eval% (catRows 11109 (row 21 23 23 P) 89 5549)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5549n89eq : catRows 11109 (row 21 23 23 P) 89 5549 = block5549n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5638n90 := eval% (catRows 11109 (row 21 23 23 P) 90 5638)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5638n90eq : catRows 11109 (row 21 23 23 P) 90 5638 = block5638n90 := by decide +kernel
def block5549n179 := block5549n89 + (block5638n90 <<< 988701)
theorem block5549n179eq : catRows 11109 (row 21 23 23 P) 179 5549 = block5549n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 5549 block5549n89 block5638n90 block5549n89eq block5638n90eq
def block5370n358 := block5370n179 + (block5549n179 <<< 1988511)
theorem block5370n358eq : catRows 11109 (row 21 23 23 P) 358 5370 = block5370n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 5370 block5370n179 block5549n179 block5370n179eq block5549n179eq
def block5012n716 := block5012n358 + (block5370n358 <<< 3977022)
theorem block5012n716eq : catRows 11109 (row 21 23 23 P) 716 5012 = block5012n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 5012 block5012n358 block5370n358 block5012n358eq block5370n358eq
def block4296n1432 := block4296n716 + (block5012n716 <<< 7954044)
theorem block4296n1432eq : catRows 11109 (row 21 23 23 P) 1432 4296 = block4296n1432 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 716 4296 block4296n716 block5012n716 block4296n716eq block5012n716eq
def block2864n2864 := block2864n1432 + (block4296n1432 <<< 15908088)
theorem block2864n2864eq : catRows 11109 (row 21 23 23 P) 2864 2864 = block2864n2864 :=
  PivotSteps.join 11109 (row 21 23 23 P) 1432 1432 2864 block2864n1432 block4296n1432 block2864n1432eq block4296n1432eq
def block0n5728 := block0n2864 + (block2864n2864 <<< 31816176)
theorem block0n5728eq : catRows 11109 (row 21 23 23 P) 5728 0 = block0n5728 :=
  PivotSteps.join 11109 (row 21 23 23 P) 2864 2864 0 block0n2864 block2864n2864 block0n2864eq block2864n2864eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5728n89 := eval% (catRows 11109 (row 21 23 23 P) 89 5728)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5728n89eq : catRows 11109 (row 21 23 23 P) 89 5728 = block5728n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5817n90 := eval% (catRows 11109 (row 21 23 23 P) 90 5817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5817n90eq : catRows 11109 (row 21 23 23 P) 90 5817 = block5817n90 := by decide +kernel
def block5728n179 := block5728n89 + (block5817n90 <<< 988701)
theorem block5728n179eq : catRows 11109 (row 21 23 23 P) 179 5728 = block5728n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 5728 block5728n89 block5817n90 block5728n89eq block5817n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5907n89 := eval% (catRows 11109 (row 21 23 23 P) 89 5907)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5907n89eq : catRows 11109 (row 21 23 23 P) 89 5907 = block5907n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5996n90 := eval% (catRows 11109 (row 21 23 23 P) 90 5996)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5996n90eq : catRows 11109 (row 21 23 23 P) 90 5996 = block5996n90 := by decide +kernel
def block5907n179 := block5907n89 + (block5996n90 <<< 988701)
theorem block5907n179eq : catRows 11109 (row 21 23 23 P) 179 5907 = block5907n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 5907 block5907n89 block5996n90 block5907n89eq block5996n90eq
def block5728n358 := block5728n179 + (block5907n179 <<< 1988511)
theorem block5728n358eq : catRows 11109 (row 21 23 23 P) 358 5728 = block5728n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 5728 block5728n179 block5907n179 block5728n179eq block5907n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6086n89 := eval% (catRows 11109 (row 21 23 23 P) 89 6086)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6086n89eq : catRows 11109 (row 21 23 23 P) 89 6086 = block6086n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6175n90 := eval% (catRows 11109 (row 21 23 23 P) 90 6175)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6175n90eq : catRows 11109 (row 21 23 23 P) 90 6175 = block6175n90 := by decide +kernel
def block6086n179 := block6086n89 + (block6175n90 <<< 988701)
theorem block6086n179eq : catRows 11109 (row 21 23 23 P) 179 6086 = block6086n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 6086 block6086n89 block6175n90 block6086n89eq block6175n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6265n89 := eval% (catRows 11109 (row 21 23 23 P) 89 6265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6265n89eq : catRows 11109 (row 21 23 23 P) 89 6265 = block6265n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6354n90 := eval% (catRows 11109 (row 21 23 23 P) 90 6354)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6354n90eq : catRows 11109 (row 21 23 23 P) 90 6354 = block6354n90 := by decide +kernel
def block6265n179 := block6265n89 + (block6354n90 <<< 988701)
theorem block6265n179eq : catRows 11109 (row 21 23 23 P) 179 6265 = block6265n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 6265 block6265n89 block6354n90 block6265n89eq block6354n90eq
def block6086n358 := block6086n179 + (block6265n179 <<< 1988511)
theorem block6086n358eq : catRows 11109 (row 21 23 23 P) 358 6086 = block6086n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 6086 block6086n179 block6265n179 block6086n179eq block6265n179eq
def block5728n716 := block5728n358 + (block6086n358 <<< 3977022)
theorem block5728n716eq : catRows 11109 (row 21 23 23 P) 716 5728 = block5728n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 5728 block5728n358 block6086n358 block5728n358eq block6086n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6444n89 := eval% (catRows 11109 (row 21 23 23 P) 89 6444)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6444n89eq : catRows 11109 (row 21 23 23 P) 89 6444 = block6444n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6533n90 := eval% (catRows 11109 (row 21 23 23 P) 90 6533)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6533n90eq : catRows 11109 (row 21 23 23 P) 90 6533 = block6533n90 := by decide +kernel
def block6444n179 := block6444n89 + (block6533n90 <<< 988701)
theorem block6444n179eq : catRows 11109 (row 21 23 23 P) 179 6444 = block6444n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 6444 block6444n89 block6533n90 block6444n89eq block6533n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6623n89 := eval% (catRows 11109 (row 21 23 23 P) 89 6623)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6623n89eq : catRows 11109 (row 21 23 23 P) 89 6623 = block6623n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6712n90 := eval% (catRows 11109 (row 21 23 23 P) 90 6712)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6712n90eq : catRows 11109 (row 21 23 23 P) 90 6712 = block6712n90 := by decide +kernel
def block6623n179 := block6623n89 + (block6712n90 <<< 988701)
theorem block6623n179eq : catRows 11109 (row 21 23 23 P) 179 6623 = block6623n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 6623 block6623n89 block6712n90 block6623n89eq block6712n90eq
def block6444n358 := block6444n179 + (block6623n179 <<< 1988511)
theorem block6444n358eq : catRows 11109 (row 21 23 23 P) 358 6444 = block6444n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 6444 block6444n179 block6623n179 block6444n179eq block6623n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6802n89 := eval% (catRows 11109 (row 21 23 23 P) 89 6802)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6802n89eq : catRows 11109 (row 21 23 23 P) 89 6802 = block6802n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6891n90 := eval% (catRows 11109 (row 21 23 23 P) 90 6891)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6891n90eq : catRows 11109 (row 21 23 23 P) 90 6891 = block6891n90 := by decide +kernel
def block6802n179 := block6802n89 + (block6891n90 <<< 988701)
theorem block6802n179eq : catRows 11109 (row 21 23 23 P) 179 6802 = block6802n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 6802 block6802n89 block6891n90 block6802n89eq block6891n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6981n89 := eval% (catRows 11109 (row 21 23 23 P) 89 6981)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6981n89eq : catRows 11109 (row 21 23 23 P) 89 6981 = block6981n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7070n90 := eval% (catRows 11109 (row 21 23 23 P) 90 7070)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7070n90eq : catRows 11109 (row 21 23 23 P) 90 7070 = block7070n90 := by decide +kernel
def block6981n179 := block6981n89 + (block7070n90 <<< 988701)
theorem block6981n179eq : catRows 11109 (row 21 23 23 P) 179 6981 = block6981n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 6981 block6981n89 block7070n90 block6981n89eq block7070n90eq
def block6802n358 := block6802n179 + (block6981n179 <<< 1988511)
theorem block6802n358eq : catRows 11109 (row 21 23 23 P) 358 6802 = block6802n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 6802 block6802n179 block6981n179 block6802n179eq block6981n179eq
def block6444n716 := block6444n358 + (block6802n358 <<< 3977022)
theorem block6444n716eq : catRows 11109 (row 21 23 23 P) 716 6444 = block6444n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 6444 block6444n358 block6802n358 block6444n358eq block6802n358eq
def block5728n1432 := block5728n716 + (block6444n716 <<< 7954044)
theorem block5728n1432eq : catRows 11109 (row 21 23 23 P) 1432 5728 = block5728n1432 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 716 5728 block5728n716 block6444n716 block5728n716eq block6444n716eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7160n89 := eval% (catRows 11109 (row 21 23 23 P) 89 7160)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7160n89eq : catRows 11109 (row 21 23 23 P) 89 7160 = block7160n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7249n90 := eval% (catRows 11109 (row 21 23 23 P) 90 7249)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7249n90eq : catRows 11109 (row 21 23 23 P) 90 7249 = block7249n90 := by decide +kernel
def block7160n179 := block7160n89 + (block7249n90 <<< 988701)
theorem block7160n179eq : catRows 11109 (row 21 23 23 P) 179 7160 = block7160n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 7160 block7160n89 block7249n90 block7160n89eq block7249n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7339n89 := eval% (catRows 11109 (row 21 23 23 P) 89 7339)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7339n89eq : catRows 11109 (row 21 23 23 P) 89 7339 = block7339n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7428n90 := eval% (catRows 11109 (row 21 23 23 P) 90 7428)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7428n90eq : catRows 11109 (row 21 23 23 P) 90 7428 = block7428n90 := by decide +kernel
def block7339n179 := block7339n89 + (block7428n90 <<< 988701)
theorem block7339n179eq : catRows 11109 (row 21 23 23 P) 179 7339 = block7339n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 7339 block7339n89 block7428n90 block7339n89eq block7428n90eq
def block7160n358 := block7160n179 + (block7339n179 <<< 1988511)
theorem block7160n358eq : catRows 11109 (row 21 23 23 P) 358 7160 = block7160n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 7160 block7160n179 block7339n179 block7160n179eq block7339n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7518n89 := eval% (catRows 11109 (row 21 23 23 P) 89 7518)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7518n89eq : catRows 11109 (row 21 23 23 P) 89 7518 = block7518n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7607n90 := eval% (catRows 11109 (row 21 23 23 P) 90 7607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7607n90eq : catRows 11109 (row 21 23 23 P) 90 7607 = block7607n90 := by decide +kernel
def block7518n179 := block7518n89 + (block7607n90 <<< 988701)
theorem block7518n179eq : catRows 11109 (row 21 23 23 P) 179 7518 = block7518n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 7518 block7518n89 block7607n90 block7518n89eq block7607n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7697n89 := eval% (catRows 11109 (row 21 23 23 P) 89 7697)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7697n89eq : catRows 11109 (row 21 23 23 P) 89 7697 = block7697n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7786n90 := eval% (catRows 11109 (row 21 23 23 P) 90 7786)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7786n90eq : catRows 11109 (row 21 23 23 P) 90 7786 = block7786n90 := by decide +kernel
def block7697n179 := block7697n89 + (block7786n90 <<< 988701)
theorem block7697n179eq : catRows 11109 (row 21 23 23 P) 179 7697 = block7697n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 7697 block7697n89 block7786n90 block7697n89eq block7786n90eq
def block7518n358 := block7518n179 + (block7697n179 <<< 1988511)
theorem block7518n358eq : catRows 11109 (row 21 23 23 P) 358 7518 = block7518n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 7518 block7518n179 block7697n179 block7518n179eq block7697n179eq
def block7160n716 := block7160n358 + (block7518n358 <<< 3977022)
theorem block7160n716eq : catRows 11109 (row 21 23 23 P) 716 7160 = block7160n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 7160 block7160n358 block7518n358 block7160n358eq block7518n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7876n89 := eval% (catRows 11109 (row 21 23 23 P) 89 7876)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7876n89eq : catRows 11109 (row 21 23 23 P) 89 7876 = block7876n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7965n90 := eval% (catRows 11109 (row 21 23 23 P) 90 7965)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7965n90eq : catRows 11109 (row 21 23 23 P) 90 7965 = block7965n90 := by decide +kernel
def block7876n179 := block7876n89 + (block7965n90 <<< 988701)
theorem block7876n179eq : catRows 11109 (row 21 23 23 P) 179 7876 = block7876n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 7876 block7876n89 block7965n90 block7876n89eq block7965n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8055n89 := eval% (catRows 11109 (row 21 23 23 P) 89 8055)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8055n89eq : catRows 11109 (row 21 23 23 P) 89 8055 = block8055n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8144n90 := eval% (catRows 11109 (row 21 23 23 P) 90 8144)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8144n90eq : catRows 11109 (row 21 23 23 P) 90 8144 = block8144n90 := by decide +kernel
def block8055n179 := block8055n89 + (block8144n90 <<< 988701)
theorem block8055n179eq : catRows 11109 (row 21 23 23 P) 179 8055 = block8055n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 8055 block8055n89 block8144n90 block8055n89eq block8144n90eq
def block7876n358 := block7876n179 + (block8055n179 <<< 1988511)
theorem block7876n358eq : catRows 11109 (row 21 23 23 P) 358 7876 = block7876n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 7876 block7876n179 block8055n179 block7876n179eq block8055n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8234n89 := eval% (catRows 11109 (row 21 23 23 P) 89 8234)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8234n89eq : catRows 11109 (row 21 23 23 P) 89 8234 = block8234n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8323n90 := eval% (catRows 11109 (row 21 23 23 P) 90 8323)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8323n90eq : catRows 11109 (row 21 23 23 P) 90 8323 = block8323n90 := by decide +kernel
def block8234n179 := block8234n89 + (block8323n90 <<< 988701)
theorem block8234n179eq : catRows 11109 (row 21 23 23 P) 179 8234 = block8234n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 8234 block8234n89 block8323n90 block8234n89eq block8323n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8413n89 := eval% (catRows 11109 (row 21 23 23 P) 89 8413)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8413n89eq : catRows 11109 (row 21 23 23 P) 89 8413 = block8413n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8502n90 := eval% (catRows 11109 (row 21 23 23 P) 90 8502)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8502n90eq : catRows 11109 (row 21 23 23 P) 90 8502 = block8502n90 := by decide +kernel
def block8413n179 := block8413n89 + (block8502n90 <<< 988701)
theorem block8413n179eq : catRows 11109 (row 21 23 23 P) 179 8413 = block8413n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 8413 block8413n89 block8502n90 block8413n89eq block8502n90eq
def block8234n358 := block8234n179 + (block8413n179 <<< 1988511)
theorem block8234n358eq : catRows 11109 (row 21 23 23 P) 358 8234 = block8234n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 8234 block8234n179 block8413n179 block8234n179eq block8413n179eq
def block7876n716 := block7876n358 + (block8234n358 <<< 3977022)
theorem block7876n716eq : catRows 11109 (row 21 23 23 P) 716 7876 = block7876n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 7876 block7876n358 block8234n358 block7876n358eq block8234n358eq
def block7160n1432 := block7160n716 + (block7876n716 <<< 7954044)
theorem block7160n1432eq : catRows 11109 (row 21 23 23 P) 1432 7160 = block7160n1432 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 716 7160 block7160n716 block7876n716 block7160n716eq block7876n716eq
def block5728n2864 := block5728n1432 + (block7160n1432 <<< 15908088)
theorem block5728n2864eq : catRows 11109 (row 21 23 23 P) 2864 5728 = block5728n2864 :=
  PivotSteps.join 11109 (row 21 23 23 P) 1432 1432 5728 block5728n1432 block7160n1432 block5728n1432eq block7160n1432eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8592n89 := eval% (catRows 11109 (row 21 23 23 P) 89 8592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8592n89eq : catRows 11109 (row 21 23 23 P) 89 8592 = block8592n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8681n90 := eval% (catRows 11109 (row 21 23 23 P) 90 8681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8681n90eq : catRows 11109 (row 21 23 23 P) 90 8681 = block8681n90 := by decide +kernel
def block8592n179 := block8592n89 + (block8681n90 <<< 988701)
theorem block8592n179eq : catRows 11109 (row 21 23 23 P) 179 8592 = block8592n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 8592 block8592n89 block8681n90 block8592n89eq block8681n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8771n89 := eval% (catRows 11109 (row 21 23 23 P) 89 8771)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8771n89eq : catRows 11109 (row 21 23 23 P) 89 8771 = block8771n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8860n90 := eval% (catRows 11109 (row 21 23 23 P) 90 8860)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8860n90eq : catRows 11109 (row 21 23 23 P) 90 8860 = block8860n90 := by decide +kernel
def block8771n179 := block8771n89 + (block8860n90 <<< 988701)
theorem block8771n179eq : catRows 11109 (row 21 23 23 P) 179 8771 = block8771n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 8771 block8771n89 block8860n90 block8771n89eq block8860n90eq
def block8592n358 := block8592n179 + (block8771n179 <<< 1988511)
theorem block8592n358eq : catRows 11109 (row 21 23 23 P) 358 8592 = block8592n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 8592 block8592n179 block8771n179 block8592n179eq block8771n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8950n89 := eval% (catRows 11109 (row 21 23 23 P) 89 8950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8950n89eq : catRows 11109 (row 21 23 23 P) 89 8950 = block8950n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9039n90 := eval% (catRows 11109 (row 21 23 23 P) 90 9039)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9039n90eq : catRows 11109 (row 21 23 23 P) 90 9039 = block9039n90 := by decide +kernel
def block8950n179 := block8950n89 + (block9039n90 <<< 988701)
theorem block8950n179eq : catRows 11109 (row 21 23 23 P) 179 8950 = block8950n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 8950 block8950n89 block9039n90 block8950n89eq block9039n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9129n89 := eval% (catRows 11109 (row 21 23 23 P) 89 9129)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9129n89eq : catRows 11109 (row 21 23 23 P) 89 9129 = block9129n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9218n90 := eval% (catRows 11109 (row 21 23 23 P) 90 9218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9218n90eq : catRows 11109 (row 21 23 23 P) 90 9218 = block9218n90 := by decide +kernel
def block9129n179 := block9129n89 + (block9218n90 <<< 988701)
theorem block9129n179eq : catRows 11109 (row 21 23 23 P) 179 9129 = block9129n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 9129 block9129n89 block9218n90 block9129n89eq block9218n90eq
def block8950n358 := block8950n179 + (block9129n179 <<< 1988511)
theorem block8950n358eq : catRows 11109 (row 21 23 23 P) 358 8950 = block8950n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 8950 block8950n179 block9129n179 block8950n179eq block9129n179eq
def block8592n716 := block8592n358 + (block8950n358 <<< 3977022)
theorem block8592n716eq : catRows 11109 (row 21 23 23 P) 716 8592 = block8592n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 8592 block8592n358 block8950n358 block8592n358eq block8950n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9308n89 := eval% (catRows 11109 (row 21 23 23 P) 89 9308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9308n89eq : catRows 11109 (row 21 23 23 P) 89 9308 = block9308n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9397n90 := eval% (catRows 11109 (row 21 23 23 P) 90 9397)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9397n90eq : catRows 11109 (row 21 23 23 P) 90 9397 = block9397n90 := by decide +kernel
def block9308n179 := block9308n89 + (block9397n90 <<< 988701)
theorem block9308n179eq : catRows 11109 (row 21 23 23 P) 179 9308 = block9308n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 9308 block9308n89 block9397n90 block9308n89eq block9397n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9487n89 := eval% (catRows 11109 (row 21 23 23 P) 89 9487)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9487n89eq : catRows 11109 (row 21 23 23 P) 89 9487 = block9487n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9576n90 := eval% (catRows 11109 (row 21 23 23 P) 90 9576)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9576n90eq : catRows 11109 (row 21 23 23 P) 90 9576 = block9576n90 := by decide +kernel
def block9487n179 := block9487n89 + (block9576n90 <<< 988701)
theorem block9487n179eq : catRows 11109 (row 21 23 23 P) 179 9487 = block9487n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 9487 block9487n89 block9576n90 block9487n89eq block9576n90eq
def block9308n358 := block9308n179 + (block9487n179 <<< 1988511)
theorem block9308n358eq : catRows 11109 (row 21 23 23 P) 358 9308 = block9308n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 9308 block9308n179 block9487n179 block9308n179eq block9487n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9666n89 := eval% (catRows 11109 (row 21 23 23 P) 89 9666)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9666n89eq : catRows 11109 (row 21 23 23 P) 89 9666 = block9666n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9755n90 := eval% (catRows 11109 (row 21 23 23 P) 90 9755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9755n90eq : catRows 11109 (row 21 23 23 P) 90 9755 = block9755n90 := by decide +kernel
def block9666n179 := block9666n89 + (block9755n90 <<< 988701)
theorem block9666n179eq : catRows 11109 (row 21 23 23 P) 179 9666 = block9666n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 9666 block9666n89 block9755n90 block9666n89eq block9755n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9845n89 := eval% (catRows 11109 (row 21 23 23 P) 89 9845)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9845n89eq : catRows 11109 (row 21 23 23 P) 89 9845 = block9845n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9934n90 := eval% (catRows 11109 (row 21 23 23 P) 90 9934)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9934n90eq : catRows 11109 (row 21 23 23 P) 90 9934 = block9934n90 := by decide +kernel
def block9845n179 := block9845n89 + (block9934n90 <<< 988701)
theorem block9845n179eq : catRows 11109 (row 21 23 23 P) 179 9845 = block9845n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 9845 block9845n89 block9934n90 block9845n89eq block9934n90eq
def block9666n358 := block9666n179 + (block9845n179 <<< 1988511)
theorem block9666n358eq : catRows 11109 (row 21 23 23 P) 358 9666 = block9666n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 9666 block9666n179 block9845n179 block9666n179eq block9845n179eq
def block9308n716 := block9308n358 + (block9666n358 <<< 3977022)
theorem block9308n716eq : catRows 11109 (row 21 23 23 P) 716 9308 = block9308n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 9308 block9308n358 block9666n358 block9308n358eq block9666n358eq
def block8592n1432 := block8592n716 + (block9308n716 <<< 7954044)
theorem block8592n1432eq : catRows 11109 (row 21 23 23 P) 1432 8592 = block8592n1432 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 716 8592 block8592n716 block9308n716 block8592n716eq block9308n716eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10024n89 := eval% (catRows 11109 (row 21 23 23 P) 89 10024)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10024n89eq : catRows 11109 (row 21 23 23 P) 89 10024 = block10024n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10113n90 := eval% (catRows 11109 (row 21 23 23 P) 90 10113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10113n90eq : catRows 11109 (row 21 23 23 P) 90 10113 = block10113n90 := by decide +kernel
def block10024n179 := block10024n89 + (block10113n90 <<< 988701)
theorem block10024n179eq : catRows 11109 (row 21 23 23 P) 179 10024 = block10024n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 10024 block10024n89 block10113n90 block10024n89eq block10113n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10203n89 := eval% (catRows 11109 (row 21 23 23 P) 89 10203)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10203n89eq : catRows 11109 (row 21 23 23 P) 89 10203 = block10203n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10292n90 := eval% (catRows 11109 (row 21 23 23 P) 90 10292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10292n90eq : catRows 11109 (row 21 23 23 P) 90 10292 = block10292n90 := by decide +kernel
def block10203n179 := block10203n89 + (block10292n90 <<< 988701)
theorem block10203n179eq : catRows 11109 (row 21 23 23 P) 179 10203 = block10203n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 10203 block10203n89 block10292n90 block10203n89eq block10292n90eq
def block10024n358 := block10024n179 + (block10203n179 <<< 1988511)
theorem block10024n358eq : catRows 11109 (row 21 23 23 P) 358 10024 = block10024n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 10024 block10024n179 block10203n179 block10024n179eq block10203n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10382n89 := eval% (catRows 11109 (row 21 23 23 P) 89 10382)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10382n89eq : catRows 11109 (row 21 23 23 P) 89 10382 = block10382n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10471n90 := eval% (catRows 11109 (row 21 23 23 P) 90 10471)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10471n90eq : catRows 11109 (row 21 23 23 P) 90 10471 = block10471n90 := by decide +kernel
def block10382n179 := block10382n89 + (block10471n90 <<< 988701)
theorem block10382n179eq : catRows 11109 (row 21 23 23 P) 179 10382 = block10382n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 10382 block10382n89 block10471n90 block10382n89eq block10471n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10561n89 := eval% (catRows 11109 (row 21 23 23 P) 89 10561)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10561n89eq : catRows 11109 (row 21 23 23 P) 89 10561 = block10561n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10650n90 := eval% (catRows 11109 (row 21 23 23 P) 90 10650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10650n90eq : catRows 11109 (row 21 23 23 P) 90 10650 = block10650n90 := by decide +kernel
def block10561n179 := block10561n89 + (block10650n90 <<< 988701)
theorem block10561n179eq : catRows 11109 (row 21 23 23 P) 179 10561 = block10561n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 10561 block10561n89 block10650n90 block10561n89eq block10650n90eq
def block10382n358 := block10382n179 + (block10561n179 <<< 1988511)
theorem block10382n358eq : catRows 11109 (row 21 23 23 P) 358 10382 = block10382n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 10382 block10382n179 block10561n179 block10382n179eq block10561n179eq
def block10024n716 := block10024n358 + (block10382n358 <<< 3977022)
theorem block10024n716eq : catRows 11109 (row 21 23 23 P) 716 10024 = block10024n716 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 358 10024 block10024n358 block10382n358 block10024n358eq block10382n358eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10740n89 := eval% (catRows 11109 (row 21 23 23 P) 89 10740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10740n89eq : catRows 11109 (row 21 23 23 P) 89 10740 = block10740n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10829n90 := eval% (catRows 11109 (row 21 23 23 P) 90 10829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10829n90eq : catRows 11109 (row 21 23 23 P) 90 10829 = block10829n90 := by decide +kernel
def block10740n179 := block10740n89 + (block10829n90 <<< 988701)
theorem block10740n179eq : catRows 11109 (row 21 23 23 P) 179 10740 = block10740n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 10740 block10740n89 block10829n90 block10740n89eq block10829n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10919n89 := eval% (catRows 11109 (row 21 23 23 P) 89 10919)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10919n89eq : catRows 11109 (row 21 23 23 P) 89 10919 = block10919n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11008n90 := eval% (catRows 11109 (row 21 23 23 P) 90 11008)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11008n90eq : catRows 11109 (row 21 23 23 P) 90 11008 = block11008n90 := by decide +kernel
def block10919n179 := block10919n89 + (block11008n90 <<< 988701)
theorem block10919n179eq : catRows 11109 (row 21 23 23 P) 179 10919 = block10919n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 10919 block10919n89 block11008n90 block10919n89eq block11008n90eq
def block10740n358 := block10740n179 + (block10919n179 <<< 1988511)
theorem block10740n358eq : catRows 11109 (row 21 23 23 P) 358 10740 = block10740n358 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 179 10740 block10740n179 block10919n179 block10740n179eq block10919n179eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11098n89 := eval% (catRows 11109 (row 21 23 23 P) 89 11098)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11098n89eq : catRows 11109 (row 21 23 23 P) 89 11098 = block11098n89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11187n90 := eval% (catRows 11109 (row 21 23 23 P) 90 11187)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11187n90eq : catRows 11109 (row 21 23 23 P) 90 11187 = block11187n90 := by decide +kernel
def block11098n179 := block11098n89 + (block11187n90 <<< 988701)
theorem block11098n179eq : catRows 11109 (row 21 23 23 P) 179 11098 = block11098n179 :=
  PivotSteps.join 11109 (row 21 23 23 P) 89 90 11098 block11098n89 block11187n90 block11098n89eq block11187n90eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11277n90 := eval% (catRows 11109 (row 21 23 23 P) 90 11277)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11277n90eq : catRows 11109 (row 21 23 23 P) 90 11277 = block11277n90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11367n90 := eval% (catRows 11109 (row 21 23 23 P) 90 11367)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11367n90eq : catRows 11109 (row 21 23 23 P) 90 11367 = block11367n90 := by decide +kernel
def block11277n180 := block11277n90 + (block11367n90 <<< 999810)
theorem block11277n180eq : catRows 11109 (row 21 23 23 P) 180 11277 = block11277n180 :=
  PivotSteps.join 11109 (row 21 23 23 P) 90 90 11277 block11277n90 block11367n90 block11277n90eq block11367n90eq
def block11098n359 := block11098n179 + (block11277n180 <<< 1988511)
theorem block11098n359eq : catRows 11109 (row 21 23 23 P) 359 11098 = block11098n359 :=
  PivotSteps.join 11109 (row 21 23 23 P) 179 180 11098 block11098n179 block11277n180 block11098n179eq block11277n180eq
def block10740n717 := block10740n358 + (block11098n359 <<< 3977022)
theorem block10740n717eq : catRows 11109 (row 21 23 23 P) 717 10740 = block10740n717 :=
  PivotSteps.join 11109 (row 21 23 23 P) 358 359 10740 block10740n358 block11098n359 block10740n358eq block11098n359eq
def block10024n1433 := block10024n716 + (block10740n717 <<< 7954044)
theorem block10024n1433eq : catRows 11109 (row 21 23 23 P) 1433 10024 = block10024n1433 :=
  PivotSteps.join 11109 (row 21 23 23 P) 716 717 10024 block10024n716 block10740n717 block10024n716eq block10740n717eq
def block8592n2865 := block8592n1432 + (block10024n1433 <<< 15908088)
theorem block8592n2865eq : catRows 11109 (row 21 23 23 P) 2865 8592 = block8592n2865 :=
  PivotSteps.join 11109 (row 21 23 23 P) 1432 1433 8592 block8592n1432 block10024n1433 block8592n1432eq block10024n1433eq
def block5728n5729 := block5728n2864 + (block8592n2865 <<< 31816176)
theorem block5728n5729eq : catRows 11109 (row 21 23 23 P) 5729 5728 = block5728n5729 :=
  PivotSteps.join 11109 (row 21 23 23 P) 2864 2865 5728 block5728n2864 block8592n2865 block5728n2864eq block8592n2865eq
def block0n11457 := block0n5728 + (block5728n5729 <<< 63632352)
theorem block0n11457eq : catRows 11109 (row 21 23 23 P) 11457 0 = block0n11457 :=
  PivotSteps.join 11109 (row 21 23 23 P) 5728 5729 0 block0n5728 block5728n5729 block0n5728eq block5728n5729eq
def initialWord := block0n11457
theorem initialEq : catRows 11109 (row 21 23 23 P) 11457 0 = initialWord := block0n11457eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 11109 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 11109 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 11109 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 11109 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 11109 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 11109 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 11109 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 11109 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 11109 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 11109 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 11109 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 11109 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 11109 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 11109 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 11109 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 11109 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 11109 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 11109 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 11109 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 11109 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 11109 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 11109 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 11109 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 11109 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 11109 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 11109 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 11109 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 11109 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 11109 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 11109 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 11109 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 11109 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 11109 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 11109 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 11109 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 11109 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 11109 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 11109 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 11109 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 11109 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 11109 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 11109 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 11109 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 11109 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 11109 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 11109 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 11109 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 11109 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 11109 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 11109 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 11109 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 11109 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 11109 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 11109 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 11109 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 11109 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 11109 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 11109 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 11109 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 11109 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 11109 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 11109 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 11109 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 11109 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 11109 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 11109 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 11109 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 11109 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 11109 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 11109 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 11109 mask 11 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 11109 mask 11 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 11109 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 11109 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 11109 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 11109 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 11109 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 11109 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 11109 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 11109 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 11109 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 11109 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 11109 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 11109 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 11109 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 11109 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 11109 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 11109 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 11109 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 11109 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 11109 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 11109 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 11109 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 11109 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 11109 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 11109 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 11109 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 11109 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 11109 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 11109 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 11109 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 11109 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 11109 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 11109 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 11109 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 11109 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 11109 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 11109 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 11109 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 11109 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 11109 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 11109 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 11109 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 11109 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 11109 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 11109 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 11109 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 11109 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 11109 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 11109 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 11109 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 11109 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 11109 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 11109 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 11109 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 11109 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 11109 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 11109 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 11109 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 11109 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 11109 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 11109 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 11109 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 11109 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 11109 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 11109 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 11109 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 11109 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 11109 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 11109 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 11109 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 11109 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 11109 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 11109 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 11109 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 11109 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 11109 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 11109 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 11109 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 11109 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 11109 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 11109 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 11109 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 11109 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 11109 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 11109 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 11109 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 11109 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 11109 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 11109 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 11109 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 11109 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 11109 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 11109 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 11109 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 11109 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 11109 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 11109 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 11109 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 11109 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 11109 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 11109 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 11109 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 11109 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 11109 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 11109 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 11109 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 11109 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 11109 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 11109 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 11109 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 11109 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 11109 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 11109 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 11109 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 11109 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 11109 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 11109 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 11109 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 11109 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 11109 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 11109 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 11109 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 11109 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 11109 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 11109 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 11109 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 11109 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 11109 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 11109 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 11109 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 11109 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 11109 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 11109 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 11109 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 11109 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 11109 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 11109 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 11109 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 11109 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 11109 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 11109 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 11109 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 11109 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 11109 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 11109 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 11109 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 11109 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 11109 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 11109 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 11109 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 11109 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 11109 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 11109 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 11109 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 11109 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 11109 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 11109 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 11109 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 11109 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 11109 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 11109 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 11109 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 11109 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 11109 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 11109 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 11109 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 11109 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 11109 mask 12 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 11109 mask 12 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 11109 mask 12 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 11109 mask 12 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 11109 mask 12 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 11109 mask 12 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 11109 mask 12 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 11109 mask 12 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 11109 mask 12 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 11109 mask 12 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 11109 mask 12 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 11109 mask 12 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 11109 mask 12 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 11109 mask 12 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 11109 mask 12 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 11109 mask 12 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 11109 mask 12 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 11109 mask 12 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 11109 mask 12 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 11109 mask 12 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 11109 mask 12 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 11109 mask 12 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 11109 mask 12 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 11109 mask 12 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 11109 mask 12 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 11109 mask 12 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 11109 mask 12 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 11109 mask 12 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 11109 mask 12 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 11109 mask 12 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 11109 mask 12 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 11109 mask 12 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 11109 mask 12 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 11109 mask 12 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 11109 mask 12 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 11109 mask 12 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 11109 mask 12 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 11109 mask 12 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 11109 mask 12 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 11109 mask 12 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 11109 mask 12 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 11109 mask 12 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 11109 mask 12 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 11109 mask 12 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 11109 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 11109 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 11109 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 11109 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 11109 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 11109 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 11109 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 11109 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 11109 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 11109 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 11109 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 11109 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 11109 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 11109 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 11109 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 11109 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 11109 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 11109 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 11109 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 11109 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 11109 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 11109 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 11109 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 11109 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 11109 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 11109 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 11109 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 11109 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 11109 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 11109 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 11109 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 11109 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 11109 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 11109 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 11109 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 11109 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 11109 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 11109 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 11109 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 11109 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 11109 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 11109 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 11109 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 11109 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 11109 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 11109 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 11109 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 11109 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 11109 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 11109 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 11109 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 11109 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 11109 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 11109 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 11109 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 11109 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 11109 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 11109 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 11109 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 11109 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 11109 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 11109 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 11109 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 11109 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 11109 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 11109 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 11109 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 11109 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 11109 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 11109 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 11109 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 11109 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 11109 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 11109 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 11109 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 11109 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 11109 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 11109 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 11109 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 11109 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 11109 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 11109 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 11109 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 11109 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 11109 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 11109 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 11109 mask 13 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 11109 mask 13 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 11109 mask 13 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 11109 mask 13 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 11109 mask 13 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 11109 mask 13 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 11109 mask 13 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 11109 mask 13 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 11109 mask 13 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 11109 mask 13 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 11109 mask 13 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 11109 mask 13 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 11109 mask 13 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 11109 mask 13 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 11109 mask 13 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 11109 mask 13 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 11109 mask 13 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 11109 mask 13 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 11109 mask 13 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 11109 mask 13 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 11109 mask 13 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 11109 mask 13 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 11109 mask 13 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 11109 mask 13 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 11109 mask 13 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 11109 mask 13 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 11109 mask 13 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 11109 mask 13 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 11109 mask 13 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 11109 mask 13 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 11109 mask 13 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 11109 mask 13 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 11109 mask 13 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 11109 mask 13 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 11109 mask 13 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 11109 mask 13 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 11109 mask 13 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 11109 mask 13 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 11109 mask 13 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 11109 mask 13 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 11109 mask 13 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 11109 mask 13 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 11109 mask 13 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 11109 mask 13 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 11109 mask 13 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 11109 mask 13 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 11109 mask 13 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 11109 mask 13 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 11109 mask 13 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 11109 mask 13 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 11109 mask 13 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 11109 mask 13 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 11109 mask 13 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 11109 mask 13 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 11109 mask 13 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 11109 mask 13 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 11109 mask 13 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 11109 mask 13 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 11109 mask 13 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 11109 mask 13 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 11109 mask 13 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 11109 mask 13 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 11109 mask 13 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 11109 mask 13 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 11109 mask 13 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 11109 mask 13 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 11109 mask 13 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 11109 mask 13 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 11109 mask 13 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 11109 mask 13 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 11109 mask 13 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 11109 mask 13 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 11109 mask 13 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 11109 mask 13 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 11109 mask 13 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 11109 mask 13 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 11109 mask 13 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 11109 mask 13 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 11109 mask 13 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 11109 mask 13 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 11109 mask 13 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 11109 mask 13 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 11109 mask 13 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 11109 mask 13 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 11109 mask 13 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 11109 mask 13 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 11109 mask 13 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 11109 mask 13 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 11109 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 11109 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 11109 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 11109 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 11109 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 11109 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 11109 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 11109 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 11109 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 11109 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 11109 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 11109 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 11109 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 11109 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 11109 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 11109 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 11109 mask 14 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 11109 mask 14 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 11109 mask 14 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 11109 mask 14 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 11109 mask 14 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 11109 mask 14 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 11109 mask 14 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 11109 mask 14 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 11109 mask 14 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 11109 mask 14 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 11109 mask 14 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 11109 mask 14 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 11109 mask 14 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 11109 mask 14 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 11109 mask 14 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 11109 mask 14 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 11109 mask 14 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 11109 mask 14 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 11109 mask 14 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 11109 mask 14 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 11109 mask 14 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 11109 mask 14 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 11109 mask 14 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 11109 mask 14 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 11109 mask 14 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 11109 mask 14 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 11109 mask 14 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 11109 mask 14 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 11109 mask 14 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 11109 mask 14 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 11109 mask 14 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 11109 mask 14 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 11109 mask 14 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 11109 mask 14 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 11109 mask 14 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 11109 mask 14 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 11109 mask 14 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 11109 mask 14 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 11109 mask 14 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 11109 mask 14 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 11109 mask 14 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 11109 mask 14 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 11109 mask 14 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 11109 mask 14 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 11109 mask 14 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 11109 mask 14 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 11109 mask 14 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 11109 mask 14 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 11109 mask 14 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 11109 mask 14 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 11109 mask 14 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 11109 mask 14 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 11109 mask 14 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 11109 mask 14 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 11109 mask 14 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 11109 mask 14 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 11109 mask 14 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 11109 mask 14 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 11109 mask 14 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 11109 mask 14 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 11109 mask 14 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 11109 mask 14 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 11109 mask 14 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 11109 mask 14 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 11109 mask 14 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 11109 mask 14 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 11109 mask 14 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 11109 mask 14 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 11109 mask 14 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 11109 mask 14 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 11109 mask 14 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 11109 mask 14 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 11109 mask 14 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 11109 mask 14 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 11109 mask 14 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 11109 mask 14 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 11109 mask 14 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 11109 mask 14 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 11109 mask 14 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 11109 mask 14 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 11109 mask 14 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 11109 mask 14 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 11109 mask 14 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 11109 mask 14 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 11109 mask 15 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 11109 mask 15 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 11109 mask 15 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 11109 mask 15 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 11109 mask 15 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 11109 mask 15 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 11109 mask 15 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 11109 mask 15 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 11109 mask 15 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 11109 mask 15 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 11109 mask 15 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 11109 mask 15 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 11109 mask 15 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 11109 mask 15 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 11109 mask 15 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 11109 mask 15 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 11109 mask 15 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 11109 mask 15 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 11109 mask 15 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 11109 mask 15 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 11109 mask 15 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 11109 mask 15 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 11109 mask 15 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 11109 mask 15 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 11109 mask 15 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 11109 mask 15 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 11109 mask 15 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 11109 mask 15 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 11109 mask 15 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 11109 mask 15 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 11109 mask 15 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 11109 mask 15 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 11109 mask 15 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 11109 mask 15 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 11109 mask 15 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 11109 mask 15 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 11109 mask 15 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 11109 mask 15 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 11109 mask 15 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 11109 mask 15 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 11109 mask 15 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 11109 mask 15 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 11109 mask 15 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 11109 mask 15 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 11109 mask 15 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 11109 mask 15 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 11109 mask 15 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 11109 mask 15 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 11109 mask 15 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 11109 mask 15 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 11109 mask 15 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 11109 mask 15 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 11109 mask 15 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 11109 mask 15 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 11109 mask 15 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 11109 mask 15 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 11109 mask 15 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 11109 mask 15 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 11109 mask 15 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 11109 mask 15 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 11109 mask 15 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 11109 mask 15 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 11109 mask 15 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 11109 mask 15 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 11109 mask 15 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 11109 mask 15 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 11109 mask 15 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 11109 mask 15 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 11109 mask 16 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 11109 mask 16 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 11109 mask 16 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 11109 mask 16 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 11109 mask 16 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 11109 mask 16 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 11109 mask 16 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 11109 mask 16 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 11109 mask 16 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 11109 mask 16 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 11109 mask 16 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 11109 mask 16 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 11109 mask 16 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 11109 mask 16 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 11109 mask 16 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 11109 mask 16 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 11109 mask 16 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 11109 mask 16 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 11109 mask 16 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 11109 mask 16 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 11109 mask 16 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 11109 mask 16 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 11109 mask 16 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 11109 mask 16 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 11109 mask 16 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 11109 mask 16 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 11109 mask 16 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 11109 mask 16 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 11109 mask 16 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 11109 mask 16 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 11109 mask 16 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 11109 mask 16 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 11109 mask 16 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 11109 mask 16 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 11109 mask 16 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 11109 mask 16 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 11109 mask 16 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 11109 mask 16 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 11109 mask 16 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 11109 mask 16 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 11109 mask 16 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 11109 mask 16 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 11109 mask 16 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 11109 mask 16 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 11109 mask 16 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 11109 mask 16 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 11109 mask 16 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 11109 mask 16 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 11109 mask 16 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 11109 mask 16 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 11109 mask 16 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 11109 mask 16 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 11109 mask 16 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 11109 mask 16 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 11109 mask 16 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 11109 mask 16 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 11109 mask 17 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 11109 mask 17 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 11109 mask 17 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 11109 mask 17 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 11109 mask 17 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 11109 mask 17 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 11109 mask 17 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 11109 mask 17 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 11109 mask 17 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 11109 mask 17 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 11109 mask 17 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 11109 mask 17 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 11109 mask 17 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 11109 mask 17 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 11109 mask 17 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 11109 mask 17 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 11109 mask 17 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 11109 mask 17 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 11109 mask 17 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 11109 mask 17 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 11109 mask 17 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 11109 mask 17 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 11109 mask 17 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 11109 mask 17 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 11109 mask 17 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 11109 mask 17 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 11109 mask 17 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 11109 mask 17 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 11109 mask 17 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 11109 mask 17 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 11109 mask 17 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 11109 mask 17 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 11109 mask 17 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 11109 mask 17 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 11109 mask 17 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 11109 mask 17 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 11109 mask 17 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 11109 mask 17 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 11109 mask 17 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 11109 mask 17 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 11109 mask 17 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 11109 mask 17 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 11109 mask 17 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 11109 mask 17 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 11109 mask 17 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 11109 mask 17 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 11109 mask 18 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 11109 mask 18 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 11109 mask 18 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 11109 mask 18 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 11109 mask 18 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 11109 mask 18 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 11109 mask 18 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 11109 mask 18 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 11109 mask 18 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 11109 mask 18 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 11109 mask 18 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 11109 mask 18 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 11109 mask 18 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 11109 mask 18 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 11109 mask 18 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 11109 mask 18 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 11109 mask 18 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 11109 mask 18 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 11109 mask 18 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 11109 mask 18 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 11109 mask 18 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 11109 mask 18 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 11109 mask 18 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 11109 mask 18 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 11109 mask 18 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 11109 mask 18 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 11109 mask 18 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 11109 mask 18 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 11109 mask 18 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 11109 mask 18 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 11109 mask 18 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 11109 mask 18 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 11109 mask 18 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 11109 mask 18 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 11109 mask 18 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 11109 mask 18 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 11109 mask 18 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 11109 mask 18 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 11109 mask 18 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 11109 mask 18 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 11109 mask 19 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 11109 mask 19 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 11109 mask 19 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 11109 mask 19 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 11109 mask 19 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 11109 mask 19 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 11109 mask 19 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 11109 mask 19 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 11109 mask 19 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 11109 mask 19 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 11109 mask 19 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 11109 mask 19 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 11109 mask 19 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 11109 mask 19 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 11109 mask 19 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 11109 mask 19 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 11109 mask 19 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 11109 mask 19 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 11109 mask 19 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 11109 mask 19 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 11109 mask 19 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 11109 mask 19 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 11109 mask 19 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 11109 mask 19 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 11109 mask 19 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 11109 mask 19 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 11109 mask 19 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 11109 mask 19 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 11109 mask 19 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 11109 mask 19 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 11109 mask 19 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 11109 mask 19 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 11109 mask 19 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 11109 mask 19 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 11109 mask 20 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 11109 mask 20 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 11109 mask 20 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 11109 mask 20 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 11109 mask 20 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 11109 mask 20 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 11109 mask 20 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 11109 mask 20 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 11109 mask 20 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 11109 mask 20 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 11109 mask 20 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 11109 mask 20 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 11109 mask 20 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 11109 mask 20 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 11109 mask 20 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 11109 mask 20 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 11109 mask 20 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 11109 mask 20 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 11109 mask 20 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 11109 mask 20 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 11109 mask 20 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 11109 mask 20 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 11109 mask 20 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 11109 mask 20 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 11109 mask 20 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 11109 mask 20 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 11109 mask 20 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 11109 mask 20 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 11109 mask 20 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 11109 mask 20 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 11109 mask 21 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 11109 mask 21 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 11109 mask 21 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 11109 mask 21 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 11109 mask 21 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 11109 mask 21 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 11109 mask 21 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 11109 mask 21 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 11109 mask 21 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 11109 mask 21 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 11109 mask 21 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 11109 mask 21 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 11109 mask 21 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 11109 mask 21 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 11109 mask 21 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 11109 mask 21 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 11109 mask 21 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 11109 mask 21 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 11109 mask 21 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 11109 mask 21 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 11109 mask 21 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 11109 mask 21 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 11109 mask 21 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 11109 mask 21 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 11109 mask 22 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 11109 mask 22 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 11109 mask 22 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 11109 mask 22 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 11109 mask 22 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 11109 mask 22 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 11109 mask 22 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 11109 mask 22 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 11109 mask 22 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 11109 mask 22 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 11109 mask 22 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 11109 mask 22 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 11109 mask 22 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 11109 mask 22 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 11109 mask 22 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 11109 mask 22 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 11109 mask 22 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 11109 mask 22 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 11109 mask 22 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 11109 mask 22 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 11109 mask 22 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 11109 mask 22 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 11109 mask 23 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 11109 mask 23 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 11109 mask 23 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 11109 mask 23 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 11109 mask 23 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 11109 mask 23 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 11109 mask 23 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 11109 mask 23 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 11109 mask 23 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 11109 mask 23 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 11109 mask 23 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 11109 mask 23 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 11109 mask 23 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 11109 mask 23 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 11109 mask 23 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 11109 mask 23 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 11109 mask 23 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 11109 mask 23 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 11109 mask 23 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 11109 mask 23 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 11109 mask 24 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 11109 mask 24 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 11109 mask 24 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 11109 mask 24 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 11109 mask 24 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 11109 mask 24 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 11109 mask 24 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 11109 mask 24 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 11109 mask 24 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 11109 mask 24 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 11109 mask 24 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 11109 mask 24 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 11109 mask 24 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 11109 mask 24 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 11109 mask 24 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 11109 mask 24 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 11109 mask 25 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 11109 mask 25 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 11109 mask 25 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 11109 mask 25 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 11109 mask 25 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 11109 mask 25 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 11109 mask 25 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 11109 mask 25 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 11109 mask 25 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 11109 mask 25 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 11109 mask 25 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 11109 mask 25 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 11109 mask 25 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 11109 mask 25 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 11109 mask 25 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 11109 mask 25 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 11109 mask 26 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 11109 mask 26 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 11109 mask 26 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 11109 mask 26 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 11109 mask 26 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 11109 mask 26 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 11109 mask 26 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 11109 mask 26 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 11109 mask 26 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 11109 mask 26 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 11109 mask 26 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 11109 mask 26 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 11109 mask 26 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 11109 mask 26 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 11109 mask 27 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 11109 mask 27 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 11109 mask 27 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 11109 mask 27 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 11109 mask 27 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 11109 mask 27 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 11109 mask 27 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 11109 mask 27 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 11109 mask 27 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 11109 mask 27 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 11109 mask 27 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 11109 mask 27 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 11109 mask 28 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 11109 mask 28 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 11109 mask 28 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 11109 mask 28 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 11109 mask 28 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 11109 mask 28 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 11109 mask 28 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 11109 mask 28 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 11109 mask 28 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 11109 mask 28 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 11109 mask 29 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 11109 mask 29 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 11109 mask 29 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 11109 mask 29 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 11109 mask 29 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 11109 mask 29 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 11109 mask 29 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 11109 mask 29 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 11109 mask 29 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 11109 mask 29 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 11109 mask 30 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 11109 mask 30 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 11109 mask 30 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 11109 mask 30 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 11109 mask 30 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 11109 mask 30 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 11109 mask 30 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 11109 mask 30 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 11109 mask 31 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 11109 mask 31 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 11109 mask 31 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 11109 mask 31 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 11109 mask 31 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 11109 mask 31 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 11109 mask 31 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 11109 mask 31 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 11109 mask 32 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 11109 mask 32 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 11109 mask 32 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 11109 mask 32 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 11109 mask 32 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 11109 mask 32 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 11109 mask 32 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 11109 mask 32 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 11109 mask 33 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 11109 mask 33 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 11109 mask 33 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 11109 mask 33 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 11109 mask 33 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 11109 mask 33 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 11109 mask 34 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 11109 mask 34 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 11109 mask 34 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 11109 mask 34 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 11109 mask 34 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 11109 mask 34 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 11109 mask 35 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 11109 mask 35 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 11109 mask 35 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 11109 mask 35 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 11109 mask 35 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 11109 mask 35 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 11109 mask 36 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 11109 mask 36 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 11109 mask 36 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 11109 mask 36 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 11109 mask 36 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 11109 mask 36 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 11109 mask 37 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 11109 mask 37 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 11109 mask 37 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 11109 mask 37 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 11109 mask 38 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 11109 mask 38 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 11109 mask 38 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 11109 mask 38 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 11109 mask 39 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 11109 mask 39 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 11109 mask 39 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 11109 mask 39 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 11109 mask 40 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 11109 mask 40 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 11109 mask 40 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 11109 mask 40 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 11109 mask 41 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 11109 mask 41 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 11109 mask 41 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 11109 mask 41 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 11109 mask 42 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 11109 mask 42 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 11109 mask 43 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 11109 mask 43 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 11109 mask 43 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 11109 mask 43 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 11109 mask 44 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 11109 mask 44 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 11109 mask 45 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 11109 mask 45 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 11109 mask 45 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 11109 mask 45 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 11109 mask 46 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 11109 mask 46 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 11109 mask 47 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 11109 mask 47 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 11109 mask 48 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 11109 mask 48 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 11109 mask 49 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 11109 mask 49 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 11109 mask 50 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 11109 mask 50 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 11109 mask 51 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 11109 mask 51 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 11109 mask 52 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 11109 mask 52 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 11109 mask 53 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 11109 mask 53 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 11109 mask 54 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 11109 mask 54 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 11109 mask 56 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 11109 mask 56 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 11109 mask 57 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 11109 mask 57 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 11109 mask 59 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 11109 mask 59 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 11109 mask 61 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 11109 mask 61 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 11109 mask 63 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 11109 mask 63 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 11109 mask 65 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 11109 mask 65 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 11109 mask 67 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 11109 mask 67 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 11109 mask 70 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 11109 mask 70 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 11109 mask 73 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 11109 mask 73 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 11109 mask 76 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 11109 mask 76 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 11109 mask 80 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 11109 mask 80 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 11109 mask 84 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 11109 mask 84 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 11109 mask 89 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 11109 mask 89 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 11109 mask 96 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 11109 mask 96 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 11109 mask 104 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 11109 mask 104 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 11109 mask 114 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 11109 mask 114 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 11109 mask 127 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 11109 mask 127 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 11109 mask 147 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 11109 mask 147 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 11109 mask 179 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 11109 mask 179 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 11109 mask 243 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 11109 mask 243 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 11109 mask 258 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 11109 mask 258 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 11109 mask 1 z557 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 21 23 23 171 P 11452 ops=true :=
  PivotSteps.verify_of_pass 21 23 23 171 P 11452 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 11109 mask 10 11442 z0 z1 step0 (PivotSteps.append 11109 mask 10 11432 z1 z2 step1 (PivotSteps.append 11109 mask 10 11422 z2 z3 step2 (PivotSteps.append 11109 mask 10 11412 z3 z4 step3 (PivotSteps.append 11109 mask 10 11402 z4 z5 step4 (PivotSteps.append 11109 mask 10 11392 z5 z6 step5 (PivotSteps.append 11109 mask 10 11382 z6 z7 step6 (PivotSteps.append 11109 mask 10 11372 z7 z8 step7 (PivotSteps.append 11109 mask 10 11362 z8 z9 step8 (PivotSteps.append 11109 mask 10 11352 z9 z10 step9 (PivotSteps.append 11109 mask 10 11342 z10 z11 step10 (PivotSteps.append 11109 mask 10 11332 z11 z12 step11 (PivotSteps.append 11109 mask 10 11322 z12 z13 step12 (PivotSteps.append 11109 mask 10 11312 z13 z14 step13 (PivotSteps.append 11109 mask 10 11302 z14 z15 step14 (PivotSteps.append 11109 mask 10 11292 z15 z16 step15 (PivotSteps.append 11109 mask 10 11282 z16 z17 step16 (PivotSteps.append 11109 mask 10 11272 z17 z18 step17 (PivotSteps.append 11109 mask 10 11262 z18 z19 step18 (PivotSteps.append 11109 mask 10 11252 z19 z20 step19 (PivotSteps.append 11109 mask 10 11242 z20 z21 step20 (PivotSteps.append 11109 mask 10 11232 z21 z22 step21 (PivotSteps.append 11109 mask 10 11222 z22 z23 step22 (PivotSteps.append 11109 mask 10 11212 z23 z24 step23 (PivotSteps.append 11109 mask 10 11202 z24 z25 step24 (PivotSteps.append 11109 mask 10 11192 z25 z26 step25 (PivotSteps.append 11109 mask 10 11182 z26 z27 step26 (PivotSteps.append 11109 mask 10 11172 z27 z28 step27 (PivotSteps.append 11109 mask 10 11162 z28 z29 step28 (PivotSteps.append 11109 mask 10 11152 z29 z30 step29 (PivotSteps.append 11109 mask 10 11142 z30 z31 step30 (PivotSteps.append 11109 mask 10 11132 z31 z32 step31 (PivotSteps.append 11109 mask 10 11122 z32 z33 step32 (PivotSteps.append 11109 mask 10 11112 z33 z34 step33 (PivotSteps.append 11109 mask 10 11102 z34 z35 step34 (PivotSteps.append 11109 mask 11 11091 z35 z36 step35 (PivotSteps.append 11109 mask 11 11080 z36 z37 step36 (PivotSteps.append 11109 mask 11 11069 z37 z38 step37 (PivotSteps.append 11109 mask 11 11058 z38 z39 step38 (PivotSteps.append 11109 mask 11 11047 z39 z40 step39 (PivotSteps.append 11109 mask 11 11036 z40 z41 step40 (PivotSteps.append 11109 mask 11 11025 z41 z42 step41 (PivotSteps.append 11109 mask 11 11014 z42 z43 step42 (PivotSteps.append 11109 mask 11 11003 z43 z44 step43 (PivotSteps.append 11109 mask 11 10992 z44 z45 step44 (PivotSteps.append 11109 mask 11 10981 z45 z46 step45 (PivotSteps.append 11109 mask 11 10970 z46 z47 step46 (PivotSteps.append 11109 mask 11 10959 z47 z48 step47 (PivotSteps.append 11109 mask 11 10948 z48 z49 step48 (PivotSteps.append 11109 mask 11 10937 z49 z50 step49 (PivotSteps.append 11109 mask 11 10926 z50 z51 step50 (PivotSteps.append 11109 mask 11 10915 z51 z52 step51 (PivotSteps.append 11109 mask 11 10904 z52 z53 step52 (PivotSteps.append 11109 mask 11 10893 z53 z54 step53 (PivotSteps.append 11109 mask 11 10882 z54 z55 step54 (PivotSteps.append 11109 mask 11 10871 z55 z56 step55 (PivotSteps.append 11109 mask 11 10860 z56 z57 step56 (PivotSteps.append 11109 mask 11 10849 z57 z58 step57 (PivotSteps.append 11109 mask 11 10838 z58 z59 step58 (PivotSteps.append 11109 mask 11 10827 z59 z60 step59 (PivotSteps.append 11109 mask 11 10816 z60 z61 step60 (PivotSteps.append 11109 mask 11 10805 z61 z62 step61 (PivotSteps.append 11109 mask 11 10794 z62 z63 step62 (PivotSteps.append 11109 mask 11 10783 z63 z64 step63 (PivotSteps.append 11109 mask 11 10772 z64 z65 step64 (PivotSteps.append 11109 mask 11 10761 z65 z66 step65 (PivotSteps.append 11109 mask 11 10750 z66 z67 step66 (PivotSteps.append 11109 mask 11 10739 z67 z68 step67 (PivotSteps.append 11109 mask 11 10728 z68 z69 step68 (PivotSteps.append 11109 mask 11 10717 z69 z70 step69 (PivotSteps.append 11109 mask 11 10706 z70 z71 step70 (PivotSteps.append 11109 mask 11 10695 z71 z72 step71 (PivotSteps.append 11109 mask 11 10684 z72 z73 step72 (PivotSteps.append 11109 mask 11 10673 z73 z74 step73 (PivotSteps.append 11109 mask 11 10662 z74 z75 step74 (PivotSteps.append 11109 mask 11 10651 z75 z76 step75 (PivotSteps.append 11109 mask 11 10640 z76 z77 step76 (PivotSteps.append 11109 mask 11 10629 z77 z78 step77 (PivotSteps.append 11109 mask 11 10618 z78 z79 step78 (PivotSteps.append 11109 mask 11 10607 z79 z80 step79 (PivotSteps.append 11109 mask 11 10596 z80 z81 step80 (PivotSteps.append 11109 mask 11 10585 z81 z82 step81 (PivotSteps.append 11109 mask 11 10574 z82 z83 step82 (PivotSteps.append 11109 mask 11 10563 z83 z84 step83 (PivotSteps.append 11109 mask 11 10552 z84 z85 step84 (PivotSteps.append 11109 mask 11 10541 z85 z86 step85 (PivotSteps.append 11109 mask 11 10530 z86 z87 step86 (PivotSteps.append 11109 mask 11 10519 z87 z88 step87 (PivotSteps.append 11109 mask 11 10508 z88 z89 step88 (PivotSteps.append 11109 mask 11 10497 z89 z90 step89 (PivotSteps.append 11109 mask 11 10486 z90 z91 step90 (PivotSteps.append 11109 mask 11 10475 z91 z92 step91 (PivotSteps.append 11109 mask 11 10464 z92 z93 step92 (PivotSteps.append 11109 mask 11 10453 z93 z94 step93 (PivotSteps.append 11109 mask 11 10442 z94 z95 step94 (PivotSteps.append 11109 mask 11 10431 z95 z96 step95 (PivotSteps.append 11109 mask 11 10420 z96 z97 step96 (PivotSteps.append 11109 mask 11 10409 z97 z98 step97 (PivotSteps.append 11109 mask 11 10398 z98 z99 step98 (PivotSteps.append 11109 mask 11 10387 z99 z100 step99 (PivotSteps.append 11109 mask 11 10376 z100 z101 step100 (PivotSteps.append 11109 mask 11 10365 z101 z102 step101 (PivotSteps.append 11109 mask 11 10354 z102 z103 step102 (PivotSteps.append 11109 mask 11 10343 z103 z104 step103 (PivotSteps.append 11109 mask 11 10332 z104 z105 step104 (PivotSteps.append 11109 mask 11 10321 z105 z106 step105 (PivotSteps.append 11109 mask 11 10310 z106 z107 step106 (PivotSteps.append 11109 mask 11 10299 z107 z108 step107 (PivotSteps.append 11109 mask 11 10288 z108 z109 step108 (PivotSteps.append 11109 mask 11 10277 z109 z110 step109 (PivotSteps.append 11109 mask 11 10266 z110 z111 step110 (PivotSteps.append 11109 mask 11 10255 z111 z112 step111 (PivotSteps.append 11109 mask 11 10244 z112 z113 step112 (PivotSteps.append 11109 mask 11 10233 z113 z114 step113 (PivotSteps.append 11109 mask 11 10222 z114 z115 step114 (PivotSteps.append 11109 mask 11 10211 z115 z116 step115 (PivotSteps.append 11109 mask 11 10200 z116 z117 step116 (PivotSteps.append 11109 mask 11 10189 z117 z118 step117 (PivotSteps.append 11109 mask 11 10178 z118 z119 step118 (PivotSteps.append 11109 mask 12 10166 z119 z120 step119 (PivotSteps.append 11109 mask 12 10154 z120 z121 step120 (PivotSteps.append 11109 mask 12 10142 z121 z122 step121 (PivotSteps.append 11109 mask 12 10130 z122 z123 step122 (PivotSteps.append 11109 mask 12 10118 z123 z124 step123 (PivotSteps.append 11109 mask 12 10106 z124 z125 step124 (PivotSteps.append 11109 mask 12 10094 z125 z126 step125 (PivotSteps.append 11109 mask 12 10082 z126 z127 step126 (PivotSteps.append 11109 mask 12 10070 z127 z128 step127 (PivotSteps.append 11109 mask 12 10058 z128 z129 step128 (PivotSteps.append 11109 mask 12 10046 z129 z130 step129 (PivotSteps.append 11109 mask 12 10034 z130 z131 step130 (PivotSteps.append 11109 mask 12 10022 z131 z132 step131 (PivotSteps.append 11109 mask 12 10010 z132 z133 step132 (PivotSteps.append 11109 mask 12 9998 z133 z134 step133 (PivotSteps.append 11109 mask 12 9986 z134 z135 step134 (PivotSteps.append 11109 mask 12 9974 z135 z136 step135 (PivotSteps.append 11109 mask 12 9962 z136 z137 step136 (PivotSteps.append 11109 mask 12 9950 z137 z138 step137 (PivotSteps.append 11109 mask 12 9938 z138 z139 step138 (PivotSteps.append 11109 mask 12 9926 z139 z140 step139 (PivotSteps.append 11109 mask 12 9914 z140 z141 step140 (PivotSteps.append 11109 mask 12 9902 z141 z142 step141 (PivotSteps.append 11109 mask 12 9890 z142 z143 step142 (PivotSteps.append 11109 mask 12 9878 z143 z144 step143 (PivotSteps.append 11109 mask 12 9866 z144 z145 step144 (PivotSteps.append 11109 mask 12 9854 z145 z146 step145 (PivotSteps.append 11109 mask 12 9842 z146 z147 step146 (PivotSteps.append 11109 mask 12 9830 z147 z148 step147 (PivotSteps.append 11109 mask 12 9818 z148 z149 step148 (PivotSteps.append 11109 mask 12 9806 z149 z150 step149 (PivotSteps.append 11109 mask 12 9794 z150 z151 step150 (PivotSteps.append 11109 mask 12 9782 z151 z152 step151 (PivotSteps.append 11109 mask 12 9770 z152 z153 step152 (PivotSteps.append 11109 mask 12 9758 z153 z154 step153 (PivotSteps.append 11109 mask 12 9746 z154 z155 step154 (PivotSteps.append 11109 mask 12 9734 z155 z156 step155 (PivotSteps.append 11109 mask 12 9722 z156 z157 step156 (PivotSteps.append 11109 mask 12 9710 z157 z158 step157 (PivotSteps.append 11109 mask 12 9698 z158 z159 step158 (PivotSteps.append 11109 mask 12 9686 z159 z160 step159 (PivotSteps.append 11109 mask 12 9674 z160 z161 step160 (PivotSteps.append 11109 mask 12 9662 z161 z162 step161 (PivotSteps.append 11109 mask 12 9650 z162 z163 step162 (PivotSteps.append 11109 mask 12 9638 z163 z164 step163 (PivotSteps.append 11109 mask 12 9626 z164 z165 step164 (PivotSteps.append 11109 mask 12 9614 z165 z166 step165 (PivotSteps.append 11109 mask 12 9602 z166 z167 step166 (PivotSteps.append 11109 mask 12 9590 z167 z168 step167 (PivotSteps.append 11109 mask 12 9578 z168 z169 step168 (PivotSteps.append 11109 mask 12 9566 z169 z170 step169 (PivotSteps.append 11109 mask 12 9554 z170 z171 step170 (PivotSteps.append 11109 mask 12 9542 z171 z172 step171 (PivotSteps.append 11109 mask 12 9530 z172 z173 step172 (PivotSteps.append 11109 mask 12 9518 z173 z174 step173 (PivotSteps.append 11109 mask 12 9506 z174 z175 step174 (PivotSteps.append 11109 mask 12 9494 z175 z176 step175 (PivotSteps.append 11109 mask 12 9482 z176 z177 step176 (PivotSteps.append 11109 mask 12 9470 z177 z178 step177 (PivotSteps.append 11109 mask 12 9458 z178 z179 step178 (PivotSteps.append 11109 mask 12 9446 z179 z180 step179 (PivotSteps.append 11109 mask 12 9434 z180 z181 step180 (PivotSteps.append 11109 mask 12 9422 z181 z182 step181 (PivotSteps.append 11109 mask 12 9410 z182 z183 step182 (PivotSteps.append 11109 mask 12 9398 z183 z184 step183 (PivotSteps.append 11109 mask 13 9385 z184 z185 step184 (PivotSteps.append 11109 mask 13 9372 z185 z186 step185 (PivotSteps.append 11109 mask 13 9359 z186 z187 step186 (PivotSteps.append 11109 mask 13 9346 z187 z188 step187 (PivotSteps.append 11109 mask 13 9333 z188 z189 step188 (PivotSteps.append 11109 mask 13 9320 z189 z190 step189 (PivotSteps.append 11109 mask 13 9307 z190 z191 step190 (PivotSteps.append 11109 mask 13 9294 z191 z192 step191 (PivotSteps.append 11109 mask 13 9281 z192 z193 step192 (PivotSteps.append 11109 mask 13 9268 z193 z194 step193 (PivotSteps.append 11109 mask 13 9255 z194 z195 step194 (PivotSteps.append 11109 mask 13 9242 z195 z196 step195 (PivotSteps.append 11109 mask 13 9229 z196 z197 step196 (PivotSteps.append 11109 mask 13 9216 z197 z198 step197 (PivotSteps.append 11109 mask 13 9203 z198 z199 step198 (PivotSteps.append 11109 mask 13 9190 z199 z200 step199 (PivotSteps.append 11109 mask 13 9177 z200 z201 step200 (PivotSteps.append 11109 mask 13 9164 z201 z202 step201 (PivotSteps.append 11109 mask 13 9151 z202 z203 step202 (PivotSteps.append 11109 mask 13 9138 z203 z204 step203 (PivotSteps.append 11109 mask 13 9125 z204 z205 step204 (PivotSteps.append 11109 mask 13 9112 z205 z206 step205 (PivotSteps.append 11109 mask 13 9099 z206 z207 step206 (PivotSteps.append 11109 mask 13 9086 z207 z208 step207 (PivotSteps.append 11109 mask 13 9073 z208 z209 step208 (PivotSteps.append 11109 mask 13 9060 z209 z210 step209 (PivotSteps.append 11109 mask 13 9047 z210 z211 step210 (PivotSteps.append 11109 mask 13 9034 z211 z212 step211 (PivotSteps.append 11109 mask 13 9021 z212 z213 step212 (PivotSteps.append 11109 mask 13 9008 z213 z214 step213 (PivotSteps.append 11109 mask 13 8995 z214 z215 step214 (PivotSteps.append 11109 mask 13 8982 z215 z216 step215 (PivotSteps.append 11109 mask 13 8969 z216 z217 step216 (PivotSteps.append 11109 mask 13 8956 z217 z218 step217 (PivotSteps.append 11109 mask 13 8943 z218 z219 step218 (PivotSteps.append 11109 mask 13 8930 z219 z220 step219 (PivotSteps.append 11109 mask 13 8917 z220 z221 step220 (PivotSteps.append 11109 mask 13 8904 z221 z222 step221 (PivotSteps.append 11109 mask 13 8891 z222 z223 step222 (PivotSteps.append 11109 mask 13 8878 z223 z224 step223 (PivotSteps.append 11109 mask 13 8865 z224 z225 step224 (PivotSteps.append 11109 mask 13 8852 z225 z226 step225 (PivotSteps.append 11109 mask 13 8839 z226 z227 step226 (PivotSteps.append 11109 mask 13 8826 z227 z228 step227 (PivotSteps.append 11109 mask 13 8813 z228 z229 step228 (PivotSteps.append 11109 mask 13 8800 z229 z230 step229 (PivotSteps.append 11109 mask 13 8787 z230 z231 step230 (PivotSteps.append 11109 mask 13 8774 z231 z232 step231 (PivotSteps.append 11109 mask 13 8761 z232 z233 step232 (PivotSteps.append 11109 mask 13 8748 z233 z234 step233 (PivotSteps.append 11109 mask 13 8735 z234 z235 step234 (PivotSteps.append 11109 mask 13 8722 z235 z236 step235 (PivotSteps.append 11109 mask 14 8708 z236 z237 step236 (PivotSteps.append 11109 mask 14 8694 z237 z238 step237 (PivotSteps.append 11109 mask 14 8680 z238 z239 step238 (PivotSteps.append 11109 mask 14 8666 z239 z240 step239 (PivotSteps.append 11109 mask 14 8652 z240 z241 step240 (PivotSteps.append 11109 mask 14 8638 z241 z242 step241 (PivotSteps.append 11109 mask 14 8624 z242 z243 step242 (PivotSteps.append 11109 mask 14 8610 z243 z244 step243 (PivotSteps.append 11109 mask 14 8596 z244 z245 step244 (PivotSteps.append 11109 mask 14 8582 z245 z246 step245 (PivotSteps.append 11109 mask 14 8568 z246 z247 step246 (PivotSteps.append 11109 mask 14 8554 z247 z248 step247 (PivotSteps.append 11109 mask 14 8540 z248 z249 step248 (PivotSteps.append 11109 mask 14 8526 z249 z250 step249 (PivotSteps.append 11109 mask 14 8512 z250 z251 step250 (PivotSteps.append 11109 mask 14 8498 z251 z252 step251 (PivotSteps.append 11109 mask 14 8484 z252 z253 step252 (PivotSteps.append 11109 mask 14 8470 z253 z254 step253 (PivotSteps.append 11109 mask 14 8456 z254 z255 step254 (PivotSteps.append 11109 mask 14 8442 z255 z256 step255 (PivotSteps.append 11109 mask 14 8428 z256 z257 step256 (PivotSteps.append 11109 mask 14 8414 z257 z258 step257 (PivotSteps.append 11109 mask 14 8400 z258 z259 step258 (PivotSteps.append 11109 mask 14 8386 z259 z260 step259 (PivotSteps.append 11109 mask 14 8372 z260 z261 step260 (PivotSteps.append 11109 mask 14 8358 z261 z262 step261 (PivotSteps.append 11109 mask 14 8344 z262 z263 step262 (PivotSteps.append 11109 mask 14 8330 z263 z264 step263 (PivotSteps.append 11109 mask 14 8316 z264 z265 step264 (PivotSteps.append 11109 mask 14 8302 z265 z266 step265 (PivotSteps.append 11109 mask 14 8288 z266 z267 step266 (PivotSteps.append 11109 mask 14 8274 z267 z268 step267 (PivotSteps.append 11109 mask 14 8260 z268 z269 step268 (PivotSteps.append 11109 mask 14 8246 z269 z270 step269 (PivotSteps.append 11109 mask 14 8232 z270 z271 step270 (PivotSteps.append 11109 mask 14 8218 z271 z272 step271 (PivotSteps.append 11109 mask 14 8204 z272 z273 step272 (PivotSteps.append 11109 mask 14 8190 z273 z274 step273 (PivotSteps.append 11109 mask 14 8176 z274 z275 step274 (PivotSteps.append 11109 mask 14 8162 z275 z276 step275 (PivotSteps.append 11109 mask 14 8148 z276 z277 step276 (PivotSteps.append 11109 mask 14 8134 z277 z278 step277 (PivotSteps.append 11109 mask 15 8119 z278 z279 step278 (PivotSteps.append 11109 mask 15 8104 z279 z280 step279 (PivotSteps.append 11109 mask 15 8089 z280 z281 step280 (PivotSteps.append 11109 mask 15 8074 z281 z282 step281 (PivotSteps.append 11109 mask 15 8059 z282 z283 step282 (PivotSteps.append 11109 mask 15 8044 z283 z284 step283 (PivotSteps.append 11109 mask 15 8029 z284 z285 step284 (PivotSteps.append 11109 mask 15 8014 z285 z286 step285 (PivotSteps.append 11109 mask 15 7999 z286 z287 step286 (PivotSteps.append 11109 mask 15 7984 z287 z288 step287 (PivotSteps.append 11109 mask 15 7969 z288 z289 step288 (PivotSteps.append 11109 mask 15 7954 z289 z290 step289 (PivotSteps.append 11109 mask 15 7939 z290 z291 step290 (PivotSteps.append 11109 mask 15 7924 z291 z292 step291 (PivotSteps.append 11109 mask 15 7909 z292 z293 step292 (PivotSteps.append 11109 mask 15 7894 z293 z294 step293 (PivotSteps.append 11109 mask 15 7879 z294 z295 step294 (PivotSteps.append 11109 mask 15 7864 z295 z296 step295 (PivotSteps.append 11109 mask 15 7849 z296 z297 step296 (PivotSteps.append 11109 mask 15 7834 z297 z298 step297 (PivotSteps.append 11109 mask 15 7819 z298 z299 step298 (PivotSteps.append 11109 mask 15 7804 z299 z300 step299 (PivotSteps.append 11109 mask 15 7789 z300 z301 step300 (PivotSteps.append 11109 mask 15 7774 z301 z302 step301 (PivotSteps.append 11109 mask 15 7759 z302 z303 step302 (PivotSteps.append 11109 mask 15 7744 z303 z304 step303 (PivotSteps.append 11109 mask 15 7729 z304 z305 step304 (PivotSteps.append 11109 mask 15 7714 z305 z306 step305 (PivotSteps.append 11109 mask 15 7699 z306 z307 step306 (PivotSteps.append 11109 mask 15 7684 z307 z308 step307 (PivotSteps.append 11109 mask 15 7669 z308 z309 step308 (PivotSteps.append 11109 mask 15 7654 z309 z310 step309 (PivotSteps.append 11109 mask 15 7639 z310 z311 step310 (PivotSteps.append 11109 mask 15 7624 z311 z312 step311 (PivotSteps.append 11109 mask 16 7608 z312 z313 step312 (PivotSteps.append 11109 mask 16 7592 z313 z314 step313 (PivotSteps.append 11109 mask 16 7576 z314 z315 step314 (PivotSteps.append 11109 mask 16 7560 z315 z316 step315 (PivotSteps.append 11109 mask 16 7544 z316 z317 step316 (PivotSteps.append 11109 mask 16 7528 z317 z318 step317 (PivotSteps.append 11109 mask 16 7512 z318 z319 step318 (PivotSteps.append 11109 mask 16 7496 z319 z320 step319 (PivotSteps.append 11109 mask 16 7480 z320 z321 step320 (PivotSteps.append 11109 mask 16 7464 z321 z322 step321 (PivotSteps.append 11109 mask 16 7448 z322 z323 step322 (PivotSteps.append 11109 mask 16 7432 z323 z324 step323 (PivotSteps.append 11109 mask 16 7416 z324 z325 step324 (PivotSteps.append 11109 mask 16 7400 z325 z326 step325 (PivotSteps.append 11109 mask 16 7384 z326 z327 step326 (PivotSteps.append 11109 mask 16 7368 z327 z328 step327 (PivotSteps.append 11109 mask 16 7352 z328 z329 step328 (PivotSteps.append 11109 mask 16 7336 z329 z330 step329 (PivotSteps.append 11109 mask 16 7320 z330 z331 step330 (PivotSteps.append 11109 mask 16 7304 z331 z332 step331 (PivotSteps.append 11109 mask 16 7288 z332 z333 step332 (PivotSteps.append 11109 mask 16 7272 z333 z334 step333 (PivotSteps.append 11109 mask 16 7256 z334 z335 step334 (PivotSteps.append 11109 mask 16 7240 z335 z336 step335 (PivotSteps.append 11109 mask 16 7224 z336 z337 step336 (PivotSteps.append 11109 mask 16 7208 z337 z338 step337 (PivotSteps.append 11109 mask 16 7192 z338 z339 step338 (PivotSteps.append 11109 mask 16 7176 z339 z340 step339 (PivotSteps.append 11109 mask 17 7159 z340 z341 step340 (PivotSteps.append 11109 mask 17 7142 z341 z342 step341 (PivotSteps.append 11109 mask 17 7125 z342 z343 step342 (PivotSteps.append 11109 mask 17 7108 z343 z344 step343 (PivotSteps.append 11109 mask 17 7091 z344 z345 step344 (PivotSteps.append 11109 mask 17 7074 z345 z346 step345 (PivotSteps.append 11109 mask 17 7057 z346 z347 step346 (PivotSteps.append 11109 mask 17 7040 z347 z348 step347 (PivotSteps.append 11109 mask 17 7023 z348 z349 step348 (PivotSteps.append 11109 mask 17 7006 z349 z350 step349 (PivotSteps.append 11109 mask 17 6989 z350 z351 step350 (PivotSteps.append 11109 mask 17 6972 z351 z352 step351 (PivotSteps.append 11109 mask 17 6955 z352 z353 step352 (PivotSteps.append 11109 mask 17 6938 z353 z354 step353 (PivotSteps.append 11109 mask 17 6921 z354 z355 step354 (PivotSteps.append 11109 mask 17 6904 z355 z356 step355 (PivotSteps.append 11109 mask 17 6887 z356 z357 step356 (PivotSteps.append 11109 mask 17 6870 z357 z358 step357 (PivotSteps.append 11109 mask 17 6853 z358 z359 step358 (PivotSteps.append 11109 mask 17 6836 z359 z360 step359 (PivotSteps.append 11109 mask 17 6819 z360 z361 step360 (PivotSteps.append 11109 mask 17 6802 z361 z362 step361 (PivotSteps.append 11109 mask 17 6785 z362 z363 step362 (PivotSteps.append 11109 mask 18 6767 z363 z364 step363 (PivotSteps.append 11109 mask 18 6749 z364 z365 step364 (PivotSteps.append 11109 mask 18 6731 z365 z366 step365 (PivotSteps.append 11109 mask 18 6713 z366 z367 step366 (PivotSteps.append 11109 mask 18 6695 z367 z368 step367 (PivotSteps.append 11109 mask 18 6677 z368 z369 step368 (PivotSteps.append 11109 mask 18 6659 z369 z370 step369 (PivotSteps.append 11109 mask 18 6641 z370 z371 step370 (PivotSteps.append 11109 mask 18 6623 z371 z372 step371 (PivotSteps.append 11109 mask 18 6605 z372 z373 step372 (PivotSteps.append 11109 mask 18 6587 z373 z374 step373 (PivotSteps.append 11109 mask 18 6569 z374 z375 step374 (PivotSteps.append 11109 mask 18 6551 z375 z376 step375 (PivotSteps.append 11109 mask 18 6533 z376 z377 step376 (PivotSteps.append 11109 mask 18 6515 z377 z378 step377 (PivotSteps.append 11109 mask 18 6497 z378 z379 step378 (PivotSteps.append 11109 mask 18 6479 z379 z380 step379 (PivotSteps.append 11109 mask 18 6461 z380 z381 step380 (PivotSteps.append 11109 mask 18 6443 z381 z382 step381 (PivotSteps.append 11109 mask 18 6425 z382 z383 step382 (PivotSteps.append 11109 mask 19 6406 z383 z384 step383 (PivotSteps.append 11109 mask 19 6387 z384 z385 step384 (PivotSteps.append 11109 mask 19 6368 z385 z386 step385 (PivotSteps.append 11109 mask 19 6349 z386 z387 step386 (PivotSteps.append 11109 mask 19 6330 z387 z388 step387 (PivotSteps.append 11109 mask 19 6311 z388 z389 step388 (PivotSteps.append 11109 mask 19 6292 z389 z390 step389 (PivotSteps.append 11109 mask 19 6273 z390 z391 step390 (PivotSteps.append 11109 mask 19 6254 z391 z392 step391 (PivotSteps.append 11109 mask 19 6235 z392 z393 step392 (PivotSteps.append 11109 mask 19 6216 z393 z394 step393 (PivotSteps.append 11109 mask 19 6197 z394 z395 step394 (PivotSteps.append 11109 mask 19 6178 z395 z396 step395 (PivotSteps.append 11109 mask 19 6159 z396 z397 step396 (PivotSteps.append 11109 mask 19 6140 z397 z398 step397 (PivotSteps.append 11109 mask 19 6121 z398 z399 step398 (PivotSteps.append 11109 mask 19 6102 z399 z400 step399 (PivotSteps.append 11109 mask 20 6082 z400 z401 step400 (PivotSteps.append 11109 mask 20 6062 z401 z402 step401 (PivotSteps.append 11109 mask 20 6042 z402 z403 step402 (PivotSteps.append 11109 mask 20 6022 z403 z404 step403 (PivotSteps.append 11109 mask 20 6002 z404 z405 step404 (PivotSteps.append 11109 mask 20 5982 z405 z406 step405 (PivotSteps.append 11109 mask 20 5962 z406 z407 step406 (PivotSteps.append 11109 mask 20 5942 z407 z408 step407 (PivotSteps.append 11109 mask 20 5922 z408 z409 step408 (PivotSteps.append 11109 mask 20 5902 z409 z410 step409 (PivotSteps.append 11109 mask 20 5882 z410 z411 step410 (PivotSteps.append 11109 mask 20 5862 z411 z412 step411 (PivotSteps.append 11109 mask 20 5842 z412 z413 step412 (PivotSteps.append 11109 mask 20 5822 z413 z414 step413 (PivotSteps.append 11109 mask 20 5802 z414 z415 step414 (PivotSteps.append 11109 mask 21 5781 z415 z416 step415 (PivotSteps.append 11109 mask 21 5760 z416 z417 step416 (PivotSteps.append 11109 mask 21 5739 z417 z418 step417 (PivotSteps.append 11109 mask 21 5718 z418 z419 step418 (PivotSteps.append 11109 mask 21 5697 z419 z420 step419 (PivotSteps.append 11109 mask 21 5676 z420 z421 step420 (PivotSteps.append 11109 mask 21 5655 z421 z422 step421 (PivotSteps.append 11109 mask 21 5634 z422 z423 step422 (PivotSteps.append 11109 mask 21 5613 z423 z424 step423 (PivotSteps.append 11109 mask 21 5592 z424 z425 step424 (PivotSteps.append 11109 mask 21 5571 z425 z426 step425 (PivotSteps.append 11109 mask 21 5550 z426 z427 step426 (PivotSteps.append 11109 mask 22 5528 z427 z428 step427 (PivotSteps.append 11109 mask 22 5506 z428 z429 step428 (PivotSteps.append 11109 mask 22 5484 z429 z430 step429 (PivotSteps.append 11109 mask 22 5462 z430 z431 step430 (PivotSteps.append 11109 mask 22 5440 z431 z432 step431 (PivotSteps.append 11109 mask 22 5418 z432 z433 step432 (PivotSteps.append 11109 mask 22 5396 z433 z434 step433 (PivotSteps.append 11109 mask 22 5374 z434 z435 step434 (PivotSteps.append 11109 mask 22 5352 z435 z436 step435 (PivotSteps.append 11109 mask 22 5330 z436 z437 step436 (PivotSteps.append 11109 mask 22 5308 z437 z438 step437 (PivotSteps.append 11109 mask 23 5285 z438 z439 step438 (PivotSteps.append 11109 mask 23 5262 z439 z440 step439 (PivotSteps.append 11109 mask 23 5239 z440 z441 step440 (PivotSteps.append 11109 mask 23 5216 z441 z442 step441 (PivotSteps.append 11109 mask 23 5193 z442 z443 step442 (PivotSteps.append 11109 mask 23 5170 z443 z444 step443 (PivotSteps.append 11109 mask 23 5147 z444 z445 step444 (PivotSteps.append 11109 mask 23 5124 z445 z446 step445 (PivotSteps.append 11109 mask 23 5101 z446 z447 step446 (PivotSteps.append 11109 mask 23 5078 z447 z448 step447 (PivotSteps.append 11109 mask 24 5054 z448 z449 step448 (PivotSteps.append 11109 mask 24 5030 z449 z450 step449 (PivotSteps.append 11109 mask 24 5006 z450 z451 step450 (PivotSteps.append 11109 mask 24 4982 z451 z452 step451 (PivotSteps.append 11109 mask 24 4958 z452 z453 step452 (PivotSteps.append 11109 mask 24 4934 z453 z454 step453 (PivotSteps.append 11109 mask 24 4910 z454 z455 step454 (PivotSteps.append 11109 mask 24 4886 z455 z456 step455 (PivotSteps.append 11109 mask 25 4861 z456 z457 step456 (PivotSteps.append 11109 mask 25 4836 z457 z458 step457 (PivotSteps.append 11109 mask 25 4811 z458 z459 step458 (PivotSteps.append 11109 mask 25 4786 z459 z460 step459 (PivotSteps.append 11109 mask 25 4761 z460 z461 step460 (PivotSteps.append 11109 mask 25 4736 z461 z462 step461 (PivotSteps.append 11109 mask 25 4711 z462 z463 step462 (PivotSteps.append 11109 mask 25 4686 z463 z464 step463 (PivotSteps.append 11109 mask 26 4660 z464 z465 step464 (PivotSteps.append 11109 mask 26 4634 z465 z466 step465 (PivotSteps.append 11109 mask 26 4608 z466 z467 step466 (PivotSteps.append 11109 mask 26 4582 z467 z468 step467 (PivotSteps.append 11109 mask 26 4556 z468 z469 step468 (PivotSteps.append 11109 mask 26 4530 z469 z470 step469 (PivotSteps.append 11109 mask 26 4504 z470 z471 step470 (PivotSteps.append 11109 mask 27 4477 z471 z472 step471 (PivotSteps.append 11109 mask 27 4450 z472 z473 step472 (PivotSteps.append 11109 mask 27 4423 z473 z474 step473 (PivotSteps.append 11109 mask 27 4396 z474 z475 step474 (PivotSteps.append 11109 mask 27 4369 z475 z476 step475 (PivotSteps.append 11109 mask 27 4342 z476 z477 step476 (PivotSteps.append 11109 mask 28 4314 z477 z478 step477 (PivotSteps.append 11109 mask 28 4286 z478 z479 step478 (PivotSteps.append 11109 mask 28 4258 z479 z480 step479 (PivotSteps.append 11109 mask 28 4230 z480 z481 step480 (PivotSteps.append 11109 mask 28 4202 z481 z482 step481 (PivotSteps.append 11109 mask 29 4173 z482 z483 step482 (PivotSteps.append 11109 mask 29 4144 z483 z484 step483 (PivotSteps.append 11109 mask 29 4115 z484 z485 step484 (PivotSteps.append 11109 mask 29 4086 z485 z486 step485 (PivotSteps.append 11109 mask 29 4057 z486 z487 step486 (PivotSteps.append 11109 mask 30 4027 z487 z488 step487 (PivotSteps.append 11109 mask 30 3997 z488 z489 step488 (PivotSteps.append 11109 mask 30 3967 z489 z490 step489 (PivotSteps.append 11109 mask 30 3937 z490 z491 step490 (PivotSteps.append 11109 mask 31 3906 z491 z492 step491 (PivotSteps.append 11109 mask 31 3875 z492 z493 step492 (PivotSteps.append 11109 mask 31 3844 z493 z494 step493 (PivotSteps.append 11109 mask 31 3813 z494 z495 step494 (PivotSteps.append 11109 mask 32 3781 z495 z496 step495 (PivotSteps.append 11109 mask 32 3749 z496 z497 step496 (PivotSteps.append 11109 mask 32 3717 z497 z498 step497 (PivotSteps.append 11109 mask 32 3685 z498 z499 step498 (PivotSteps.append 11109 mask 33 3652 z499 z500 step499 (PivotSteps.append 11109 mask 33 3619 z500 z501 step500 (PivotSteps.append 11109 mask 33 3586 z501 z502 step501 (PivotSteps.append 11109 mask 34 3552 z502 z503 step502 (PivotSteps.append 11109 mask 34 3518 z503 z504 step503 (PivotSteps.append 11109 mask 34 3484 z504 z505 step504 (PivotSteps.append 11109 mask 35 3449 z505 z506 step505 (PivotSteps.append 11109 mask 35 3414 z506 z507 step506 (PivotSteps.append 11109 mask 35 3379 z507 z508 step507 (PivotSteps.append 11109 mask 36 3343 z508 z509 step508 (PivotSteps.append 11109 mask 36 3307 z509 z510 step509 (PivotSteps.append 11109 mask 36 3271 z510 z511 step510 (PivotSteps.append 11109 mask 37 3234 z511 z512 step511 (PivotSteps.append 11109 mask 37 3197 z512 z513 step512 (PivotSteps.append 11109 mask 38 3159 z513 z514 step513 (PivotSteps.append 11109 mask 38 3121 z514 z515 step514 (PivotSteps.append 11109 mask 39 3082 z515 z516 step515 (PivotSteps.append 11109 mask 39 3043 z516 z517 step516 (PivotSteps.append 11109 mask 40 3003 z517 z518 step517 (PivotSteps.append 11109 mask 40 2963 z518 z519 step518 (PivotSteps.append 11109 mask 41 2922 z519 z520 step519 (PivotSteps.append 11109 mask 41 2881 z520 z521 step520 (PivotSteps.append 11109 mask 42 2839 z521 z522 step521 (PivotSteps.append 11109 mask 43 2796 z522 z523 step522 (PivotSteps.append 11109 mask 43 2753 z523 z524 step523 (PivotSteps.append 11109 mask 44 2709 z524 z525 step524 (PivotSteps.append 11109 mask 45 2664 z525 z526 step525 (PivotSteps.append 11109 mask 45 2619 z526 z527 step526 (PivotSteps.append 11109 mask 46 2573 z527 z528 step527 (PivotSteps.append 11109 mask 47 2526 z528 z529 step528 (PivotSteps.append 11109 mask 48 2478 z529 z530 step529 (PivotSteps.append 11109 mask 49 2429 z530 z531 step530 (PivotSteps.append 11109 mask 50 2379 z531 z532 step531 (PivotSteps.append 11109 mask 51 2328 z532 z533 step532 (PivotSteps.append 11109 mask 52 2276 z533 z534 step533 (PivotSteps.append 11109 mask 53 2223 z534 z535 step534 (PivotSteps.append 11109 mask 54 2169 z535 z536 step535 (PivotSteps.append 11109 mask 56 2113 z536 z537 step536 (PivotSteps.append 11109 mask 57 2056 z537 z538 step537 (PivotSteps.append 11109 mask 59 1997 z538 z539 step538 (PivotSteps.append 11109 mask 61 1936 z539 z540 step539 (PivotSteps.append 11109 mask 63 1873 z540 z541 step540 (PivotSteps.append 11109 mask 65 1808 z541 z542 step541 (PivotSteps.append 11109 mask 67 1741 z542 z543 step542 (PivotSteps.append 11109 mask 70 1671 z543 z544 step543 (PivotSteps.append 11109 mask 73 1598 z544 z545 step544 (PivotSteps.append 11109 mask 76 1522 z545 z546 step545 (PivotSteps.append 11109 mask 80 1442 z546 z547 step546 (PivotSteps.append 11109 mask 84 1358 z547 z548 step547 (PivotSteps.append 11109 mask 89 1269 z548 z549 step548 (PivotSteps.append 11109 mask 96 1173 z549 z550 step549 (PivotSteps.append 11109 mask 104 1069 z550 z551 step550 (PivotSteps.append 11109 mask 114 955 z551 z552 step551 (PivotSteps.append 11109 mask 127 828 z552 z553 step552 (PivotSteps.append 11109 mask 147 681 z553 z554 step553 (PivotSteps.append 11109 mask 179 502 z554 z555 step554 (PivotSteps.append 11109 mask 243 259 z555 z556 step555 (PivotSteps.append 11109 mask 258 1 z556 z557 step556 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex11109

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness11109 : BoundedSquare 21 23 :=
  LiftTwo.bounded 21 23 Ex11109.P 11452 Ex11109.ops (by decide) (by decide) Ex11109.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness11109
