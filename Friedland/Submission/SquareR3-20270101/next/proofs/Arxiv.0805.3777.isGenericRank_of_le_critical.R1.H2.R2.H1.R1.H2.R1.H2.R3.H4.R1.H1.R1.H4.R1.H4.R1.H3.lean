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
namespace Friedland.Binary.Ex12167
def P : Array Point := #[(7083524,4862835,6003051),(3231672,2308636,2602965),(6358183,3779598,3254925),(7467908,4132693,6278755),(3528011,5538540,3476391),(339608,5378749,6953341),(2171952,8357217,5459582),(8098907,5873918,677155),(4288884,7691861,12787),(4076257,8241476,4987673),(3396834,6654894,1613210),(7702708,2997817,5860137),(6574980,690995,2805165),(6961311,2720634,1342847),(2544372,5140398,2008367),(8118495,967624,1871481),(3997986,4080590,5346894),(3003536,4924740,3759232),(4893764,5286060,3176331),(7479792,2812453,5958848),(7617804,7089025,7343584),(1832431,1597014,5652037),(4233621,2038731,4766000),(1168313,135972,7336154),(2364228,6136177,3476293),(1172273,2273632,264623),(6340146,982594,3374461),(795499,5916764,7312251),(5187256,1849358,5887374),(6705875,3121068,4760304),(2101400,6665446,3508339),(8281731,1430105,6477564),(7631505,2789516,5554902),(4467468,3574648,5947574),(8244203,6844376,392417),(5915414,521709,1389783),(6796595,843958,3735885),(5049121,6569275,535918),(7567917,1227744,2174554),(1232802,7174967,5884745),(2601707,5852486,1322771),(828487,1835206,3744379),(6122273,379451,4425605),(618597,6854502,7423461),(7540003,4813938,4087481),(7134292,5320109,7617191),(5737674,7633768,4709406),(2769896,7856097,5066530),(3960621,4481178,6337466),(4696058,5051373,581),(844743,5709196,7414483),(2967817,620731,326403),(3642098,223949,4148861),(2652451,1043910,2734216),(5124492,5326766,2617735),(5372261,1581426,7027446),(7658892,5086336,3916576),(1715284,6963268,418231),(8108482,4831444,6786769),(4634905,1004079,6901475),(4001449,3281703,7340169),(3713582,767825,8171988),(7258746,3104959,6815031),(4373432,6994795,3482426),(2185168,8225170,1577070),(522440,973466,4601673),(6753063,305279,8383746),(7704642,5079338,8078547),(4602824,181501,5310734),(7683919,1632348,8208855),(117791,8061715,700173),(782422,8142754,7025027),(6037321,1551658,6086392),(7047196,6023972,1094896),(3345575,1039308,8278059),(5958038,4020104,123559),(6919302,1766444,3370684),(6585458,6099821,7965383),(5604876,6717150,5691797),(5245110,512418,3502119),(9587,7859867,2652287),(5132965,5698778,28461),(4140432,191115,1791175),(6946299,4565378,119885),(7277980,3570350,6017352),(2794541,5205970,6331334),(2046073,851446,19777),(6126021,7012060,8222889),(2728012,2180367,6901572),(5902582,587239,5668702),(7302042,1852451,4432088),(528351,603743,5134348),(1602787,5426807,820275),(7692513,2525488,1597694),(4760626,2938479,997439),(1859788,3658009,5103291),(2001656,1512617,5446434),(6738947,512062,1665277),(8116316,4224810,7328740),(1195330,3918581,2536850),(6737558,330333,2348666),(4554930,5003679,5775893),(3757842,846589,8208381),(765175,5866348,1528582),(674829,8289918,840377),(8331747,3282263,3989668),(2684813,1672318,7163353),(7340765,2182156,7740754),(4260915,3007780,3327729),(8371593,7586646,5265019),(7825178,6137092,682375),(4104436,3944460,183254),(914844,7032393,2304467),(2528719,7569077,7666191),(4624365,7704786,3799857),(2441846,4779565,6709415),(5927067,1421237,6646643),(1046989,5852708,971228),(4592268,5642519,7225611),(2791314,1706367,2151584),(6832244,8108000,1119213),(7736392,6436985,5482518),(4532228,486967,4369337),(1704581,6615662,6855785),(8085264,5672392,5459166),(6706081,1327151,5410155),(5059888,7091936,2911292),(4590499,1358570,965608),(4929290,2871526,7313724),(2413045,4441552,1295538),(3732839,2102918,2335471),(768666,983253,7140717),(5002017,5006250,155813),(6693565,7729418,354819),(3228785,3710400,341109),(2659582,5583507,1725837),(4828911,1466493,5712615),(2030943,110762,2178265),(2435461,3956281,4683828),(1542403,5714997,2640006),(1588730,3438536,7939839),(6890967,7550570,3077729),(1566401,4774064,7872196),(276593,7338394,4760265),(5140314,4266448,7632385),(8231739,7696642,7125601),(5508459,2612599,352360),(2181510,5443649,7099782),(3997432,2996006,6284199),(579530,3260168,8063155),(753502,7026812,5883139),(5693550,5516485,5096889),(6355243,2104976,5497574),(1092402,1286920,4148047),(7354883,4702656,5975690),(1254520,5795042,5403467),(7745882,104324,7572482),(324149,3841599,3847556),(7067069,6220777,5369894),(673172,663320,3652741),(7534423,2817873,3124331),(5866345,6199317,7309924),(7743377,383330,4512474),(6957184,4566083,1495591),(4534881,2356219,1743523),(5733601,1131100,3150585),(3282430,2014360,4925166),(7028523,6393518,2441383),(5916346,7995429,74635),(4400446,4041859,1161462),(2312187,2954683,1266875),(4377093,5118189,2276446),(6808436,2414895,2796833),(1975532,5648918,2831249),(7126005,3013199,6623840),(1805240,4951609,3080310),(7508132,7943222,6027211),(5699845,7482165,786076),(4947611,5316263,2837497),(6922811,7161979,6538223),(7967206,5209971,5205451),(3518378,1110185,299184)]
def ops : ℕ := 0x140010008004000c007002c0060020009003000a003400f0038010004401500480170070016004c0180064014006c020006801e007c023007402100880240094028009ffff009802900ac02a00b002d00b802f00cc03000c403400dc03200e003500ec03a00d803900f003ffffc03d00f80400104042010c04601100470114049012004b0128055013404c0140051013c0530148054015c056013805a016005c016405b017405e018405f018006201940630190066019c06801a406bfffc06c01bc06a01d406e01b407001c807301d007101e407601dc07a01ec07c01f407801f80820207fff01fc080021408302100860220089021c08c022808d023808f024008b0244092025c0930260094025409a0264096026c09c027409e02840a0027c0a202900a502a00a6029c0a902b40ab02b00aa028c0b2fffc0b002bc0ae02c40b302d00b502d80b802f80b702ec0ba02f00bd03040b902fc0c303000cbfffc0c203100c803140c703280c603240d003340ce033c0d103300d303480d4035c0d503600d603640da03740db03780dc03800df038c0e203840e403940e6039c0e903a00eb03b00ee03a80f003b40ef03c40f503cbfff03e00f303d00fb03d80f703e40fc03e80fe03f40ff0404100040810304141060423fff0424104041c10b0428111043810d04301120440113043c11a0458118045411d045c11b0450119047011e047c12004941220484123049012604ac128049c12904a812c04c812d04b813404c013104cffff04bc13704d813904e013a04ec13c04d414004fc13d04f8142051014105141430518147052c149fffc14d0528148054414c053814f05401520550153055c1590558158056815c055415b057415f05942120844214084c21708682160854218087821d086c21c08642210888220088c21f0890225089815e08a7fff089c22808a822b08b022e08bc23008b423308c423208d423708d023d08d823808f023a08e7fff08f824108ec23f0908243091424609002440920247092824d092424e093024b094024f0948253095025909442570954258095825a097025b097425e097c26209802640984265098c26809a4267058bfff09ac26609bc26a09b426c09c427309c027409c827609dc27509b827909e027b09f027d09e827e09fffff0a042820a002840a182870a2028b0a0c2850a2828e0a342890a4828c0a4028f0a442930a502950a582970a6c2990a6029c0a7429f0a682a00a782a10a882a30a942a40a982a70aa02a90aa81610aaffff0ab82ac0acc2b00abc2b10ab42b20ad02b60ae42b70ad42b80ae82bc0aec2be0af42c30b03fff0b1c2c10afc2c20b182c40b202c90b282cc0b342c50b382cf0b402d10b482cb0b4c2d50b502d60b602d70b702d90b682db0b742de0b7c2e50b802e60b882e30b842e70ba02e40ba82ec0bac2e905802eefffc2f10bc82f30bd42ed0bbc2f00bdc2f60bd02f90be02fa0bec2fd0bf02fe0bfc3050c043000c0bfff0c0c3040c1c3060c203090c2830b0c3030f0c4430d0c383100c483140c583130c543180c643170c6831b0c7431e0c7c31c0c803210c883240c8c3260c943270ca432c0ca83280cbc32e0cac1660cb7fff0cc83310ccc3300cd83340cd43390ce83370ce033b0cf033d0cfc3410cf83400d0c3420d1bfff0d103480d1c34f0d1434a0d4434b0d2434d0d4834e0d583500d303550d4c3590d5035b0d5c3580d6835d0d7c35c0d783610d903600d883630d943690db03660da03670da836b0db436e0dbc37205a03700ddffff0dc43760dcc379108842310904291098425109c42a10a042e10ac42c10c042f10c443310b7fff10e843410c843710d443810d843b10f043f10e443e11104401104442110c44610f44471124445112044a112c44d113844f11304501144452114c454115845b115c45a1154458116445c0dd0163117845dfffc4611194463117c4601188466119046711a446811ac46f11b046a11b446e11c047111c8475fffc47411d847311e847911e047711ec47d11f047e121448111fc482120048612104831224488122c48d121c48a123c48e1244493123049012484941258499125c495126c49812704a01268375059049d12784a2127c4a1128ffff12944a812984a4129c4ae12a44b012a84ab12b04ad12cc4b112c84b4fffc4b712bc4b612ec4b512e04ba12f04be12e44bd131c4bf13084c1130c4c413004ca13144c613204c9132c4cf13384d113404d213304cd13584d313604db13504d713544d913684e0137c4e10de01671373fff13744e213904e713784e513984e813a44e313a84eb13b04ed13c04ee13bc4f513c84f113dffff13d04f813cc4f913ec4f613f050013e84ff13f450113f85021410509140c50614285051420507143c50b144450d143050e1440512144c5141458515145c518146851c147851b147c519148437b05abfff147452314805241494527149852214a452814a852b14b052e14b452f14cc53114c053614c853414e4535fffc53a14e053714ec53c14f854014f4541151453f15085441518547150c548152454a152c54e153454f1530551154c5501548554155455915605571568556156c55f1570561157855d0de81691583fff15885641594566159c56315a456815ac56c15a856f15b856d15c457015d857215d057515e057315f3fff15e857915ec57715f457e15fc582160c58016045841614588161858b1624633161c58a163063418d863918d463718e063a18ec63e18f063f19006411908646191c643191063d163837d05b0645192bfff192064b1934649193864f19306511950650194c6521954659195865a195c65b196065e1973fff198065f198c65d19846621990666199466a199c66d19a066919ac67019b066f19c466e19d467219d067319dc67619f467919e067a19ec67c19fc67e1a046821a186831a106801a1458f0df816d1a2c688fffc6871a286891a3468e1a4468c1a3c6901a486931a546961a5c6981a506991a6869c1a6ffff1a7469e1a806a21a8c6a51a7c6a11a986a81a906aa1aa46a71ab06ad1aac6b01ab86af1ac86b11ad06b31ad86b51adc6b81af46b91aec6ba1afc6be1b0c6c01af06c21b106c61b1c6c1163437c05affff1b146ca1b206cc1b246cd1b406cb1b386cf1b486d11b4c6d41b5c6d51b586d81b646da1b886db1b746df1b706defffc6e01b906e31b946e11b986e91bb06e71ba06ea1bb46ef1bb86f01bac6f21bdc6f11be46f61bd06f31bd46f81be86fb1bf06fd1bfc6fe1c047041c007031c147061c085910e0016ffffc7071c2070c1c2470a1c3470f1c4070e1c4c7141c4470b1c547121c587171c6471a1c707211c63fff1c6c71e1c7c71d1c807261c8c7221ca07241c9c7251ca472b1cb472c1ca872e1cc072f1cd07311cc87361ce47331cd47381cdc73b1cf473c1cf873f1ce87411d0c7401d087461d10748164838105c0749fffc7451d1c74b1d2874c1d3874f1d347501d447541d4c7521d547561d5c7591d6075b1d7075a1d77fff1d7875f1d847601d8c7681d947621d907661d9c76b1da87691dbc76d1db876c1dc47721dd47731ddc7701dd07791dd877a1dec77c1de077e1dfc77d1e007831e107821e047851e185940e0c1721e1ffff1e307881e2878b1e2478e1e3c78d1e407921e447931e507951e5c7961e607991e7c79a1e6c79c1e807a5fffc79e1e887a31e74845211084621248472128848213084e213484f214484b215885221548532140854216085a216485b215c85e217485f21808622170863218486521907a1164037f05bbfff219c86d219886e21a086a21b086b21bc87021c486921c887321d487421d887721e087a21e487bfffc87c21f487e220087f220c88422088852218881222088a222488c221c88e222c8902248891223488f224c89522508972258898226489a226c89c227889d227c8a122808a222a08a51ea05970e18175228ffff22988a922908a722a88ab22b48ae22bc8ac22c48b022d08b222d48b622e08b722e48ba22cc8bdfffc8bc22ec8be22fc8cc23048c0230c8c623088c423248cb23148c723208cd23288ce23448d2234c8cf23508d523608d623748d9235c8dc23408da236c8de23808df23848e323907a6165438405cffff23988e223948e823a88e9239c8ef23b08eb23b88f123c88ed23c08f423cc8f523d88fb23dc8f823e88f923f08fd23f88fffffc9012400902240c905241c9042420906242490b242890d243090e243c911244c910244891524589172460919245091a246c91c247491e2490920247c9261e9c5960e14174fffc9222484929248c92524a892b24a092724b092f24b893124b493224d893324d093024dc93524f3fff24e093924f493f24e8940250894124ec93e251094725189432520949251494c252894b253494e254c94f25409512550952255495725649562574958256c95a257095f258496025787ad167038b05ebfff258c9652588966259c96825a896b259096925b496e25b097125bc97225cc97025d497425d8977fffc97925f897c25e097a260c97b25fc980260498525f49822618984261c988262898b263098e262498f263499026489912650995264c9962660999266899d2670997266c9a0267c9a11e905930e081712693fff26789a226a49a526989a7268c9aa26a09ac26ac9b026b89b326b49af26c49b526c89b426e09b726dbfff26e4a552958a5726f8a582968a5c297ca592978a5b2984a622974a602990a63299ca6529a0a6629b0a6b29a4a6d29a8a6e29bca7229c0a7529c4a7629cca7829dca7426ec7aa166438805dffff29e4a8029f4a8129e8a7e29eca7c2a08a8329fca842a18a882a14a892a28a872a2ca8c2a40a8d2a3bfff2a3ca952a50a912a48a932a68a972a60a992a58aa02a6ca9d2a84a9c2a7caa32a88aa52a78aa72aa0aa42a98aaa2aa4aab2ab0aad2abcaae2ac0ab12ac8ab32ad8ab42ad49ba1ea45980e1c176fffcab82adcab92aecaba2af0abe2af4ac02b04ac22afcac42b14ac62b1cac32b20ac92b30aca2b2ffff2b38acd2b40ad42b44acf2b48ad32b60ad52b5cad62b64add2b68adb2b70ade2b7cae02b84ae22b8cae62b90ae52b9cae82ba8aec2ba4aeb2bb8aed2bd0aef2bd8af02bc8af527007af167838d05f3fff2bc4af82be8af32bdcafc2be4afe2becafd2bfcb002c04b022c3cb032c14b042c18b072c2cb08fffcb0c2c24b0e2c34b0a2c40b152c4cb122c44b142c5cb162c68b192c60b1c2c6cb252c7cb1d2c80b212c88b1e2c8cb262c9cb242ca8b2c2cb4b2e2ca0b292cacb2f2cc4b302cc89bf1eb859d0e3017bfffcb332cdcb362cd4b3b2cd0b382ce4b3c2ce8b402cf8b3d2d0cb422cfcb412d10b452d1cb462d20b49fffcb4a2d34b4c2d40b522d2cb4e2d3cb512d4cb562d50b552d5cb5b2d64b5d2d60b5a2d70b5e2d7cb652d80b612d8cb642d9cb662da0b6b2db0b692da8b6e2db4b702dc8b7127087b1168038f05fbfff2d88b752dccb6f2dd0b762ddcb7a2de0b7b2df0b7d2df8b792e00b7f2e04b832e08b852e10b872e23fff2e3cb862e24b8c2e28b8d2e38b8b2e5cb922e40b932e44b962e70b942e54b992e68b9d2e60b9b2e78ba02e84ba22e8cb9f2e94ba42e9cba92eacba62eb0baa2ea0baf2eb49bc1eac59a0e24178fffcbb02ec8bae2ec4bb62ed0bb52eccbb72ee0bba2f04bbb2ef8bb92ef0bbd2efcbc42f00bc32f0bfff2f20bc52f18bc72f28bc92f2cbcc2f34bcf2f40bd12f4cc6731a8c6b31b8c6631a0c7031a4c6c31bcc7131d0c7231ccc7631b4c7531e4c7731ecc7831f4c7c31f8c8031e8bce26f47ac166c38a05e4c7f3208c833213fff3214c813218c883240c893228c87322cc8c324cc8d3238c913248c94323cc9a3257fff3258c98325cc99326cc9f3270c9d3278ca03288ca83284ca33290ca53298caa32a4ca732accad32bccb032b0cae32c8cb132cccb532d0cb632f0cb732e4cb832eccbd2f489c11ec059f0e3817dfffccbe32e8cbf3304cc33324cc03308cc53310cc73318cca3320ccc3338ccd332ccd03344ccf334bfff3354cd43358cd3336ccd73360cdd3370cd93368cde337cce23390ce0338cce13398ce83394ce733a4cea33accec33b8cef33b4cf333d0cf233c0cf133d4cf733e4cf633e0bd627147b4168c3920607fff33eccfa33f4d0033f8cff33f0d033404d043408d053418d08341cd093428d0b3438d0c3440d0dfffcd0f3444d153448d14344cd163464d18345cd1a3470d1b3474d1e3488d1f348cd203484d2a3490d25349cd2834bcd293498d2b34b0d2d34b8d3234c0d3334d0d3134d4d392f509c31ec85a10e4017ffffcd3d34dcd3b34d8d3f34e8d3c34e0d3e3500d41350cd453510d42352cd4a3518d48351cd4d353bfff353cd493540d4c3544d523550d563564d57354cd58356cd553570d5a3578d5d357cd62358cd603584d653598d64359cd6835a4d6b35b0d6a35b4d6f35b8d7235c4d7035d0bd527107b316883910603fff35ccd7635d4d7735e0d7935ecd7a35f8d7c3600d7d35fcd823604d833610d853618d873620d8afffcd8c363cd893640d8b3644d8e3634d92364cd943658d983654d9a3664d97366cd9d3670da03678d9f3684da33688da43694da73698dab36a0dad36b0daf36a8dae36c0db22f5c9c61ed45a40e4c18236c7fff36d8db336e8db536a4db436e0db736ecdb936f4dc036fcdbe36f0dc23714dc43704dc8370ffff3718dcd3724dc7372cdca3738dcc3740dcf3754dd23744dd33758dd93750dd73760dda376cdde3780ddf3774de13788de33770de73798e793790de537a0e7739e8e7d37a4bd8271c7b61694394060ffff39e0e7c39ece7f39f8e803a04e823a0ce873a24e853a20e863a10e8a3a38e8c3a40e8b3a34e8f3a4bfff3a44e933a50e953a58e983a5ce993a68e9d3a6ce9e3a80e9c3a84ea23a7cea73a8cea63a94ea83a90ea93aaceaa3ab0ead3ab8eb43abceb03ac4eb23acceb53adcded2f709cb1ee85a90e601873adbfff3ae4ebb3ae8ebe3b0ceb83afcec43af0ebd3b00ec13b08ec73b20ec63b14eca3b30ecd3b27fff3b2ced03b38ecf3b48ed33b44ed53b58ed73b50ed93b70ed83b68ede3b7cedb3b84ee03b8cee43b94ee23b74ee83b9cee63bb8ee93ba8eeb3bb0eed3bbcef13bc0ef337b8bdd27307bb16a83990623fff3bd4ef23bd0ef63bdcef83becefa3bf0efd3be4efe3c04f023bfcf003c14f043c1cf093c18f083c0ffff3c38f0d3c3cf0b3c40f0c3c44f123c5cf133c50f153c58f183c64f1a3c28f1c3c78f1b3c74f233c7cf253c88f213c80f263ca4f273c90f2f3cacf353ca0f2a3cb0dec2f6c9ca1ee45a80e5c1863cb7fff3cc0f313cc8f333cd0f373cb8f363ce0f3c3cecf393cf8f3a3cf4f403cfcf433d04f453d10f463d08f493d1cf4a3d23fff3d2cf4e3d34f4c3d3cf503d50f563d48f533d44f583d54f593d5cf5a3d6cf5c3d74f5e3d88f603d7cf633d90f693d84f673da8f653d98f6837acbda27247b8169c3960617fff3dacf6e3db4f6c3dbcf733dc0f713dd0f753dc8f773dd8f793decf783de8f7d3df8f7c3dfcf813e08f80fffcf833e10f853e18f883e24f873e2cf8c3e28f8d3e38f8f3e44f903e48f943e4cf953e70f963e5cf983e64f9a3e74f9b3e78f9f3e80fa23e84fa63e90fa33e9cdea2f649c81edc5a60e541843e94faafffcfa83eb8fac3ea4fab3ebcfad3ec0fb33ec8fb13ed4fb43eecfb83ed8fb73ee4fbd3f07fff3f08fc03ef0fbe3f0cfba3efcfca3f10fc63f14fcb3f1cfcc3f24fd03f20fcd3f38fcf3f44fd33f64fd43f48fd53f5cfda3f60fdc3f74fde3f7cfd63f6cfe33f80fe537bcbde27347bc16ac39a0624fe63f84fe73f93fff3f88fea3fa4ff33facfe83fb0fed3fb8ff03fd4ff73fc8fef3fc4ff83fd0ff63fe7fff3fe8ffc3ff4ffb4000ffe3ffd089422908b422108e423508f424d0924245094425509742310904279096426509a426109b427109d427d0a042890a442950a14010df32f889d11f005af0e7818d428d0a642a50a7fffd0a842a90ab42b10ae42cd0b542bd0ad42c10b142d10b242d90b742e10b942effff43010bc42e90bd42f90c143190bf431d0c243110c343210c543290ce43350c943310d043450cb43490cf434d0d443550da435d0d643610db43650dd43790df437100237c4be0273c7be16b439c062d0e343810e2439d0e1fffd0e543910e643a10ea43a50ec43b90ef43ad0ed43c10f443e10f143cd0f5fffd0f243d90f743e50fa43ed0fc43f50fe43fd1014401102440d106441d1054411108443510b4425110442910f44391124459111443111744551144461119446911e400cdf22f849d01efc5ae0e7418cfffd113447111b447d11d448112344911214495126449d12844ad12a448912944b112d44b912f44c113844c5133fffd13444c913544e913744d913d44e513f44ed13c44f9141450914045211434519145451d14a451114e452d149453114f453515045451534551156454900537d0be327487c116c039f0639157fffd1594555158456d15a457115d457915f458516245951674581164459916345a516845ad16d45b3fff45a916e45cd17045c516f45d517445c917845d917b45dd17945f117a45f917f45f51804609181460d18746111864625188462d18a461518c463518e463d1924004df02f7c9ce1ef45ac0e6c18a4641191fffd1934651195465919a465d19b4671198466519e46751a0467d1a6469d1a246951a4468ffff46851a846b11a946b51b046a91ae46bd1ab46c51b346c91b446d91b546dd1be46e11bb46f11bd46e91b947051bf47091c047211c347111c747151c6472d1c9472900637d4be4274c7c216c43a0063ffff47311cd473d1d047511ce47491d1474d1d5477d1d847591d9476d1d747811da47891de478d1dc4777fff47851e447951e647a51e747b11e847ad1ee47b51ea47c91ef47c51f047cd1f647e51f447ed1f547dd1f848091fa47f11fd47f91ff4801201480d2054819204401cdf62f949d41f0c5b20e8419048212094833fff481d20f482920b483920d48452184851213484129c48592154a6529b4a8529a4a752a34a7bfff4a8929f4a812a44a952aa4a992a84ac12a94ab52ab4ab92b14ac92a74ab12af4acd2b74ae12b44ae52b64ad52bc4aed2be4ae92bf4b052bd4b0d2c0484900837dcbe627547c416cc3a206452c2fffd2cc4b152c44b1d2c64b252c84b292cd4b3d2ce4b2d2d74b412d14b512d24b552d34b612d6fffd2da4b6d2dc4b792e04b652e34b852dd4b7d2e24b952e64b912e94ba12ea4bb52e74bad2ec4bb92ef4bc52f04bc92f34be12f44bd92f74bd52f94bf12fd4be921e4034dfc2fac9da1f245b80e9c196fffd2fb48652ff4c013014bf93024c0d3044c153064c253074c2130a4c3130b4c353124c3d3104c4d30e485ffff4c453154c513164c5d3184c6531b4c7131e4c6931d4c8131f4c853234c913254c893264c9d3284cb132b4cbd32e4ca93304cb53294cc93344cd5336487500c37ecbea27647c816dc3a60657fff4ccd3314ce13374cfd3394ce933e4ced33c4d0133d4d053434d113424d153464d1d3494d29348fffd34c4d3934d4d2d3504d4534f4d493534d553564d5d3544d6935b4d713584d753604d6535e4d7d3624d853634d953664da93674d9136f4da136c4da536e4dad21a4024df82f9c9d61f145b40e8c192fffd3704db53714dcd3744dd53724de13794dd937a4df93774ded37c4e0537d4dfd3804e113834e17fff4e193884e1d3894e3938c4e2938b4e0938d4e453904e493934e5138f4e553964e5d39c4e693984e793994e6d39f4e8139d4e853a24e953ab4e913a74e8d3a8487100b37e8be927607c716d83a50653fff4eb13a64ea53aa4eb93af4eb53b24ec53b34ec13b44ed93b74ed53ba4eed3b84ee53bf4ef93bc4ef53c14f013c2fffd3c54f1d3c34f293c44f193c84f253cb4f313cf4f393cd4f413d24f553d14f4d3d44f593d74f653d84f693db4f713dd4f853e04f793e34f8921b4028df92fa09d71f185b50e90193fffd3df4f913e94f993e54f9d3e84fad3ed4fb13ea4fb93f24fbd3f04fc53f34fd93f44fd53f94fdffff4fed3f84fe93fd4ff14014ff93ff50094005011403501540a503d4095019408502d407503140e50354105059411504d4145049418505d415506d419507941a488100f37f8bed27707cb16e83a9066141c5077fff507d42050894235085424509d42650b5428509542950ad42a50b94aa50b142f50c54abfffd4ad52c14ac52c54af52d94b252b94b452dd4b852cd4b552e54bc52ed4bd52e94bf530d4be53054c253014c453154c6531d4cb53214cf53254cc53294cd50c92214040dff2fb89dd1f305bb0ea81995343fff53394d353494d153554d953514d753714d653694d853754df53794db53814e2538d4e153a14e45397fff53a54eb539d4ea53b14e653b54ee53bd4f153c14f453cd4f753c94f553ed4f653e94f953f14f853f94ff5401503541950153f55045409508542543748990153810bf327887d117003af067bfff542950c5415507542d50d5441512544d514543d50e5445515546d517546951c545951f546151dfffd519547952154895205491523549d526549552854a952954b152b54b953054bd52d54d553154d953854d153354dd53254e553b54f953a54f154354f554150e12274058e052fd09e31f485c10ec019f54fd5445503fff550954555255475521546553154f554154e552954b55515515535552554d5565557fff5561559556955b555d55c558555d5579560557d562558d56555a5567559156655a156b55b956c55b557055d157155a957255bd57355d557655dd57d55fd43a48a5018381cbf627947d4170c3b20687fff55e157e55e957955ed580560558255f1583561158556195875621589563158a5639592563558b5641593fffd596563d5915661594566d5975671599565559d566959f56815a256795a156955a356915a756995a856a55ab56a95ac56b55af56c95ae56c15b550cd2224044e002fbc9de1f345bc0eac19afffd5b156cd5b456d95b956e15b756ed5ba56f15c356fd5c057055be57195c757155c257115bd5737fff57295c857455c9572d5d057315ce57515d2573d5d357555d757595d857715d9576d5dd577d5de57895da57815e1578d5e457995e5579d5e957a15ed57a943948a10173818bf527907d317083b106815effffd5eb57b15f457b95f057c55f357d95f557e95f257e15f957f55f757fd5fb57f15fe5801601fffd602580d604581560658296075821609583960d582d60f583161058456145865612584d6175855616586161b587d61e587162258696245885620587562350ed22a4064e082fdc9e61f545c40ecc1a2fffd625589962758a562858a962b58b562c58b962f58c163158d563258d963458cd63758e164058fffff58e563a58ed63c590d63d590963e591164a592564c5af1648592d6bb5af56be5b056c35b016c45afd6c65b156c25b216cd5b296c75b256cb5b496cc593543c48ad01a3824bf8279c7d617143b4068d6d3fffd6d45b416ce5b3d6d15b596d95b5d6da5b556d85b6d6dd5b8d6dc5b796e25b956df5ba16e1fffd6e75b816e95b916ee5b996ea5bad6f15bb16ed5bc16f45bbd6f55bd96f25bdd6fa5bf56ff5bcd6f95c016fb5be16fe5c157015bf17025c0d7085c2564e50f522c406ce0a2fe49e81f5c5c60ed41a45c117065c1d70a5c2ffff5c3170d5c3d70e5c457125c557145c4d7175c6d7105c5971a5c6171f5c6571cfffd71d5c8971e5c817215c8d7245c957265ca17275cad72a5cb17295cb57315cb97325cc172f5ccd7345cd97355cdd73a5cf173b5ce573e5d0173d594143f48b901d3830bfb27a87d917203b706997385cfd744fffd7425d2d7415d0d7455d197485d1d7495d3174a5d4d74d5d397545d3d7515d41756fffd7555d4975a5d5d7585d6575c5d7d75d5d8975b5d9d75e5d857605d917635d957685d9976b5da976d5db97735da576c5dbd7725dc57755dd17765ddd654510d2324084e102ffc9ee1f745cc0eec1aafffd7705de97795de177d5df177b5e0577e5e0177f5e097835e117855e1d7865e2d7885e2578a5e3bfff5e3d7935e3578c5e417975e497945e597955e457995e697985e6d79e5e7579c5e897a05e7d7a35e957a15e9d7a65e917a85ea57aa5eb17b05eb97ad593d43e48b501c382cbfa27a47d8171c3b606957affffd7b55ead7b15ec97b35ed97b85ed17b75ee97c25eed7b95ef57be5efd7bc5f017c15f117c55f0ffff5f197c75f217cc5f357c95f2d7ce5f297cf5f497d05f457d35f517d75f597d55f697db5f617d95f717de5f757e35f857e05fa97e45f7d7e25f956525105230407ce0e2ff49ec1f6c5ca0ee41a8fffd7e75f997e95fb57ec5fa17eb5fb97f05fc57f45fbd7f25fd57f35fe97f85fd97f75fe57fc5ffd7fbfffd8025ff98046005803601d8055ff5800601980a602d808602580c6039810603580f6045812604d814606d816605d8156061819606981c607581f594544048bd01e3834bfc27ac7da17243b8069ffff608181e6085824608d828609d822609982560a582c60ad82e60a982d60bd83160d583260c183760cd834fffd83860ed83660e583e60f183a60fd841610983d611184361158466101848611d8496131851612d84d613984a613d8536141854615585a616d65351092314080e0f2ff89ed1f705cb0ee81a96173fff616585d617d86061898616331865618d8cd63398d0633d8d1634d8d463498d763598d563698d8fffd8d9636d8dc63758e0637d8de63918e163898e363998e8639d8e963a98e563b18eb63b58ee63c18f163bd8f263cd8f663d18f563e18f763e9864595544448cd0223844c0027bc7de17343bc06ad8fb63f18f9fffd8fd63fd8fe6419900640d90464059026415907642d90a642590c643990d6421912fffd90f644d91064459186451915645d919645991c646991b647991d647d9216481922648d924649992564a1929649d92b64b592c64b992a64bd93061c165f513923d40b0e1b30289f91fa05d70f181b564d1931fffd93364c993564d993764e593864ed93d64e993c64fd93e65019416511942650d946651ffff6531945652d94d6529948652594f6539950654d95565459546561952655995a655d959657995b657595c658595f658d9646581962659596665bd85e595d44648d5024384cc0227c47e0173c3be06b7fff65a196765a596a65ad97065b196d65b997165c997565cd97465d997765e597865ed97a65f997d65fd97c6603fff6605982660d984661598666259876629988663598c663d9906639991664d994662d99266619956659997666599a666d9a0668999e619d6565115234408ce1230049f01f7c5ce0ef41acfffd99d668599f66719a366919a666959a866a59a766a99ab66b19ad66bd9ae66c19b566c59b266cffff66d99b866dd9b966f19b467059bd66ed9ba66f99c067099c466fd9c367159c8671d9c667319cb67259ca67359cf67499ce67419d167519d56765868596144748d90253850c0327c87e117403bf06b99d7fffd9d367619d667699e0676d9dd677d9e167719de67899ea67ad9e367959e467999e967a19e767b19ed67b99effffd9f067c59f267cd9f467d59f767e99f867d99fb67e59fc67f59fe6805a0068099ff680da046819a056829a076821a0b6825a0d61a565951212374098e1530109f31f885d10f001af6833fff6845a0f6841a126839a14684da156861a176869a1b6859a196871a1d687da1e688da266881a21fffda256889a2768a9a2468b5a2f68c5a2968a1a2b68b9a3268b1a3068cda3468d5a3668e1a3768e5a3a68fda3d68eda3c6905a436909a3e6911871598144f48f902d3870c0b27e87e917603c706dbfff6901a4c6915a476929a466925a4d6921a4f692da506939a526945a54694da556959a576961a59fffda5a696da5e6971a606985a62697da5d6991a6669ada6569a9a6c69bda6e69b5a7069c5a736b7da7269d5a7969d9add69d1a776b81ae169e9a836199661514123f40b8e1d30309fb1fa85d90f201b76b9dadefffdae56b8dae86b89ae46ba9ae66badaec6bc1ae96bb5aef6bb9af36bd5af16bd9afb6bd1af96bddaff6be3fff6be9afc6c01afe6bf5b036c11b016c19b086c15b026c1db0d6c29b0b6c31b0e6c41b0f6c45b126c51b136c59b156c61b1969f186b596944948e10273858c0527d07e317483c106c3fff6c69b176c6db1f6c71b216c79b246c89b236c75b256c99b276ca1b2a6cadb2c6cd9b2e6cc1b2d6ca5b31fffdb2f6cc9b336ce1b3b6cd1b3e6ce5b3a6cd5b3d6d09b3c6cfdb416d01b436d15b466d11b4a6d1db486d25b4f6d2db506d35b4c6d45a8461cd662514524040bce1e30349fc1fac5da0f241b8fffdb526d4db546d55b576d65b566d61b5b6d69b5d6d8db5c6d79b5f6d89b606d91b666d85b6b6d9db68fffdb6a6db1b696db5b6e6dc1b736dbdb716dddb726dd5b766de1b746de5b7e6de9b7b6df5b816dfdb806e0db846e09b866e1db886e25b856a0986a598d4524905030387cc0e27f47ec176c3ca06e5b8a6e31b8bfffdb8d6e39b906e3db916e49b966e51b976e65b9e6e55b986e69b9b6e81b9c6e95b9d6e7ffff6e85ba26e9dba66e91ba96e8dbae6eadbb06ec9baf6eb1bb36ea1bb16ed1bad6ed5bb76ed9bb96ee1bba6eedbbd6ef1bbe6efdbc06f09a8161d1667515924540d0e233048a011fc05df0f381bd6f0dbc5fffdbc66f11bc96f1dbcb6f21bca6f35bcf6f41bcc6f39bd26f45bd36f51bd76f55bd66f71bd9fffdbdb6f69bde6f81be16f75be26f7dbe36f99be46fa9be56fa5be76fb5be86fadbec6fc1bee6fc5bf46fd9bf26fddbf96fcdbf56fe9bf869e1877599945549110333888c1128007ef17783cd06f1bfd7005bfcfffdbfb6ff9bff7001c047009c03701dc057035c08702dc097039c0c7029c107049c15fffdc0f704dc117059c177069c147081c197061c1c706dc22707dc217091c2570a1c2770b1c26708dc2a70adc2d70c1c3170a5c3270bdc3370d5a8561d5664514d24240c4e20303c9fe1fb45dc0f2c1bafffdc3670b9c3970f1c3a70ddc3870f5c3e70edc3f7101c41710dc447115c497109c4a7119c4c7121c477139c4ffffdc4d7141c527151c537159c557161c5b715dc597145c617175c5a7179c5c7191c5f719dc637195c667181c6871adc6c71a5c6a6a198725995454490d0323884c1027fc7ee17743cc06effff71cdc6d71bdc6e71c1c7573b9cef73c1cf473cdcf273d5cf673c5cf773e5cfa73edcf873fdcfc73f5cfefffdd007405d027419d07740dd097411d057421d0c742dd0a7439d0d7445d107451d13743dd127455d16745dd197461d1b7469d1c71eda8761e166a516524840dce263054a041fcc5e20f441c0fffdd1d7481d1e747dd277485d227491d237499d2574b1d2974a9d2874b5d2e74c5d2b74c1d2f74d5d3374c9d34fffdd3a74e1d3c74e5d3674edd3774f9d3d7501d3f7505d427525d44750dd457519d477529d48752dd4e7531d4f7541d4d754dc7e6a2187959a145749190353890c1328087f117803cf06fbfff7555d517549d577559d547581d597575d58756dd5a7589d5c757dd5e758dd617591d677595d68759bfff75add6975b1d7175bdd6d75a9d6e75c1d7275d5d7775cdd7475d9d7875e5d7c75e9d7e75fdd8175edd7d7601d827619d84760dd8771f1a8a61e9669516124740d8e253050a031fc85e10f401bffffda8b7615d887625d8e762dd8a7635d907649d917631d8f7651d937665d95765dd987669d9d766ffff7671d9f7685a7b7659d9e7681da27691da37695da77699da876addaa76a5dad76b9daf76c1dac76c5db376c9db576dddb476e1db676edc7d6a3188759d9465495104338c8c2128407ff17b83dd0731db976f9dc076e9dbf76f5dc1770bfff770ddbc7721dc67711dc57725dca771ddcd772ddcc7739dcf7745dd2774ffff7755dd07751dd6775ddd97769dd87771ddb7785ddd7779de4777dde0778dde277a5de57799de877a9dec77adde777b5df17215a8961d966b516924940e0e273058a051fd05e30f481c1fffddf077c9dee77bddf377d5df477d9df877dddfa77eddfd77f1dff77f9df97801e027815e01780ffff7811e06781de107835e087825e0a782de0e7831e127845e14783de167855e17784de187865e1a786de1c7885e1d787de1e7881e227899c7f6a6188859dd466495504438ccc22284480017bc3de0737fff788de247895e2778a1e2978a9e2b78b5e2c78b9e3078bde3278d1e3178e1e3378e5e3678d5e3d78ebfff78dde3b78f1e3f78f9e42790de447905e407919e45791de48793de49792de4c7935e4e7929e507945e537951e567955e527961e577209a996225678519d2564114e34308ca1220045f00f7c1ce7965e5a7971e5d797de5bfffde617979e607991e62799de657999e6b798de6979a1e6c79a9e6e79bffff79b5e7079c9e7179cde7479d5e7779e1e7c79d9e7979e9e7b79fde8179f9e7d7a01e887a09e837a39e907a49e877a31e917a35e8f7a55c816a3588a59e5468495d04638d4c24284c80217c43e0073de947a5bfff7a65e977a4de987a75e9b7a71ea37a91ea57a9dea67aa9eac7bfdf007c15f027c11f017c19f037c25f077c2ffff7c21f0a7c35f0c7c39f0f7c41f127c4df147c45f157c59f187c5df197c69f1c7c7df1b7c79f1d7c81f237c89e8471dda67615964550d12234048e012fc09df1f385bd0eb019b7c85e9e7c95f247c9df297cadf2cfffdf267ca9f287cb9f2d7cbdf317cc1f327cd9f347ccdf357cdffff7ce1f397ce9e9a7cedf3c7cf9f3d7cfdf407d09f417d1df447d0df497d15f487d29f467d35f4b7d31f527d41f4e7d3df517d4df547aa5c876a6988c59ed46a496504838dcc26285480417cc3e20745c1efffdc8071c9c84720dc887225c9371c5c8a7219c8c7235c927251c95725dc967269c9d7261c9bfffdc9e72a9c99722dc787189c4b70d1c1d7019bef6f61bc16ea9b936df1b656d39b376c81b096bc9f587d55f577d69f567d65f5c7d6dead72a5a9d623567c51ad25a4124e38309ca1620145f40f8c1d27d7ffff7d81f5e7d75f617d89f687d99f637d91f677da9f657da5f6c7dadf6e7dc1f6d7dbdf717dc9f747dcdf787ddffff7dd9f757dedf797de9f7d7df9f7c7e01f817dfdf827e11f837e19f857e1df887e29f8d7e25f8b7e31f8e7e45f8f7a7dc8e69f586c596d44a48e5028385cc0627d47e4174c3c206c7fff7e4df927e41f957e51f987e5df997e59f9a7e79f9b7e75f9c7e7dfa17e81fa27e8dfa57e99fa7fffdfa87e91fa97ea9fac7eb9fb07eb5faf7eadfb27ecdfb47ee5fb17eddfb67ed5fbb7ee1fbd7ee9fbc7f01fbe7f0dfc17efdfc27f15eab72ada9c622d67a51a5258411ce363094a14200c5f20f841d0fffdcac7f21fc67f11fca7f25fc77f2dfcd7f39fcc7f3dfd07f49fd17f51fd57f59fd87f4dfd77f7bfff7f71fda7271fd97f75fdb7f7dfe17f81fe47f89fe37f99fea7f9dfe57fa5fed7fb1feb7fb9fef7fa1ff07fc5ff47fcdff57fc9ff67ab9cae6a7d88e59f546c496d04a38e4c28285c80617d43e4074dff7fffdff87fe5ffb7ff1ffe7fe9fff800dffd8002002801a00180160078012008802e00a8032009804600dfffe00e8042012805e00f804e01480560198062016806a01c807a01d806e01f808a0208086023809602780b2024809a02880a9eba72c9aa1624167f51b925d4130e3b30a8a1920205f70f981d580ae02980ba02d80be030fffe03380c603480ca03580de03b80e603880da03a80f203f80f604280fa040fffe041810e044811604a81320468122049811e04b813e04d813a05081460528162055814e054815e056816605a817605c817a05f7af5cad6a898915a0146f497904d38f0c2b286880917e03e7075bfff816e060818e0628186064819e06581a606a81a206681b206f81ae06d81ba07281c207681d607381d207181dffff81ea07881e607b81f207e820607f820a085821e08081f6084821a089820e088823e08b824608d822a09082320948239ea8727da8e61f566c516d24a40e4e28305ca061fd45e40f4c1c2824e092fffe095825e09982760a0826a09e827e0a182920a3828a0a682960a8829e0a982c20aa82d3fff82ae0ae82b20b582da0ad82de0b88446110844a11382ee115845a11a8462114845e119847211d847e11b847a120849a12b84860cb7af1caf6a798925a05470497d04e38f4c2c286c80a17e43e8075ffff848a12584a2129849212784aa12c84ba12d84c213184be13384ca13584da13984d213784ee13884f213ffffe13e850a140850613d851a143852e145851214a851e148853214e852614d853e154854a156855e1538566155854215b82f1ebe72c1aa0623d67e51b525c412ce3a30a4a18201c5f60f941d4fffe158856a15c857a15d858215f8586162858e1668592169859616a859e16b85b616c85ba16f85cbfff85c217385d217185da17585e217985de17d85f217e85ea17b860618086161828612183862a189861e18e861a188863618b86320ba7b01cb16a6d8935a09471498104f38f8c2d287080b17e83e90762190863e193fffe19286461948662199865e195867619a867e19c866e1a0867a1a2869e1a3869a1a4fffe1a186a61aa86b21a886961ab86ba1b286be1b086c61b486d61b386b619685fe168854613a848e1b686e21b786e61bc86ea1bb8331ec172d5aa4625568451cd2624144e4030bca1e20345fc0fac1dafffe0cd86fe1be833a1c087061c486f61cc87161c6871e1c2870e1c8872e1c9872a1cd874e1ce873e0d0834bfff87421d5874a1d4875a1d887461d787721d9876a1db877e1dd878e1e4877a1e0878a1e5879a1e887861ea879e1eb87b60d67b09cb36aa18975a1947549910533908c31288080f17f83ed0773fff82621ec87ba1ef87c61e987c21f487ce1f687d61f787e21fe87ca1f987ea1fb87f21fd87fe201880a20388020b98817fff8812206881e208882620a882e20c883620e883e210884e21288462148862219885e216886a21b885621e8259e8571d1a63614964150c121f4038dfd2fb09db1f285b90ea0197fffdaa6887221d887e220888622388a2226889222288aa225889e22b88b222988ba22d88be23288cffff6a8e23088d623488c623688de23988e223a88f223b890223e88f623f890a2418912243891e24589262468936248892a24b89320d57aedcb46a958945a0d472498505038fcc2e287480c17ec3ea0767fff82be24e893e2508946252894e2548956259895a257896225c897e25a897625e896e2618982263898a26689960bdfffe269899226789a226c89b626a89ba26b89c627289ce26f89c227789d627d89e227689ee27489e627c89fe27e82c9ea17241a7f61b965d513123b40a8e1930209f71f985d50f101b3fffe27a8a022828a1a2818a162848a0e2898a1e2888a2a2908a2e28e8a3628c8a4628f8a4e2948a5e2928a62295fffe2968a762998a6a29b8a9229c8a7e2a18a7a2a28a962a08a9e2a68aa62a88a8e2b18abe2ae8aae2b08ad22b38aca0be7ac9ca16a4187b59b945d493103b38a8c1928207f717983d50711e868aabfff8ada2b98ad62b78aea2b88af22c08b1e2bb8af62be8c922c58b0e3218c9a3228c96323fffe3278b1a32a8ca5e898ca232c8cba32b8cb632f8cc63338cca3348cc23358cf23378ce23398cfa3368cea33b8cfe3408cf62c8833dec572d9aaf627968d51f126b4168e4930e0a2720586050fd01e38d07fff8d0a3448d0e3458d1a3488d1e3498d2a3518d3e34b8d4a3508d3a34c8d363548d563618d63fff8d5a3538d6635a8d6e35c8d823578d7635f8d8a35e8d923638d963668da63678daa36b8db236e8da23718db636f8dca3738b3e0d37afdcc06acd8a25a4548049bd05e3934c3c28ac81a18243f8079ffff8dc23748dd63778dda3788e0637a8e023798df637b8df237e8e123828dfe3838e1a3888e1e3858e27fff8e3638a8e3238b8e3e3908e3a3918e4a3948e5a3938e5e3958e6e3998e7639a8e7a39f8e723a08e623a48e9a3a38ea22c98361ed17305ab0627d68e51f526c416ce4a30e4a28205c6060fd41e4fffe3a28e963a18e9e3a98eb23ae8eae3aa8eb63b28ebe3b18ec23b48ece3b58ede3b88eda3ba8eee3bc8ef63c0fffe3be8efe3c18f0e3c28ee63c68f123cb8f223c78f163c98f323cd8f4e3ca8f4a3d08f3a3d58f463d48f6a3d68b460bf7abdca06a3d87e59b545c492d03a38a4c18281c7f617943d4070ffff61f22ca8f3e3d78f663d88f723de8f6e3dd8f863df8f923e28f823e38f963e68faa3e78fae3e88b33fff8fb987f8fb63e98fb23f08fbe3f28fc63f38fd23f88fd63f68fde3f98ff23fd8fea4008ffa3fb8ffe4039006404900a2cb8389ec37321ab7629969552112734188e513100a2f207860d0ff01ebfffe40690164089026407903240a903e40e903640b904e2ce904241190524129066416905641b90622cd906a41cfffe417907641f908a41e9082421909a424908e425909e42890aa42990b242d90ae42e90be43290c643090da4348b420c07ac5ca86a5d88659d5464494d04238c4c20283c7fe17b43dc072ffff90cdec672de43590e243990de43a90f243b90fa43d90fe4409112441910a445911a44a911e443fffe44972e5eb9912244c912e44e91364529142451913e4539152455915a458915e45a916645f917245d917a45b9186466918e2d28345ec47311ab5629169352092714180e4f30f8a2d207060b0fe81e98b724649182462fffe465919e46991a246b91ba46f91c246d91aa46c91ce47291d247591c647991dbfff91de2dd9202478920647b91ea47d91f247e91fe482920e484921a4889226485922a48f9236487923a48c922e49092464928b7e0e47b49cc26ac58a05a3d47e49b505c392cc3a28a4818181c3f607960d7fffe0e88b52494924e495925e496927249a926e498927649e92824a1928a4a3929a499927e4a5fffe0e392920c18b8e4a792a64a892aa4ac92ae4ad92be4ae92ca4b192d64b092ce4b692de4ba92f24b492fe4c192e24c2930e2de8399ec8735dac662d56a4524d28241c4e60313ca3e20b461c102c1fafffe4c593024c4931a4c793224cc932a4d793264cd935a4ce936e4d9936a4d893764dc937e4de94ca4e094d3fff94ce535938653694de53a94e253994ee53d94f253f94fa5409506543950a544951a545952e547953254a95264e48b8a0d47b1dcb86a9d8965a15474498d0523904c30287c80e17f43ec076e2e1fffe54d938a54f954654e95565579552550954a5569562559954e55b956a55d957a5659582561fffe4ed8b9a55c95a6562958e567959256695b256f95c256b95aa56895b657395c657295ba57795e257495e657595f257a938e2e483a9ed97319ab8629d6965215274418ce523104a30207c60e0ff41ec9397fff95ee57e95f6583960257f9606584960a586961e588962a590963258e961658b963e59196264ef964a594fffe593965a595965e598966a599967259d966e5a0967e5a1967a5a296965a6968e5a796a25aa96a65b196ae4e78b4e0c37ad1ca36a4988159c145f493903d38b0c1b28287f917a03d7071a5acfffe5ae92e65ad96c25b496be5b296ce5b696e65b596de5b896f25c196ea5c096fa5bf970a5c393c25bd97125c5971bfff971e5c8972a5c997325cb973e5cd97565ce97525d097465d6975e5d397625d9976a5dd976e5dc92ee2ac826de8a71e5a68615d64650d5224404ce022fc49e01f3c5be0eb419c977e0c2977a5e3fffe5e597825e297865e4979e5eb97a25e697aa5ec97b65ee97be5f397ca5f597c20f997c65f6fffe5f497e25f797e65fb97ea60298065fc97fa5fd980e5ff98166089812606981e609983a60b982a60c983e4e68b560c47acdca26a4588059bd45e493503c38acc1a28247f8179c3d60717fff7b4e0c598366109846613984a6169856614986e619986261d986a61c9882621987a61f988a624fffe6257b260ca988e628989a62798aa62b98a662c98be63098ca63498b663198ce63698fa63598e663798e263a98f263d93c62f7839ded57315ab4628d6925205270417ce4e30f4a2c206c60a0fe41e893ca63f990264298ee648992a6499906646992e64e990ffff991e64c995264d9946650994a653995ffff93ba64f9956658996665a995a65d996e65e997e660998666299a2663999a664999e66599a666b99b266a99b666f99ba4f38b820e57b51cc36ac98a15a4147f49b905d3930c3b28a881918203f7079bfff8bd64cb99ca67499c667099da67799e267599ea67e99ee67999f667c99fe6809a126819a0a686fffe2f39a3a68393d26859a366889a2e68c9a466939a3e6909a4a6949a566969a5e6989a6a6999a6e69c9a7e6a29a7669e94122f483b5ed6732daba62a5698521d2764194e54310ca3220846100ffc1eefffe6a09a8e6a49a966a79a9a6a89aaa6a99d127489d1e7459d2a7439d2674c9d2e7469d3674e9d3ffff9aae7519d4a7509d567539d5275b9d5a75f9d6a75c9d7675e9d867609d8a7659d8e7679d927699d9a7689db676a9ab24f58b9e0ec7b6dcc96ae58a85a5d48649d5064394cc4228c4820183c3fe07b7fff9db27719dae7729dce7749dd67769de677a9dee77e9df27779e067789df67809e0e7829dfe784fffe7889e2e7899e2a78c9e4278d9e3e7919e3a7929e4e7969e527999e567979e6279a9e6e79f9e8e7a09e867a29e966ad93da2f683f1ed77369ac962e16a7525928541d0e633148a4120c061f10381fdfffe0d99aba7a69ea67a89e927a79eaa7ae9eae7ac9ec67ad9ebe7b09ee27b29eda7b79eea7bb9ee7fff9abe0db9ef67bc9efa7c09f067bf9f0a7c59f1e7c49f1a7c89f267c39f3e7ce9f427cd9f467d29f4e7d59f527d89ac64f88be20eb7b69ccc6aed8aa5a6548849dd0663954c4428cc822184440007be2fdfffdedc9ac25059ad27d69ae67da9f7a7dd9f5e7d99f727e69f927e59f9e7db9fa27ea9f7e7e9fffe2f97b2a6b3941e7ec9fae7ed9aea7ee9fbe6b29fc27f19fd67f29fd27f79fce7ff9fda7fb9ff67fca0028019ffa6bb941a30a83b9ee97361ac762d96a5525128341c8e613140a3f20b861d10301fbfffe6bc9af67e0a016803a00a806a03a804a01e80ba032812a02280aa026813a052815a036816a05ffff9afe6bea06281ca06a81ba06681ea08281fa0a6824a07680f9fe27e19f2a7b39e727859dba757a086822a08e82c9b0250a8c2e1017bc1cdf6b398bd5ab149b4a2907939a0c5729188351890413080bfffa0ba6c1a0ae82aa0be830a0b6831a0ca834a0d6833a0de836a0ee838a0e683aa0f283dadf6840a10e842a106844fffe6c7a116847a12284ba11a849a12a84ca13684ea15e84fa142859a552955ad9a858adb6956a16a6c293422bf82cdea27245a8061bd65e513523c40ace1a30249f81f9c5d60f141b4836bfffa09a85ca16e85ea18a860a176863a192866a1a286ba17e861a1a6865a1c2867a1be86ea1c60faa1abfffa1ce872a1d2875a1da879a1ee86ca15683ea0968109fe67e29f2e7b49e767869dbe758a1deb69a5be8789b164f78baa0dc7b2dcba6aa58985a1d4764995054390cc32288481017fc3ee07766c3934bfff8ba2885a1fe87a9b1a87da1f2880a22e887a226882a56296ba232b84a5b296dae4eb65fffe6d08b966c4933e888a23a886a22a88fa236891a24295aa5c6982a566983af0eb7cadfab7fada289daeaa987a24a6d8943630e83f5ee8736daca62e56a8525d28641d4e64314ca4220c4620103c1fefffe51ca25689c942689ea27e8a6a28e8a0a28a8a1a2968a4a29e8a8a736986a6668ada6ca988a66bfff94228a9a2aa8af92f68aba2ce95da2d2957a57a95fa56e960a58a964a5ba9b4a67e984a5ca963a572b94a67a8ac9b4651b8c361057bb1ce36b498c15ac149f4a3907d39b0c5b292883918a0417081a2edfffe8519b4e4d599128539b36854a586852a596967a5a2970a5d2976a5e6973a5e2975a5ea9779ad62fcfffe8ae943a8b5a5ee97c9b528b8a6166d2a5fa8b6a632989a63a98ba636990a64698aa63e992ae029b0a2de6d693ee2eb8375ecc72edaaa626568851dd2664154e4430cca2220446000fbc1de947e6e9a2e7fffa5fe8bca64e99ca6568bba676996a6869a0ae5a99ba68e9a2af12babad9ebacae57fff9b264f9a2ea9a5a2f68bea6929a7a6aa9a9a6a29aca6c69a6a6d6bc1a6ceb9baebeb98ae06b6aa6dabc5a6f28bf9b9e51d8c320fb7ba9cd96b218b75a994954a110733988c51290082f187840d07f22dbfffe4d19b228939b569b8a1fa9b9a6de9bba6ea9bda6fa9bfa7029c1a7229c4a72e9c7a73e9c3a3022fb9b77fff93526cca73a9caa30a9c9a7329d0a74a9d3a7469d5a7629d4a75a9d7a7929dea7829e3afc29e1a3066e893a62d8831deb07295a94620d672518525040fce2e3074a0c1fec5ea0f641c8a7a69dffffe9e2a7a29e5a79a9e7a7aa9eba7b29eea7b69f5aeb69f8a7dabc6ae5ebc9afcabefb0769f1a7e69efa7dffffa7ee9faa7f29fda8029fea80a9ffafd2a03a836bf3a806bc2aecab9cae16b6eb5dac1ea8328c49b5e4d38b0a0b17a81c8f69f986d597144b48e90293860c0727d87e517503c306ca51ea09e6dc9babfffa316894a20e8c3a816a04a822a0ea83ea10a846a06a852a12a84ea16a856a17fffe6d993f26eca31a8b1a862a1aa25a8caa876a1fa8928cba88ea19a8729daa89ea25b5ded8db5e6a2cb07ea26a3326ed94923128409ef17381acf62f96ad527128b41e8e693160a4720d86251050203fffe8ce9c5a9f2a86e8d0a8a2a29a8ae6feadc6a2aa8b6bb3af2aa31afc6c22aebac25afdec20b69a6ebfffe6eea336a2ea33ea32a8bea3aa8eea3caf1eb6bb0d2c23ae0abf5ae66dd3aec2da5b63ad78b8bac36a8f68d49c5e50b8bea0e97b61cc76ad98a55a5148349c90613940c3f28b881d18303fb07abfff7b768978b066df9a1e898a76e899a8cea30a8faa42a6b6a3fa906a46b5eea40b63ed92b692dbb7baffff9bfe8d18b128e1a826a439a268d3a882a44a8d2a45b6f2a47a946a36b74aa55b6a6d93b5f2dbdb086a53a38a6f0943e2fe83bdede7329abc62ad69a5225278419ce563114a34208c61210041f0fffe8e39bbe6f3a39e8e4a396a48a936a4ba92aa4ea94aa54a95aa59b752dd5a96ed90b6aada7b6fa6daa39bfff9bc68e8a3aaa37a976a5ea206a57a962a5aa97edd8a986a5ca9a6dd6b6feda8b646d7ab80ac26a9a28e99c0a4fd8bb20e07b3dcbe6ab589c5a2d47a49a5058391cc362894814180c3f207862eefffe6dea3aea62a982a6d9c02a6badcab88adc2b6fb03ec0ea9c6c0cb02ec0ab026c08b01ec06fffe6f28bc6701a3e6a70a9aaa64a9baa6fb0d6c63b0e2c3ab09ec10afe2bd9af2ebb4ae76b86add2e01b1eaa73a3e2719948e313841def47395ad4630d6b2528529041fce6e3174a4c20ec62a1064208fffe50c9c0e8d2a35a71ba9fea72a9d6a81aa02a6caa0aa84aa5aac6b706dc0b75ee04b8c2e5db8be8fcfffe70493b26f4a3b2a87aa1aa83aa16aaeaa5eac8ab16e32aa66e0aae26ddcb716daeb65ed80b97ec37ac2a9269c165128bfe0f07b7dccd6af58ac5a6d48a49e5068395cc4628d4824184c40207c7fff9c228daaa72a98af6ebdaaf62bdca446bdeaf8ae21af86be0af76e06b816e1bb802e19b862e179b2a8fafffea9aaffa8d5aa6eba2af42b8bb0b2c64b972c3cb8c6c15b826bb9b76edc4b6b6d96b5fee1caf9ea9ea43e70693fa2ef8379ecd72f1aab626968951e12674158e4530d0a2320486010fc01dffffe89aa2c28c8a31e8d7a3728d9a37a8f1a36e8dda3f68eda4028eea3fa901a3fe8efa44e912a443fffa49e902a41e8f3a3628c9a2ca89ba21286da15a83fa0a28119fea7e39f327b59e7a7879dc2759b982c4caa2a93e9bda52a8c661087bd9ce66b558c45acd4a24a4508039bcc5e293483c18ac41a08268f7fffe6e0a3c2a498b5aa89aabea93aa32a9daa7ee38b876b9faf36e34b8cee37b80ee47b91ae1aa456300a4a3fff9b6eaa1aac6ac4aa8aa88ae1eac7b98ab9eb8d6e1eb81eaf4b766dc2b6aed94b5f6e45b0e6b0ba4126f593a22d78319eb57291a936209671518124f40f8e2d3070a0b1fe85e90f601c7733a91aaacaa74fffea8faac2a76aa36aadaa2eab3aadeacdaad6ab4ab2aac9ab32aceace6af3ab2eb38fffe917ac26af271daad1aadaaa3aa42a78a98ea4ca8d6a1ea81e9f0a7669c2a6ae994a5f6966b97ac62acde92a9c565108c060f17b81ccf6af98ad5a7148b49e90693960c4728d8825185040307ca6f7fffe4faa452b0daa3ab0cb10eacfae82bb6aed6c55b152c53ac3ac51b142c4fb13ac4db35ac4bfffe718940aa79a45aad0ac42b3babdac90b1e6c66b14ac3bb092c0dafdabdfaf22bb1ae6ab83adb2e49b356b4ea4f66f8948230f83f9eed7371acb62e96a9526128741d8e653150a4320c862110401fffffe8dfaa9aa92aa92aa0aaf6abcaaeeabaaae6ab8ab4aac0aafaabfab06ae0ab7ead8ab76adcab6eb4facf291cac3eaf7fffead3ab0aaa5aa52a77a996a4fa8e2a21a82a9f3a7729c5a6ba997a602969b986c91ab8e8e09b2e4be8ab609c7a2dc7a69a5858591d4364895014380cbf227847d016fc3ae0677fffa466c5aafe6c3eb19ec65b1f6c7b8ba6c68b1fedf3b7cac6ab7c2defb7badedb7b2debb7aade98c5a93ffffebccafeac11b0a2c7eb0f6c6bb15ac69b992e4bb8dae1fb822be3b76adc3b6b2d95b5fadf1b24aafba46270794062f0837dece72f5aac626d68a51e5268415ce4630d4a24204c6020fc41e0fffea7da9f2a7ba9eaaa7ab52aa9aa46aabab56adeab96ae4ac46ae2ab86b25ac92b23ac8ab21ac82ad6aba7fffaaa2af5ab9ead7ab0eaacaa56a7ea99ea50a8e6a22a82e9f4a7769c6a6be998a60696ab996c7cac9a91b9c325008bca0e17b41cbf6ab989d5a3147b49a90593920c37289881518103f3078bfff8c62940a3ee6b79c3aaaaaedeae6a99aae8b04ae4fb93ae7bb932e63b92ae77b9dae75b9d2e73fffe3029ada9059c2a929abfab27aceac80b24eb12b99ae48b8eae23b832df5b77adc7b6c2d99b60ae78b362b51a50e71a948631083fdeee7375acc62ed6aa526528841dce663154a4420cc6221044200fffead9a3ca8f493fe6e1abaabfbabb6af8b936bceb9a2ed8bb5eed6bb56ed4bb4eed2bb46ed0bb3e941fffe503a41a6e2abb2b29ad42b15b20ac94b9e6e67b942e39b88ae0bb7d2dddb71adafb662d81bb6acd7ad0292b9c7a5118c0e0f27b85cd06afd8ae5a7548c49ed06a3964c4828dc826185440407cec6cfffec71b366c81b1b6cdbb36acdca4b2e7abab2e7db882e7cbaa2ea7ba9aea5ba92ea3ba8aea1fffe92fb04ebe4b0a6c40b15eedeb1bac83b266e82b9aee51b8f6e26b83edf8b786dcab6ced9cb616eaab37ab57a51a6ce9496314840def27385ad062fd6ae527528c41ece6a3164a4820dc6261054204a4bbfffa3d6af9abfeafaabf6c85ac02bfcb272c3fb212cb0b262c97b25ac95b2aecaab2a6ca8b29ffffa4b6b28ac4e8f6abc2ce0acf6afcb26ec87b1c2c59b10ac2bb052bfdaf9abcfaee2ba1ae2ab73baaecadad529459c265268c561047bcdce26b458c05abd49e4a3507c39acc5a2924838189c4160817fffa47a514a476930ac0eb01b392c9ab0aace1b43acdfb432cddb38ed09b422d07b41ad05b412d03949ffffa47e903a50ab53b39ab14b2b2c9eb22ac73b172c45b0bac17b002be9af4abbbae92b8daddae7eb43eb3ea4c671c944e30683d5ee4734dac262c56a0523d27e41b4e5c312ca3a20a4618101c1f6a422b02fffdeb6a42ab18ac66e99ac5ac58b9fee95ba52e93ba4ae91ba42e8fba3ae8dba32e8bba29ef7a4ce920fffeb05acb6b52bb76b44baa6caeba06e6ab94ee3cb896e0eb7dede0b726db2b66ed84ba62d0bac6a90b9be64ea8b660c87addca66a5588459cd462494504038bcc1e28347fc17ac3da072670bacaffffacaab41b2e2b3fb222c9fb106cb3b2cacb1b31ecafb316cc4b30ecc2b306cc0b2fecbefffe720acbeb1db42aaebb396b42b2d6ca0b226c72b16ec44b0b6c16affebe8af46bbaae8eb8cadd6e54b326b55a512711948a3118401eef7379acd62f16ab526928941e0e673158a4520d062310482019c76924fffe932abbab04acb2eadbc2ebe5bb6ef08bb66f06bc16f04bc0ef02bc06f00bbfeefebbf6712fffe921a426b06accab56bb7ecb7bac6e9aba0ee6cb956e3eb89ee10b7e6de2b72edb4b676d86bc1ecc6ad0e9349c865158c120f37b89cd16b018af5a7948d49f106b3968c4928e0827185840507d290cfffe6fbac5eb1bac72f0cbac2eafb1bee96bc26f35bcd2f33bccaf31bcc2f2fbcbaf2dbcb2f2ba522723acc3fffad1ef0dad66ee3b2daeb5ba7ae87b9c2e59b90ae2bb852dfdb79adcfb6e2da1b62af36b32ab1ea4366fc93ae2da8325eb8729da966215674518d2524104e30307ca0e1ff45ec0f6c1cafffeb35bbea9229c36adabbdaef5bbd2c86bbcaef1bbc2eefbbbaeedbbb2eebbbaaee9bba2ee7bb9a947fffe70fbce6b2ebc3ab58bb82cc8bacae9bba12e6db95ae3fb8a2e11b7eade3b732db5b67ad87bbded0dad169379c7e5168c160f47b8dcd26b058b05a7d48e49f506c396cc4a28e4828185c40607d692594a7fff9c42b31b286d12b452d3fb276d3db4f2d3bb4ead39b4e2d37b4dad35b4d2d33b4cad31fffe5179b8e923b446b34b39ecccb2e6ca2b22ec74b176c46b0bec18b006beaaf4ebbcae96b8eaddef11b50ab5ca52e72694ae31a8425ef8739dad663156b4528d2924204e70317ca4e20f462c106c20afffe935a536aefb342ccfb33accdb3eaccbb3e2cf7b3dacf5b3d2cf3b3cacf1b3c2cefb3bacedb3b3fffa4dad41a43ad13abc6ce8b346cbab28ec8cb1d6c5eb11ec30b066c02afaebd4aef6ba6ae3eb78bceecfcad7a9519c9652f8c7a10d7bf1ceb6b698c95ae14a74a5908539d0c63294884118c041f083acfdb3eeeccb3fecfebb26ec8bb1eec6fffeec4bb0eec2bb06ec0bafeebebaf6ebcbaeeebabae6eb8fffece2b4faf37b442f0abbceedcb2d2eaeba5ee80b9a6e52b8eee24b836df6b77edc8b6c6d9ab60eec5b3e6b5aa52672294a23178419ef57391ad363096b1528128f41f8e6d3170a4b20e86291060207a532b5bbcfffffacdaf53bd4af3abd42f38bd3af4dbd32f4bbd2af49bd22f47bd1af45bd12f43bd0bfffa4e6b33bcf2b48bc42ef9bb8aecbbad2e9dba1ae6fb962e41b8aae13b7f2de5b73adb7b682d89bd56d15ad7e94e9bea52c8c6e10a7be5ce86b5d8c65ad54a44a4d08239c4c60293c83e18b441c082ffffad1ab62b4b6d2cb4aed2ab4a6d28b49ed26b496d24b48ed22b486d20b47ed1eb476d1cb46ed1afffeb4ab512b1fb45ad02b3aecd4b2f6ca6b23ec78b186c4ab0cec1cb016beeaf5ebc0aea6b92adeef3eb4c2b61a54272894ba31d8431efb73a9ad963216b752992954210e733188a51210062f107820dfffe6e59b9273f9c4e73d9cf273b9cea7399ce27379cda7359cd27339cca7319cc272f9cba72d9cb3fff9c927149bf66e69b3e6b89a8668a99ce65c991662e985e60097a65d296ee5a49636576957e548bd3ed19ad7694a9cfa52d8c7210b7be9ce96b618c75ad94a54a5108339c8c61294083f18b841d0832d40fffe740b5cad71b5c2d6fb5bad6db5b2d6bb5aad69b5a2d67b59ad65b592d63b58ad61b582d5ffffe727b50ed2eb45ed00b3a6cd2b2eeca4b236c76b17ec48b0c6c1ab00ebecaf56bbeae9eb90ade6f51b5ceb63a53e74194c231f8439efd73b1adb63296b952a12974218e753190a532108631108020ffffeb07bca2f27ad26f25bc92f23bc8af21bc82f1fbc7af1dbc72f1bbc6af19bc62f17bc5af15bc52b60fffef54bcf6b08bc3eef8bb86ecabacee9cba16e6eb95ee40b8a6e12b7eede4b736db6b67ed88bc9ad47ad369389cae51a8c260f87b9dcd66b158b45a8d4924a05070397cc4e28f482c186c40a07e693cfffef56bdb2f6bbdaaf69bda2f67bd9af65bd92f63bd8af61bd82f5fbd7af5dbd72f5bbd6af59a54bfffbd5ef40bca6f12bbeeee4bb36eb6ba7ee88b9c6e5ab90ee2cb856dfeb79edd0b6e6da2b62ef6db516b4ba4ea729946230783d9ee57351ac362c96a1524127f41b8e5d3130a3b20a861910201f7b57bfffb572d5bb56ad59b562d57b55ad55b552d53b54ad51b542d4fb53ad4db532d4bb52ad49b522d74fffed46b4bed18b406ceab34ecbcb296c8eb1dec60b126c32b06ec04afb6bd6aefeba8ae46b7abdbad5dad3293b9caa5198c220f77b99cd56b118b35a894914a0106f3978c4d28f082b186840907e3fffbe16f84be0ef82be06f80bdfef7ebdf6f7cbdeef7abde6f78bddef76bdd6f74bdcef72bdc6f70fffef6fbd62f41bcaaf13bbf2ee5bb3aeb7ba82e89b9cae5bb912e2db85adffb7a2dd1b6eada3b632f86b5d6b64a54e74294c6320843defe73b5adc632d6ba52a5298421ce763194a54210c6321084210
open Friedland.Binary.PivotSteps
def mask := geometric 12167 12558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n98 := eval% (catRows 12167 (row 23 23 23 P) 98 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n98eq : catRows 12167 (row 23 23 23 P) 98 0 = block0n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block98n98 := eval% (catRows 12167 (row 23 23 23 P) 98 98)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block98n98eq : catRows 12167 (row 23 23 23 P) 98 98 = block98n98 := by decide +kernel
def block0n196 := block0n98 + (block98n98 <<< 1192366)
theorem block0n196eq : catRows 12167 (row 23 23 23 P) 196 0 = block0n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 0 block0n98 block98n98 block0n98eq block98n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block196n98 := eval% (catRows 12167 (row 23 23 23 P) 98 196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196n98eq : catRows 12167 (row 23 23 23 P) 98 196 = block196n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block294n98 := eval% (catRows 12167 (row 23 23 23 P) 98 294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block294n98eq : catRows 12167 (row 23 23 23 P) 98 294 = block294n98 := by decide +kernel
def block196n196 := block196n98 + (block294n98 <<< 1192366)
theorem block196n196eq : catRows 12167 (row 23 23 23 P) 196 196 = block196n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 196 block196n98 block294n98 block196n98eq block294n98eq
def block0n392 := block0n196 + (block196n196 <<< 2384732)
theorem block0n392eq : catRows 12167 (row 23 23 23 P) 392 0 = block0n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 0 block0n196 block196n196 block0n196eq block196n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block392n98 := eval% (catRows 12167 (row 23 23 23 P) 98 392)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block392n98eq : catRows 12167 (row 23 23 23 P) 98 392 = block392n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block490n98 := eval% (catRows 12167 (row 23 23 23 P) 98 490)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block490n98eq : catRows 12167 (row 23 23 23 P) 98 490 = block490n98 := by decide +kernel
def block392n196 := block392n98 + (block490n98 <<< 1192366)
theorem block392n196eq : catRows 12167 (row 23 23 23 P) 196 392 = block392n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 392 block392n98 block490n98 block392n98eq block490n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block588n98 := eval% (catRows 12167 (row 23 23 23 P) 98 588)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block588n98eq : catRows 12167 (row 23 23 23 P) 98 588 = block588n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block686n98 := eval% (catRows 12167 (row 23 23 23 P) 98 686)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block686n98eq : catRows 12167 (row 23 23 23 P) 98 686 = block686n98 := by decide +kernel
def block588n196 := block588n98 + (block686n98 <<< 1192366)
theorem block588n196eq : catRows 12167 (row 23 23 23 P) 196 588 = block588n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 588 block588n98 block686n98 block588n98eq block686n98eq
def block392n392 := block392n196 + (block588n196 <<< 2384732)
theorem block392n392eq : catRows 12167 (row 23 23 23 P) 392 392 = block392n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 392 block392n196 block588n196 block392n196eq block588n196eq
def block0n784 := block0n392 + (block392n392 <<< 4769464)
theorem block0n784eq : catRows 12167 (row 23 23 23 P) 784 0 = block0n784 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 392 0 block0n392 block392n392 block0n392eq block392n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block784n98 := eval% (catRows 12167 (row 23 23 23 P) 98 784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block784n98eq : catRows 12167 (row 23 23 23 P) 98 784 = block784n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block882n98 := eval% (catRows 12167 (row 23 23 23 P) 98 882)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block882n98eq : catRows 12167 (row 23 23 23 P) 98 882 = block882n98 := by decide +kernel
def block784n196 := block784n98 + (block882n98 <<< 1192366)
theorem block784n196eq : catRows 12167 (row 23 23 23 P) 196 784 = block784n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 784 block784n98 block882n98 block784n98eq block882n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block980n98 := eval% (catRows 12167 (row 23 23 23 P) 98 980)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block980n98eq : catRows 12167 (row 23 23 23 P) 98 980 = block980n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1078n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1078n98eq : catRows 12167 (row 23 23 23 P) 98 1078 = block1078n98 := by decide +kernel
def block980n196 := block980n98 + (block1078n98 <<< 1192366)
theorem block980n196eq : catRows 12167 (row 23 23 23 P) 196 980 = block980n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 980 block980n98 block1078n98 block980n98eq block1078n98eq
def block784n392 := block784n196 + (block980n196 <<< 2384732)
theorem block784n392eq : catRows 12167 (row 23 23 23 P) 392 784 = block784n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 784 block784n196 block980n196 block784n196eq block980n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1176n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1176)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1176n98eq : catRows 12167 (row 23 23 23 P) 98 1176 = block1176n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1274n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1274n98eq : catRows 12167 (row 23 23 23 P) 98 1274 = block1274n98 := by decide +kernel
def block1176n196 := block1176n98 + (block1274n98 <<< 1192366)
theorem block1176n196eq : catRows 12167 (row 23 23 23 P) 196 1176 = block1176n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 1176 block1176n98 block1274n98 block1176n98eq block1274n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1372n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1372)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1372n98eq : catRows 12167 (row 23 23 23 P) 98 1372 = block1372n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1470n99 := eval% (catRows 12167 (row 23 23 23 P) 99 1470)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1470n99eq : catRows 12167 (row 23 23 23 P) 99 1470 = block1470n99 := by decide +kernel
def block1372n197 := block1372n98 + (block1470n99 <<< 1192366)
theorem block1372n197eq : catRows 12167 (row 23 23 23 P) 197 1372 = block1372n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 1372 block1372n98 block1470n99 block1372n98eq block1470n99eq
def block1176n393 := block1176n196 + (block1372n197 <<< 2384732)
theorem block1176n393eq : catRows 12167 (row 23 23 23 P) 393 1176 = block1176n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 1176 block1176n196 block1372n197 block1176n196eq block1372n197eq
def block784n785 := block784n392 + (block1176n393 <<< 4769464)
theorem block784n785eq : catRows 12167 (row 23 23 23 P) 785 784 = block784n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 784 block784n392 block1176n393 block784n392eq block1176n393eq
def block0n1569 := block0n784 + (block784n785 <<< 9538928)
theorem block0n1569eq : catRows 12167 (row 23 23 23 P) 1569 0 = block0n1569 :=
  PivotSteps.join 12167 (row 23 23 23 P) 784 785 0 block0n784 block784n785 block0n784eq block784n785eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1569n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1569)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1569n98eq : catRows 12167 (row 23 23 23 P) 98 1569 = block1569n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1667n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1667)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1667n98eq : catRows 12167 (row 23 23 23 P) 98 1667 = block1667n98 := by decide +kernel
def block1569n196 := block1569n98 + (block1667n98 <<< 1192366)
theorem block1569n196eq : catRows 12167 (row 23 23 23 P) 196 1569 = block1569n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 1569 block1569n98 block1667n98 block1569n98eq block1667n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1765n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1765)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1765n98eq : catRows 12167 (row 23 23 23 P) 98 1765 = block1765n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1863n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1863)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1863n98eq : catRows 12167 (row 23 23 23 P) 98 1863 = block1863n98 := by decide +kernel
def block1765n196 := block1765n98 + (block1863n98 <<< 1192366)
theorem block1765n196eq : catRows 12167 (row 23 23 23 P) 196 1765 = block1765n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 1765 block1765n98 block1863n98 block1765n98eq block1863n98eq
def block1569n392 := block1569n196 + (block1765n196 <<< 2384732)
theorem block1569n392eq : catRows 12167 (row 23 23 23 P) 392 1569 = block1569n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 1569 block1569n196 block1765n196 block1569n196eq block1765n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1961n98 := eval% (catRows 12167 (row 23 23 23 P) 98 1961)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1961n98eq : catRows 12167 (row 23 23 23 P) 98 1961 = block1961n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2059n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2059)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2059n98eq : catRows 12167 (row 23 23 23 P) 98 2059 = block2059n98 := by decide +kernel
def block1961n196 := block1961n98 + (block2059n98 <<< 1192366)
theorem block1961n196eq : catRows 12167 (row 23 23 23 P) 196 1961 = block1961n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 1961 block1961n98 block2059n98 block1961n98eq block2059n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2157n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2157)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2157n98eq : catRows 12167 (row 23 23 23 P) 98 2157 = block2157n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2255n99 := eval% (catRows 12167 (row 23 23 23 P) 99 2255)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2255n99eq : catRows 12167 (row 23 23 23 P) 99 2255 = block2255n99 := by decide +kernel
def block2157n197 := block2157n98 + (block2255n99 <<< 1192366)
theorem block2157n197eq : catRows 12167 (row 23 23 23 P) 197 2157 = block2157n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 2157 block2157n98 block2255n99 block2157n98eq block2255n99eq
def block1961n393 := block1961n196 + (block2157n197 <<< 2384732)
theorem block1961n393eq : catRows 12167 (row 23 23 23 P) 393 1961 = block1961n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 1961 block1961n196 block2157n197 block1961n196eq block2157n197eq
def block1569n785 := block1569n392 + (block1961n393 <<< 4769464)
theorem block1569n785eq : catRows 12167 (row 23 23 23 P) 785 1569 = block1569n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 1569 block1569n392 block1961n393 block1569n392eq block1961n393eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2354n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2354)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2354n98eq : catRows 12167 (row 23 23 23 P) 98 2354 = block2354n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2452n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2452n98eq : catRows 12167 (row 23 23 23 P) 98 2452 = block2452n98 := by decide +kernel
def block2354n196 := block2354n98 + (block2452n98 <<< 1192366)
theorem block2354n196eq : catRows 12167 (row 23 23 23 P) 196 2354 = block2354n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 2354 block2354n98 block2452n98 block2354n98eq block2452n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2550n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2550)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2550n98eq : catRows 12167 (row 23 23 23 P) 98 2550 = block2550n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2648n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2648)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2648n98eq : catRows 12167 (row 23 23 23 P) 98 2648 = block2648n98 := by decide +kernel
def block2550n196 := block2550n98 + (block2648n98 <<< 1192366)
theorem block2550n196eq : catRows 12167 (row 23 23 23 P) 196 2550 = block2550n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 2550 block2550n98 block2648n98 block2550n98eq block2648n98eq
def block2354n392 := block2354n196 + (block2550n196 <<< 2384732)
theorem block2354n392eq : catRows 12167 (row 23 23 23 P) 392 2354 = block2354n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 2354 block2354n196 block2550n196 block2354n196eq block2550n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2746n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2746)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2746n98eq : catRows 12167 (row 23 23 23 P) 98 2746 = block2746n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2844n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2844)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2844n98eq : catRows 12167 (row 23 23 23 P) 98 2844 = block2844n98 := by decide +kernel
def block2746n196 := block2746n98 + (block2844n98 <<< 1192366)
theorem block2746n196eq : catRows 12167 (row 23 23 23 P) 196 2746 = block2746n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 2746 block2746n98 block2844n98 block2746n98eq block2844n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2942n98 := eval% (catRows 12167 (row 23 23 23 P) 98 2942)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2942n98eq : catRows 12167 (row 23 23 23 P) 98 2942 = block2942n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3040n99 := eval% (catRows 12167 (row 23 23 23 P) 99 3040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3040n99eq : catRows 12167 (row 23 23 23 P) 99 3040 = block3040n99 := by decide +kernel
def block2942n197 := block2942n98 + (block3040n99 <<< 1192366)
theorem block2942n197eq : catRows 12167 (row 23 23 23 P) 197 2942 = block2942n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 2942 block2942n98 block3040n99 block2942n98eq block3040n99eq
def block2746n393 := block2746n196 + (block2942n197 <<< 2384732)
theorem block2746n393eq : catRows 12167 (row 23 23 23 P) 393 2746 = block2746n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 2746 block2746n196 block2942n197 block2746n196eq block2942n197eq
def block2354n785 := block2354n392 + (block2746n393 <<< 4769464)
theorem block2354n785eq : catRows 12167 (row 23 23 23 P) 785 2354 = block2354n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 2354 block2354n392 block2746n393 block2354n392eq block2746n393eq
def block1569n1570 := block1569n785 + (block2354n785 <<< 9551095)
theorem block1569n1570eq : catRows 12167 (row 23 23 23 P) 1570 1569 = block1569n1570 :=
  PivotSteps.join 12167 (row 23 23 23 P) 785 785 1569 block1569n785 block2354n785 block1569n785eq block2354n785eq
def block0n3139 := block0n1569 + (block1569n1570 <<< 19090023)
theorem block0n3139eq : catRows 12167 (row 23 23 23 P) 3139 0 = block0n3139 :=
  PivotSteps.join 12167 (row 23 23 23 P) 1569 1570 0 block0n1569 block1569n1570 block0n1569eq block1569n1570eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3139n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3139)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3139n98eq : catRows 12167 (row 23 23 23 P) 98 3139 = block3139n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3237n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3237)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3237n98eq : catRows 12167 (row 23 23 23 P) 98 3237 = block3237n98 := by decide +kernel
def block3139n196 := block3139n98 + (block3237n98 <<< 1192366)
theorem block3139n196eq : catRows 12167 (row 23 23 23 P) 196 3139 = block3139n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 3139 block3139n98 block3237n98 block3139n98eq block3237n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3335n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3335)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3335n98eq : catRows 12167 (row 23 23 23 P) 98 3335 = block3335n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3433n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3433)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3433n98eq : catRows 12167 (row 23 23 23 P) 98 3433 = block3433n98 := by decide +kernel
def block3335n196 := block3335n98 + (block3433n98 <<< 1192366)
theorem block3335n196eq : catRows 12167 (row 23 23 23 P) 196 3335 = block3335n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 3335 block3335n98 block3433n98 block3335n98eq block3433n98eq
def block3139n392 := block3139n196 + (block3335n196 <<< 2384732)
theorem block3139n392eq : catRows 12167 (row 23 23 23 P) 392 3139 = block3139n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 3139 block3139n196 block3335n196 block3139n196eq block3335n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3531n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3531)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3531n98eq : catRows 12167 (row 23 23 23 P) 98 3531 = block3531n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3629n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3629)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3629n98eq : catRows 12167 (row 23 23 23 P) 98 3629 = block3629n98 := by decide +kernel
def block3531n196 := block3531n98 + (block3629n98 <<< 1192366)
theorem block3531n196eq : catRows 12167 (row 23 23 23 P) 196 3531 = block3531n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 3531 block3531n98 block3629n98 block3531n98eq block3629n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3727n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3727)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3727n98eq : catRows 12167 (row 23 23 23 P) 98 3727 = block3727n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3825n99 := eval% (catRows 12167 (row 23 23 23 P) 99 3825)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3825n99eq : catRows 12167 (row 23 23 23 P) 99 3825 = block3825n99 := by decide +kernel
def block3727n197 := block3727n98 + (block3825n99 <<< 1192366)
theorem block3727n197eq : catRows 12167 (row 23 23 23 P) 197 3727 = block3727n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 3727 block3727n98 block3825n99 block3727n98eq block3825n99eq
def block3531n393 := block3531n196 + (block3727n197 <<< 2384732)
theorem block3531n393eq : catRows 12167 (row 23 23 23 P) 393 3531 = block3531n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 3531 block3531n196 block3727n197 block3531n196eq block3727n197eq
def block3139n785 := block3139n392 + (block3531n393 <<< 4769464)
theorem block3139n785eq : catRows 12167 (row 23 23 23 P) 785 3139 = block3139n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 3139 block3139n392 block3531n393 block3139n392eq block3531n393eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3924n98 := eval% (catRows 12167 (row 23 23 23 P) 98 3924)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3924n98eq : catRows 12167 (row 23 23 23 P) 98 3924 = block3924n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4022n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4022)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4022n98eq : catRows 12167 (row 23 23 23 P) 98 4022 = block4022n98 := by decide +kernel
def block3924n196 := block3924n98 + (block4022n98 <<< 1192366)
theorem block3924n196eq : catRows 12167 (row 23 23 23 P) 196 3924 = block3924n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 3924 block3924n98 block4022n98 block3924n98eq block4022n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4120n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4120)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4120n98eq : catRows 12167 (row 23 23 23 P) 98 4120 = block4120n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4218n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4218n98eq : catRows 12167 (row 23 23 23 P) 98 4218 = block4218n98 := by decide +kernel
def block4120n196 := block4120n98 + (block4218n98 <<< 1192366)
theorem block4120n196eq : catRows 12167 (row 23 23 23 P) 196 4120 = block4120n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 4120 block4120n98 block4218n98 block4120n98eq block4218n98eq
def block3924n392 := block3924n196 + (block4120n196 <<< 2384732)
theorem block3924n392eq : catRows 12167 (row 23 23 23 P) 392 3924 = block3924n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 3924 block3924n196 block4120n196 block3924n196eq block4120n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4316n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4316)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4316n98eq : catRows 12167 (row 23 23 23 P) 98 4316 = block4316n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4414n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4414)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4414n98eq : catRows 12167 (row 23 23 23 P) 98 4414 = block4414n98 := by decide +kernel
def block4316n196 := block4316n98 + (block4414n98 <<< 1192366)
theorem block4316n196eq : catRows 12167 (row 23 23 23 P) 196 4316 = block4316n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 4316 block4316n98 block4414n98 block4316n98eq block4414n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4512n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4512n98eq : catRows 12167 (row 23 23 23 P) 98 4512 = block4512n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4610n99 := eval% (catRows 12167 (row 23 23 23 P) 99 4610)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4610n99eq : catRows 12167 (row 23 23 23 P) 99 4610 = block4610n99 := by decide +kernel
def block4512n197 := block4512n98 + (block4610n99 <<< 1192366)
theorem block4512n197eq : catRows 12167 (row 23 23 23 P) 197 4512 = block4512n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 4512 block4512n98 block4610n99 block4512n98eq block4610n99eq
def block4316n393 := block4316n196 + (block4512n197 <<< 2384732)
theorem block4316n393eq : catRows 12167 (row 23 23 23 P) 393 4316 = block4316n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 4316 block4316n196 block4512n197 block4316n196eq block4512n197eq
def block3924n785 := block3924n392 + (block4316n393 <<< 4769464)
theorem block3924n785eq : catRows 12167 (row 23 23 23 P) 785 3924 = block3924n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 3924 block3924n392 block4316n393 block3924n392eq block4316n393eq
def block3139n1570 := block3139n785 + (block3924n785 <<< 9551095)
theorem block3139n1570eq : catRows 12167 (row 23 23 23 P) 1570 3139 = block3139n1570 :=
  PivotSteps.join 12167 (row 23 23 23 P) 785 785 3139 block3139n785 block3924n785 block3139n785eq block3924n785eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4709n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4709)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4709n98eq : catRows 12167 (row 23 23 23 P) 98 4709 = block4709n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4807n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4807)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4807n98eq : catRows 12167 (row 23 23 23 P) 98 4807 = block4807n98 := by decide +kernel
def block4709n196 := block4709n98 + (block4807n98 <<< 1192366)
theorem block4709n196eq : catRows 12167 (row 23 23 23 P) 196 4709 = block4709n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 4709 block4709n98 block4807n98 block4709n98eq block4807n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4905n98 := eval% (catRows 12167 (row 23 23 23 P) 98 4905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4905n98eq : catRows 12167 (row 23 23 23 P) 98 4905 = block4905n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5003n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5003)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5003n98eq : catRows 12167 (row 23 23 23 P) 98 5003 = block5003n98 := by decide +kernel
def block4905n196 := block4905n98 + (block5003n98 <<< 1192366)
theorem block4905n196eq : catRows 12167 (row 23 23 23 P) 196 4905 = block4905n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 4905 block4905n98 block5003n98 block4905n98eq block5003n98eq
def block4709n392 := block4709n196 + (block4905n196 <<< 2384732)
theorem block4709n392eq : catRows 12167 (row 23 23 23 P) 392 4709 = block4709n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 4709 block4709n196 block4905n196 block4709n196eq block4905n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5101n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5101n98eq : catRows 12167 (row 23 23 23 P) 98 5101 = block5101n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5199n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5199)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5199n98eq : catRows 12167 (row 23 23 23 P) 98 5199 = block5199n98 := by decide +kernel
def block5101n196 := block5101n98 + (block5199n98 <<< 1192366)
theorem block5101n196eq : catRows 12167 (row 23 23 23 P) 196 5101 = block5101n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 5101 block5101n98 block5199n98 block5101n98eq block5199n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5297n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5297)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5297n98eq : catRows 12167 (row 23 23 23 P) 98 5297 = block5297n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5395n99 := eval% (catRows 12167 (row 23 23 23 P) 99 5395)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5395n99eq : catRows 12167 (row 23 23 23 P) 99 5395 = block5395n99 := by decide +kernel
def block5297n197 := block5297n98 + (block5395n99 <<< 1192366)
theorem block5297n197eq : catRows 12167 (row 23 23 23 P) 197 5297 = block5297n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 5297 block5297n98 block5395n99 block5297n98eq block5395n99eq
def block5101n393 := block5101n196 + (block5297n197 <<< 2384732)
theorem block5101n393eq : catRows 12167 (row 23 23 23 P) 393 5101 = block5101n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 5101 block5101n196 block5297n197 block5101n196eq block5297n197eq
def block4709n785 := block4709n392 + (block5101n393 <<< 4769464)
theorem block4709n785eq : catRows 12167 (row 23 23 23 P) 785 4709 = block4709n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 4709 block4709n392 block5101n393 block4709n392eq block5101n393eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5494n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5494)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5494n98eq : catRows 12167 (row 23 23 23 P) 98 5494 = block5494n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5592n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5592n98eq : catRows 12167 (row 23 23 23 P) 98 5592 = block5592n98 := by decide +kernel
def block5494n196 := block5494n98 + (block5592n98 <<< 1192366)
theorem block5494n196eq : catRows 12167 (row 23 23 23 P) 196 5494 = block5494n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 5494 block5494n98 block5592n98 block5494n98eq block5592n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5690n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5690)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5690n98eq : catRows 12167 (row 23 23 23 P) 98 5690 = block5690n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5788n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5788)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5788n98eq : catRows 12167 (row 23 23 23 P) 98 5788 = block5788n98 := by decide +kernel
def block5690n196 := block5690n98 + (block5788n98 <<< 1192366)
theorem block5690n196eq : catRows 12167 (row 23 23 23 P) 196 5690 = block5690n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 5690 block5690n98 block5788n98 block5690n98eq block5788n98eq
def block5494n392 := block5494n196 + (block5690n196 <<< 2384732)
theorem block5494n392eq : catRows 12167 (row 23 23 23 P) 392 5494 = block5494n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 5494 block5494n196 block5690n196 block5494n196eq block5690n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5886n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5886)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5886n98eq : catRows 12167 (row 23 23 23 P) 98 5886 = block5886n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5984n98 := eval% (catRows 12167 (row 23 23 23 P) 98 5984)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5984n98eq : catRows 12167 (row 23 23 23 P) 98 5984 = block5984n98 := by decide +kernel
def block5886n196 := block5886n98 + (block5984n98 <<< 1192366)
theorem block5886n196eq : catRows 12167 (row 23 23 23 P) 196 5886 = block5886n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 5886 block5886n98 block5984n98 block5886n98eq block5984n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6082n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6082)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6082n98eq : catRows 12167 (row 23 23 23 P) 98 6082 = block6082n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6180n99 := eval% (catRows 12167 (row 23 23 23 P) 99 6180)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6180n99eq : catRows 12167 (row 23 23 23 P) 99 6180 = block6180n99 := by decide +kernel
def block6082n197 := block6082n98 + (block6180n99 <<< 1192366)
theorem block6082n197eq : catRows 12167 (row 23 23 23 P) 197 6082 = block6082n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 6082 block6082n98 block6180n99 block6082n98eq block6180n99eq
def block5886n393 := block5886n196 + (block6082n197 <<< 2384732)
theorem block5886n393eq : catRows 12167 (row 23 23 23 P) 393 5886 = block5886n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 5886 block5886n196 block6082n197 block5886n196eq block6082n197eq
def block5494n785 := block5494n392 + (block5886n393 <<< 4769464)
theorem block5494n785eq : catRows 12167 (row 23 23 23 P) 785 5494 = block5494n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 5494 block5494n392 block5886n393 block5494n392eq block5886n393eq
def block4709n1570 := block4709n785 + (block5494n785 <<< 9551095)
theorem block4709n1570eq : catRows 12167 (row 23 23 23 P) 1570 4709 = block4709n1570 :=
  PivotSteps.join 12167 (row 23 23 23 P) 785 785 4709 block4709n785 block5494n785 block4709n785eq block5494n785eq
def block3139n3140 := block3139n1570 + (block4709n1570 <<< 19102190)
theorem block3139n3140eq : catRows 12167 (row 23 23 23 P) 3140 3139 = block3139n3140 :=
  PivotSteps.join 12167 (row 23 23 23 P) 1570 1570 3139 block3139n1570 block4709n1570 block3139n1570eq block4709n1570eq
def block0n6279 := block0n3139 + (block3139n3140 <<< 38192213)
theorem block0n6279eq : catRows 12167 (row 23 23 23 P) 6279 0 = block0n6279 :=
  PivotSteps.join 12167 (row 23 23 23 P) 3139 3140 0 block0n3139 block3139n3140 block0n3139eq block3139n3140eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6279n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6279)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6279n98eq : catRows 12167 (row 23 23 23 P) 98 6279 = block6279n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6377n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6377)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6377n98eq : catRows 12167 (row 23 23 23 P) 98 6377 = block6377n98 := by decide +kernel
def block6279n196 := block6279n98 + (block6377n98 <<< 1192366)
theorem block6279n196eq : catRows 12167 (row 23 23 23 P) 196 6279 = block6279n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 6279 block6279n98 block6377n98 block6279n98eq block6377n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6475n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6475)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6475n98eq : catRows 12167 (row 23 23 23 P) 98 6475 = block6475n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6573n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6573)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6573n98eq : catRows 12167 (row 23 23 23 P) 98 6573 = block6573n98 := by decide +kernel
def block6475n196 := block6475n98 + (block6573n98 <<< 1192366)
theorem block6475n196eq : catRows 12167 (row 23 23 23 P) 196 6475 = block6475n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 6475 block6475n98 block6573n98 block6475n98eq block6573n98eq
def block6279n392 := block6279n196 + (block6475n196 <<< 2384732)
theorem block6279n392eq : catRows 12167 (row 23 23 23 P) 392 6279 = block6279n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 6279 block6279n196 block6475n196 block6279n196eq block6475n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6671n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6671)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6671n98eq : catRows 12167 (row 23 23 23 P) 98 6671 = block6671n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6769n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6769)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6769n98eq : catRows 12167 (row 23 23 23 P) 98 6769 = block6769n98 := by decide +kernel
def block6671n196 := block6671n98 + (block6769n98 <<< 1192366)
theorem block6671n196eq : catRows 12167 (row 23 23 23 P) 196 6671 = block6671n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 6671 block6671n98 block6769n98 block6671n98eq block6769n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6867n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6867)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6867n98eq : catRows 12167 (row 23 23 23 P) 98 6867 = block6867n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6965n98 := eval% (catRows 12167 (row 23 23 23 P) 98 6965)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6965n98eq : catRows 12167 (row 23 23 23 P) 98 6965 = block6965n98 := by decide +kernel
def block6867n196 := block6867n98 + (block6965n98 <<< 1192366)
theorem block6867n196eq : catRows 12167 (row 23 23 23 P) 196 6867 = block6867n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 6867 block6867n98 block6965n98 block6867n98eq block6965n98eq
def block6671n392 := block6671n196 + (block6867n196 <<< 2384732)
theorem block6671n392eq : catRows 12167 (row 23 23 23 P) 392 6671 = block6671n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 6671 block6671n196 block6867n196 block6671n196eq block6867n196eq
def block6279n784 := block6279n392 + (block6671n392 <<< 4769464)
theorem block6279n784eq : catRows 12167 (row 23 23 23 P) 784 6279 = block6279n784 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 392 6279 block6279n392 block6671n392 block6279n392eq block6671n392eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7063n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7063)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7063n98eq : catRows 12167 (row 23 23 23 P) 98 7063 = block7063n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7161n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7161)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7161n98eq : catRows 12167 (row 23 23 23 P) 98 7161 = block7161n98 := by decide +kernel
def block7063n196 := block7063n98 + (block7161n98 <<< 1192366)
theorem block7063n196eq : catRows 12167 (row 23 23 23 P) 196 7063 = block7063n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 7063 block7063n98 block7161n98 block7063n98eq block7161n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7259n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7259)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7259n98eq : catRows 12167 (row 23 23 23 P) 98 7259 = block7259n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7357n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7357)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7357n98eq : catRows 12167 (row 23 23 23 P) 98 7357 = block7357n98 := by decide +kernel
def block7259n196 := block7259n98 + (block7357n98 <<< 1192366)
theorem block7259n196eq : catRows 12167 (row 23 23 23 P) 196 7259 = block7259n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 7259 block7259n98 block7357n98 block7259n98eq block7357n98eq
def block7063n392 := block7063n196 + (block7259n196 <<< 2384732)
theorem block7063n392eq : catRows 12167 (row 23 23 23 P) 392 7063 = block7063n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 7063 block7063n196 block7259n196 block7063n196eq block7259n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7455n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7455)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7455n98eq : catRows 12167 (row 23 23 23 P) 98 7455 = block7455n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7553n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7553)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7553n98eq : catRows 12167 (row 23 23 23 P) 98 7553 = block7553n98 := by decide +kernel
def block7455n196 := block7455n98 + (block7553n98 <<< 1192366)
theorem block7455n196eq : catRows 12167 (row 23 23 23 P) 196 7455 = block7455n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 7455 block7455n98 block7553n98 block7455n98eq block7553n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7651n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7651n98eq : catRows 12167 (row 23 23 23 P) 98 7651 = block7651n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7749n99 := eval% (catRows 12167 (row 23 23 23 P) 99 7749)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7749n99eq : catRows 12167 (row 23 23 23 P) 99 7749 = block7749n99 := by decide +kernel
def block7651n197 := block7651n98 + (block7749n99 <<< 1192366)
theorem block7651n197eq : catRows 12167 (row 23 23 23 P) 197 7651 = block7651n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 7651 block7651n98 block7749n99 block7651n98eq block7749n99eq
def block7455n393 := block7455n196 + (block7651n197 <<< 2384732)
theorem block7455n393eq : catRows 12167 (row 23 23 23 P) 393 7455 = block7455n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 7455 block7455n196 block7651n197 block7455n196eq block7651n197eq
def block7063n785 := block7063n392 + (block7455n393 <<< 4769464)
theorem block7063n785eq : catRows 12167 (row 23 23 23 P) 785 7063 = block7063n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 7063 block7063n392 block7455n393 block7063n392eq block7455n393eq
def block6279n1569 := block6279n784 + (block7063n785 <<< 9538928)
theorem block6279n1569eq : catRows 12167 (row 23 23 23 P) 1569 6279 = block6279n1569 :=
  PivotSteps.join 12167 (row 23 23 23 P) 784 785 6279 block6279n784 block7063n785 block6279n784eq block7063n785eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7848n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7848)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7848n98eq : catRows 12167 (row 23 23 23 P) 98 7848 = block7848n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7946n98 := eval% (catRows 12167 (row 23 23 23 P) 98 7946)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7946n98eq : catRows 12167 (row 23 23 23 P) 98 7946 = block7946n98 := by decide +kernel
def block7848n196 := block7848n98 + (block7946n98 <<< 1192366)
theorem block7848n196eq : catRows 12167 (row 23 23 23 P) 196 7848 = block7848n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 7848 block7848n98 block7946n98 block7848n98eq block7946n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8044n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8044)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8044n98eq : catRows 12167 (row 23 23 23 P) 98 8044 = block8044n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8142n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8142)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8142n98eq : catRows 12167 (row 23 23 23 P) 98 8142 = block8142n98 := by decide +kernel
def block8044n196 := block8044n98 + (block8142n98 <<< 1192366)
theorem block8044n196eq : catRows 12167 (row 23 23 23 P) 196 8044 = block8044n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 8044 block8044n98 block8142n98 block8044n98eq block8142n98eq
def block7848n392 := block7848n196 + (block8044n196 <<< 2384732)
theorem block7848n392eq : catRows 12167 (row 23 23 23 P) 392 7848 = block7848n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 7848 block7848n196 block8044n196 block7848n196eq block8044n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8240n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8240)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8240n98eq : catRows 12167 (row 23 23 23 P) 98 8240 = block8240n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8338n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8338n98eq : catRows 12167 (row 23 23 23 P) 98 8338 = block8338n98 := by decide +kernel
def block8240n196 := block8240n98 + (block8338n98 <<< 1192366)
theorem block8240n196eq : catRows 12167 (row 23 23 23 P) 196 8240 = block8240n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 8240 block8240n98 block8338n98 block8240n98eq block8338n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8436n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8436)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8436n98eq : catRows 12167 (row 23 23 23 P) 98 8436 = block8436n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8534n99 := eval% (catRows 12167 (row 23 23 23 P) 99 8534)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8534n99eq : catRows 12167 (row 23 23 23 P) 99 8534 = block8534n99 := by decide +kernel
def block8436n197 := block8436n98 + (block8534n99 <<< 1192366)
theorem block8436n197eq : catRows 12167 (row 23 23 23 P) 197 8436 = block8436n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 8436 block8436n98 block8534n99 block8436n98eq block8534n99eq
def block8240n393 := block8240n196 + (block8436n197 <<< 2384732)
theorem block8240n393eq : catRows 12167 (row 23 23 23 P) 393 8240 = block8240n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 8240 block8240n196 block8436n197 block8240n196eq block8436n197eq
def block7848n785 := block7848n392 + (block8240n393 <<< 4769464)
theorem block7848n785eq : catRows 12167 (row 23 23 23 P) 785 7848 = block7848n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 7848 block7848n392 block8240n393 block7848n392eq block8240n393eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8633n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8633)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8633n98eq : catRows 12167 (row 23 23 23 P) 98 8633 = block8633n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8731n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8731)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8731n98eq : catRows 12167 (row 23 23 23 P) 98 8731 = block8731n98 := by decide +kernel
def block8633n196 := block8633n98 + (block8731n98 <<< 1192366)
theorem block8633n196eq : catRows 12167 (row 23 23 23 P) 196 8633 = block8633n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 8633 block8633n98 block8731n98 block8633n98eq block8731n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8829n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8829n98eq : catRows 12167 (row 23 23 23 P) 98 8829 = block8829n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8927n98 := eval% (catRows 12167 (row 23 23 23 P) 98 8927)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8927n98eq : catRows 12167 (row 23 23 23 P) 98 8927 = block8927n98 := by decide +kernel
def block8829n196 := block8829n98 + (block8927n98 <<< 1192366)
theorem block8829n196eq : catRows 12167 (row 23 23 23 P) 196 8829 = block8829n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 8829 block8829n98 block8927n98 block8829n98eq block8927n98eq
def block8633n392 := block8633n196 + (block8829n196 <<< 2384732)
theorem block8633n392eq : catRows 12167 (row 23 23 23 P) 392 8633 = block8633n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 8633 block8633n196 block8829n196 block8633n196eq block8829n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9025n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9025)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9025n98eq : catRows 12167 (row 23 23 23 P) 98 9025 = block9025n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9123n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9123n98eq : catRows 12167 (row 23 23 23 P) 98 9123 = block9123n98 := by decide +kernel
def block9025n196 := block9025n98 + (block9123n98 <<< 1192366)
theorem block9025n196eq : catRows 12167 (row 23 23 23 P) 196 9025 = block9025n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 9025 block9025n98 block9123n98 block9025n98eq block9123n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9221n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9221)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9221n98eq : catRows 12167 (row 23 23 23 P) 98 9221 = block9221n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9319n99 := eval% (catRows 12167 (row 23 23 23 P) 99 9319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9319n99eq : catRows 12167 (row 23 23 23 P) 99 9319 = block9319n99 := by decide +kernel
def block9221n197 := block9221n98 + (block9319n99 <<< 1192366)
theorem block9221n197eq : catRows 12167 (row 23 23 23 P) 197 9221 = block9221n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 9221 block9221n98 block9319n99 block9221n98eq block9319n99eq
def block9025n393 := block9025n196 + (block9221n197 <<< 2384732)
theorem block9025n393eq : catRows 12167 (row 23 23 23 P) 393 9025 = block9025n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 9025 block9025n196 block9221n197 block9025n196eq block9221n197eq
def block8633n785 := block8633n392 + (block9025n393 <<< 4769464)
theorem block8633n785eq : catRows 12167 (row 23 23 23 P) 785 8633 = block8633n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 8633 block8633n392 block9025n393 block8633n392eq block9025n393eq
def block7848n1570 := block7848n785 + (block8633n785 <<< 9551095)
theorem block7848n1570eq : catRows 12167 (row 23 23 23 P) 1570 7848 = block7848n1570 :=
  PivotSteps.join 12167 (row 23 23 23 P) 785 785 7848 block7848n785 block8633n785 block7848n785eq block8633n785eq
def block6279n3139 := block6279n1569 + (block7848n1570 <<< 19090023)
theorem block6279n3139eq : catRows 12167 (row 23 23 23 P) 3139 6279 = block6279n3139 :=
  PivotSteps.join 12167 (row 23 23 23 P) 1569 1570 6279 block6279n1569 block7848n1570 block6279n1569eq block7848n1570eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9418n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9418n98eq : catRows 12167 (row 23 23 23 P) 98 9418 = block9418n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9516n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9516)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9516n98eq : catRows 12167 (row 23 23 23 P) 98 9516 = block9516n98 := by decide +kernel
def block9418n196 := block9418n98 + (block9516n98 <<< 1192366)
theorem block9418n196eq : catRows 12167 (row 23 23 23 P) 196 9418 = block9418n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 9418 block9418n98 block9516n98 block9418n98eq block9516n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9614n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9614)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9614n98eq : catRows 12167 (row 23 23 23 P) 98 9614 = block9614n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9712n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9712)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9712n98eq : catRows 12167 (row 23 23 23 P) 98 9712 = block9712n98 := by decide +kernel
def block9614n196 := block9614n98 + (block9712n98 <<< 1192366)
theorem block9614n196eq : catRows 12167 (row 23 23 23 P) 196 9614 = block9614n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 9614 block9614n98 block9712n98 block9614n98eq block9712n98eq
def block9418n392 := block9418n196 + (block9614n196 <<< 2384732)
theorem block9418n392eq : catRows 12167 (row 23 23 23 P) 392 9418 = block9418n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 9418 block9418n196 block9614n196 block9418n196eq block9614n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9810n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9810)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9810n98eq : catRows 12167 (row 23 23 23 P) 98 9810 = block9810n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9908n98 := eval% (catRows 12167 (row 23 23 23 P) 98 9908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9908n98eq : catRows 12167 (row 23 23 23 P) 98 9908 = block9908n98 := by decide +kernel
def block9810n196 := block9810n98 + (block9908n98 <<< 1192366)
theorem block9810n196eq : catRows 12167 (row 23 23 23 P) 196 9810 = block9810n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 9810 block9810n98 block9908n98 block9810n98eq block9908n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10006n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10006)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10006n98eq : catRows 12167 (row 23 23 23 P) 98 10006 = block10006n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10104n99 := eval% (catRows 12167 (row 23 23 23 P) 99 10104)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10104n99eq : catRows 12167 (row 23 23 23 P) 99 10104 = block10104n99 := by decide +kernel
def block10006n197 := block10006n98 + (block10104n99 <<< 1192366)
theorem block10006n197eq : catRows 12167 (row 23 23 23 P) 197 10006 = block10006n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 10006 block10006n98 block10104n99 block10006n98eq block10104n99eq
def block9810n393 := block9810n196 + (block10006n197 <<< 2384732)
theorem block9810n393eq : catRows 12167 (row 23 23 23 P) 393 9810 = block9810n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 9810 block9810n196 block10006n197 block9810n196eq block10006n197eq
def block9418n785 := block9418n392 + (block9810n393 <<< 4769464)
theorem block9418n785eq : catRows 12167 (row 23 23 23 P) 785 9418 = block9418n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 9418 block9418n392 block9810n393 block9418n392eq block9810n393eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10203n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10203)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10203n98eq : catRows 12167 (row 23 23 23 P) 98 10203 = block10203n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10301n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10301)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10301n98eq : catRows 12167 (row 23 23 23 P) 98 10301 = block10301n98 := by decide +kernel
def block10203n196 := block10203n98 + (block10301n98 <<< 1192366)
theorem block10203n196eq : catRows 12167 (row 23 23 23 P) 196 10203 = block10203n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 10203 block10203n98 block10301n98 block10203n98eq block10301n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10399n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10399)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10399n98eq : catRows 12167 (row 23 23 23 P) 98 10399 = block10399n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10497n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10497)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10497n98eq : catRows 12167 (row 23 23 23 P) 98 10497 = block10497n98 := by decide +kernel
def block10399n196 := block10399n98 + (block10497n98 <<< 1192366)
theorem block10399n196eq : catRows 12167 (row 23 23 23 P) 196 10399 = block10399n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 10399 block10399n98 block10497n98 block10399n98eq block10497n98eq
def block10203n392 := block10203n196 + (block10399n196 <<< 2384732)
theorem block10203n392eq : catRows 12167 (row 23 23 23 P) 392 10203 = block10203n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 10203 block10203n196 block10399n196 block10203n196eq block10399n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10595n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10595)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10595n98eq : catRows 12167 (row 23 23 23 P) 98 10595 = block10595n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10693n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10693)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10693n98eq : catRows 12167 (row 23 23 23 P) 98 10693 = block10693n98 := by decide +kernel
def block10595n196 := block10595n98 + (block10693n98 <<< 1192366)
theorem block10595n196eq : catRows 12167 (row 23 23 23 P) 196 10595 = block10595n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 10595 block10595n98 block10693n98 block10595n98eq block10693n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10791n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10791)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10791n98eq : catRows 12167 (row 23 23 23 P) 98 10791 = block10791n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10889n99 := eval% (catRows 12167 (row 23 23 23 P) 99 10889)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10889n99eq : catRows 12167 (row 23 23 23 P) 99 10889 = block10889n99 := by decide +kernel
def block10791n197 := block10791n98 + (block10889n99 <<< 1192366)
theorem block10791n197eq : catRows 12167 (row 23 23 23 P) 197 10791 = block10791n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 10791 block10791n98 block10889n99 block10791n98eq block10889n99eq
def block10595n393 := block10595n196 + (block10791n197 <<< 2384732)
theorem block10595n393eq : catRows 12167 (row 23 23 23 P) 393 10595 = block10595n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 10595 block10595n196 block10791n197 block10595n196eq block10791n197eq
def block10203n785 := block10203n392 + (block10595n393 <<< 4769464)
theorem block10203n785eq : catRows 12167 (row 23 23 23 P) 785 10203 = block10203n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 10203 block10203n392 block10595n393 block10203n392eq block10595n393eq
def block9418n1570 := block9418n785 + (block10203n785 <<< 9551095)
theorem block9418n1570eq : catRows 12167 (row 23 23 23 P) 1570 9418 = block9418n1570 :=
  PivotSteps.join 12167 (row 23 23 23 P) 785 785 9418 block9418n785 block10203n785 block9418n785eq block10203n785eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10988n98 := eval% (catRows 12167 (row 23 23 23 P) 98 10988)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10988n98eq : catRows 12167 (row 23 23 23 P) 98 10988 = block10988n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11086n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11086)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11086n98eq : catRows 12167 (row 23 23 23 P) 98 11086 = block11086n98 := by decide +kernel
def block10988n196 := block10988n98 + (block11086n98 <<< 1192366)
theorem block10988n196eq : catRows 12167 (row 23 23 23 P) 196 10988 = block10988n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 10988 block10988n98 block11086n98 block10988n98eq block11086n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11184n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11184)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11184n98eq : catRows 12167 (row 23 23 23 P) 98 11184 = block11184n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11282n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11282)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11282n98eq : catRows 12167 (row 23 23 23 P) 98 11282 = block11282n98 := by decide +kernel
def block11184n196 := block11184n98 + (block11282n98 <<< 1192366)
theorem block11184n196eq : catRows 12167 (row 23 23 23 P) 196 11184 = block11184n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 11184 block11184n98 block11282n98 block11184n98eq block11282n98eq
def block10988n392 := block10988n196 + (block11184n196 <<< 2384732)
theorem block10988n392eq : catRows 12167 (row 23 23 23 P) 392 10988 = block10988n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 10988 block10988n196 block11184n196 block10988n196eq block11184n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11380n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11380)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11380n98eq : catRows 12167 (row 23 23 23 P) 98 11380 = block11380n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11478n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11478)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11478n98eq : catRows 12167 (row 23 23 23 P) 98 11478 = block11478n98 := by decide +kernel
def block11380n196 := block11380n98 + (block11478n98 <<< 1192366)
theorem block11380n196eq : catRows 12167 (row 23 23 23 P) 196 11380 = block11380n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 11380 block11380n98 block11478n98 block11380n98eq block11478n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11576n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11576)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11576n98eq : catRows 12167 (row 23 23 23 P) 98 11576 = block11576n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11674n99 := eval% (catRows 12167 (row 23 23 23 P) 99 11674)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11674n99eq : catRows 12167 (row 23 23 23 P) 99 11674 = block11674n99 := by decide +kernel
def block11576n197 := block11576n98 + (block11674n99 <<< 1192366)
theorem block11576n197eq : catRows 12167 (row 23 23 23 P) 197 11576 = block11576n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 11576 block11576n98 block11674n99 block11576n98eq block11674n99eq
def block11380n393 := block11380n196 + (block11576n197 <<< 2384732)
theorem block11380n393eq : catRows 12167 (row 23 23 23 P) 393 11380 = block11380n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 11380 block11380n196 block11576n197 block11380n196eq block11576n197eq
def block10988n785 := block10988n392 + (block11380n393 <<< 4769464)
theorem block10988n785eq : catRows 12167 (row 23 23 23 P) 785 10988 = block10988n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 10988 block10988n392 block11380n393 block10988n392eq block11380n393eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11773n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11773)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11773n98eq : catRows 12167 (row 23 23 23 P) 98 11773 = block11773n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11871n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11871)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11871n98eq : catRows 12167 (row 23 23 23 P) 98 11871 = block11871n98 := by decide +kernel
def block11773n196 := block11773n98 + (block11871n98 <<< 1192366)
theorem block11773n196eq : catRows 12167 (row 23 23 23 P) 196 11773 = block11773n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 11773 block11773n98 block11871n98 block11773n98eq block11871n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11969n98 := eval% (catRows 12167 (row 23 23 23 P) 98 11969)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11969n98eq : catRows 12167 (row 23 23 23 P) 98 11969 = block11969n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12067n98 := eval% (catRows 12167 (row 23 23 23 P) 98 12067)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12067n98eq : catRows 12167 (row 23 23 23 P) 98 12067 = block12067n98 := by decide +kernel
def block11969n196 := block11969n98 + (block12067n98 <<< 1192366)
theorem block11969n196eq : catRows 12167 (row 23 23 23 P) 196 11969 = block11969n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 11969 block11969n98 block12067n98 block11969n98eq block12067n98eq
def block11773n392 := block11773n196 + (block11969n196 <<< 2384732)
theorem block11773n392eq : catRows 12167 (row 23 23 23 P) 392 11773 = block11773n392 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 196 11773 block11773n196 block11969n196 block11773n196eq block11969n196eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12165n98 := eval% (catRows 12167 (row 23 23 23 P) 98 12165)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12165n98eq : catRows 12167 (row 23 23 23 P) 98 12165 = block12165n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12263n98 := eval% (catRows 12167 (row 23 23 23 P) 98 12263)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12263n98eq : catRows 12167 (row 23 23 23 P) 98 12263 = block12263n98 := by decide +kernel
def block12165n196 := block12165n98 + (block12263n98 <<< 1192366)
theorem block12165n196eq : catRows 12167 (row 23 23 23 P) 196 12165 = block12165n196 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 98 12165 block12165n98 block12263n98 block12165n98eq block12263n98eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12361n98 := eval% (catRows 12167 (row 23 23 23 P) 98 12361)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12361n98eq : catRows 12167 (row 23 23 23 P) 98 12361 = block12361n98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12459n99 := eval% (catRows 12167 (row 23 23 23 P) 99 12459)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12459n99eq : catRows 12167 (row 23 23 23 P) 99 12459 = block12459n99 := by decide +kernel
def block12361n197 := block12361n98 + (block12459n99 <<< 1192366)
theorem block12361n197eq : catRows 12167 (row 23 23 23 P) 197 12361 = block12361n197 :=
  PivotSteps.join 12167 (row 23 23 23 P) 98 99 12361 block12361n98 block12459n99 block12361n98eq block12459n99eq
def block12165n393 := block12165n196 + (block12361n197 <<< 2384732)
theorem block12165n393eq : catRows 12167 (row 23 23 23 P) 393 12165 = block12165n393 :=
  PivotSteps.join 12167 (row 23 23 23 P) 196 197 12165 block12165n196 block12361n197 block12165n196eq block12361n197eq
def block11773n785 := block11773n392 + (block12165n393 <<< 4769464)
theorem block11773n785eq : catRows 12167 (row 23 23 23 P) 785 11773 = block11773n785 :=
  PivotSteps.join 12167 (row 23 23 23 P) 392 393 11773 block11773n392 block12165n393 block11773n392eq block12165n393eq
def block10988n1570 := block10988n785 + (block11773n785 <<< 9551095)
theorem block10988n1570eq : catRows 12167 (row 23 23 23 P) 1570 10988 = block10988n1570 :=
  PivotSteps.join 12167 (row 23 23 23 P) 785 785 10988 block10988n785 block11773n785 block10988n785eq block11773n785eq
def block9418n3140 := block9418n1570 + (block10988n1570 <<< 19102190)
theorem block9418n3140eq : catRows 12167 (row 23 23 23 P) 3140 9418 = block9418n3140 :=
  PivotSteps.join 12167 (row 23 23 23 P) 1570 1570 9418 block9418n1570 block10988n1570 block9418n1570eq block10988n1570eq
def block6279n6279 := block6279n3139 + (block9418n3140 <<< 38192213)
theorem block6279n6279eq : catRows 12167 (row 23 23 23 P) 6279 6279 = block6279n6279 :=
  PivotSteps.join 12167 (row 23 23 23 P) 3139 3140 6279 block6279n3139 block9418n3140 block6279n3139eq block9418n3140eq
def block0n12558 := block0n6279 + (block6279n6279 <<< 76396593)
theorem block0n12558eq : catRows 12167 (row 23 23 23 P) 12558 0 = block0n12558 :=
  PivotSteps.join 12167 (row 23 23 23 P) 6279 6279 0 block0n6279 block6279n6279 block0n6279eq block6279n6279eq
def initialWord := block0n12558
theorem initialEq : catRows 12167 (row 23 23 23 P) 12558 0 = initialWord := block0n12558eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 12167 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 12167 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 12167 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 12167 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 12167 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 12167 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 12167 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 12167 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 12167 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 12167 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 12167 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 12167 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 12167 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 12167 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 12167 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 12167 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 12167 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 12167 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 12167 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 12167 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 12167 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 12167 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 12167 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 12167 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 12167 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 12167 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 12167 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 12167 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 12167 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 12167 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 12167 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 12167 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 12167 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 12167 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 12167 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 12167 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 12167 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 12167 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 12167 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 12167 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 12167 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 12167 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 12167 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 12167 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 12167 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 12167 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 12167 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 12167 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 12167 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 12167 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 12167 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 12167 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 12167 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 12167 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 12167 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 12167 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 12167 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 12167 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 12167 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 12167 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 12167 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 12167 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 12167 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 12167 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 12167 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 12167 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 12167 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 12167 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 12167 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 12167 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 12167 mask 10 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 12167 mask 10 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 12167 mask 10 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 12167 mask 10 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 12167 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 12167 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 12167 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 12167 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 12167 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 12167 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 12167 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 12167 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 12167 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 12167 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 12167 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 12167 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 12167 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 12167 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 12167 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 12167 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 12167 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 12167 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 12167 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 12167 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 12167 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 12167 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 12167 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 12167 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 12167 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 12167 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 12167 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 12167 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 12167 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 12167 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 12167 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 12167 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 12167 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 12167 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 12167 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 12167 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 12167 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 12167 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 12167 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 12167 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 12167 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 12167 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 12167 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 12167 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 12167 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 12167 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 12167 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 12167 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 12167 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 12167 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 12167 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 12167 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 12167 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 12167 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 12167 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 12167 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 12167 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 12167 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 12167 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 12167 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 12167 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 12167 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 12167 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 12167 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 12167 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 12167 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 12167 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 12167 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 12167 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 12167 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 12167 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 12167 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 12167 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 12167 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 12167 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 12167 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 12167 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 12167 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 12167 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 12167 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 12167 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 12167 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 12167 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 12167 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 12167 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 12167 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 12167 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 12167 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 12167 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 12167 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 12167 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 12167 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 12167 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 12167 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 12167 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 12167 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 12167 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 12167 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 12167 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 12167 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 12167 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 12167 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 12167 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 12167 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 12167 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 12167 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 12167 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 12167 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 12167 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 12167 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 12167 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 12167 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 12167 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 12167 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 12167 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 12167 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 12167 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 12167 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 12167 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 12167 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 12167 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 12167 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 12167 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 12167 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 12167 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 12167 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 12167 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 12167 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 12167 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 12167 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 12167 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 12167 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 12167 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 12167 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 12167 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 12167 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 12167 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 12167 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 12167 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 12167 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 12167 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 12167 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 12167 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 12167 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 12167 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 12167 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 12167 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 12167 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 12167 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 12167 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 12167 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 12167 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 12167 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 12167 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 12167 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 12167 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 12167 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 12167 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 12167 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 12167 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 12167 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 12167 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 12167 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 12167 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 12167 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 12167 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 12167 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 12167 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 12167 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 12167 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 12167 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 12167 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 12167 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 12167 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 12167 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 12167 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 12167 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 12167 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 12167 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 12167 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 12167 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 12167 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 12167 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 12167 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 12167 mask 12 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 12167 mask 12 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 12167 mask 12 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 12167 mask 12 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 12167 mask 12 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 12167 mask 12 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 12167 mask 12 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 12167 mask 12 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 12167 mask 12 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 12167 mask 12 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 12167 mask 12 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 12167 mask 12 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 12167 mask 12 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 12167 mask 12 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 12167 mask 12 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 12167 mask 12 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 12167 mask 12 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 12167 mask 12 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 12167 mask 12 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 12167 mask 12 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 12167 mask 12 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 12167 mask 12 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 12167 mask 12 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 12167 mask 12 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 12167 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 12167 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 12167 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 12167 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 12167 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 12167 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 12167 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 12167 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 12167 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 12167 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 12167 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 12167 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 12167 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 12167 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 12167 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 12167 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 12167 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 12167 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 12167 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 12167 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 12167 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 12167 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 12167 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 12167 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 12167 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 12167 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 12167 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 12167 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 12167 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 12167 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 12167 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 12167 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 12167 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 12167 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 12167 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 12167 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 12167 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 12167 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 12167 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 12167 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 12167 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 12167 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 12167 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 12167 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 12167 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 12167 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 12167 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 12167 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 12167 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 12167 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 12167 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 12167 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 12167 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 12167 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 12167 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 12167 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 12167 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 12167 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 12167 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 12167 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 12167 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 12167 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 12167 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 12167 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 12167 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 12167 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 12167 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 12167 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 12167 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 12167 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 12167 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 12167 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 12167 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 12167 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 12167 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 12167 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 12167 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 12167 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 12167 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 12167 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 12167 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 12167 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 12167 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 12167 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 12167 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 12167 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 12167 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 12167 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 12167 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 12167 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 12167 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 12167 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 12167 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 12167 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 12167 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 12167 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 12167 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 12167 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 12167 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 12167 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 12167 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 12167 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 12167 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 12167 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 12167 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 12167 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 12167 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 12167 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 12167 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 12167 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 12167 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 12167 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 12167 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 12167 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 12167 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 12167 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 12167 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 12167 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 12167 mask 13 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 12167 mask 13 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 12167 mask 13 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 12167 mask 13 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 12167 mask 13 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 12167 mask 13 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 12167 mask 13 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 12167 mask 13 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 12167 mask 13 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 12167 mask 13 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 12167 mask 13 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 12167 mask 13 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 12167 mask 13 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 12167 mask 13 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 12167 mask 13 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 12167 mask 13 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 12167 mask 13 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 12167 mask 13 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 12167 mask 13 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 12167 mask 13 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 12167 mask 13 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 12167 mask 13 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 12167 mask 13 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 12167 mask 13 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 12167 mask 13 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 12167 mask 13 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 12167 mask 13 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 12167 mask 13 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 12167 mask 13 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 12167 mask 13 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 12167 mask 13 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 12167 mask 13 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 12167 mask 13 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 12167 mask 13 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 12167 mask 13 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 12167 mask 13 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 12167 mask 13 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 12167 mask 13 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 12167 mask 13 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 12167 mask 13 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 12167 mask 13 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 12167 mask 13 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 12167 mask 13 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 12167 mask 13 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 12167 mask 13 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 12167 mask 13 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 12167 mask 13 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 12167 mask 13 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 12167 mask 13 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 12167 mask 13 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 12167 mask 13 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 12167 mask 13 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 12167 mask 13 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 12167 mask 13 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 12167 mask 13 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 12167 mask 13 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 12167 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 12167 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 12167 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 12167 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 12167 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 12167 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 12167 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 12167 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 12167 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 12167 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 12167 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 12167 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 12167 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 12167 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 12167 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 12167 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 12167 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 12167 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 12167 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 12167 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 12167 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 12167 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 12167 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 12167 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 12167 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 12167 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 12167 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 12167 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 12167 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 12167 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 12167 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 12167 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 12167 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 12167 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 12167 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 12167 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 12167 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 12167 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 12167 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 12167 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 12167 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 12167 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 12167 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 12167 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 12167 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 12167 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 12167 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 12167 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 12167 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 12167 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 12167 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 12167 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 12167 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 12167 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 12167 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 12167 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 12167 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 12167 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 12167 mask 14 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 12167 mask 14 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 12167 mask 14 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 12167 mask 14 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 12167 mask 14 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 12167 mask 14 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 12167 mask 14 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 12167 mask 14 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 12167 mask 14 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 12167 mask 14 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 12167 mask 14 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 12167 mask 14 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 12167 mask 14 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 12167 mask 14 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 12167 mask 14 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 12167 mask 14 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 12167 mask 14 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 12167 mask 14 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 12167 mask 14 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 12167 mask 14 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 12167 mask 14 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 12167 mask 14 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 12167 mask 14 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 12167 mask 14 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 12167 mask 14 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 12167 mask 14 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 12167 mask 14 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 12167 mask 14 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 12167 mask 14 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 12167 mask 14 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 12167 mask 14 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 12167 mask 14 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 12167 mask 14 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 12167 mask 14 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 12167 mask 14 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 12167 mask 14 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 12167 mask 14 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 12167 mask 14 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 12167 mask 14 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 12167 mask 14 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 12167 mask 14 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 12167 mask 14 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 12167 mask 14 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 12167 mask 14 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 12167 mask 14 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 12167 mask 14 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 12167 mask 14 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 12167 mask 14 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 12167 mask 14 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 12167 mask 14 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 12167 mask 14 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 12167 mask 14 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 12167 mask 14 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 12167 mask 14 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 12167 mask 14 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 12167 mask 14 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 12167 mask 14 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 12167 mask 14 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 12167 mask 14 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 12167 mask 14 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 12167 mask 14 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 12167 mask 14 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 12167 mask 14 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 12167 mask 14 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 12167 mask 14 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 12167 mask 14 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 12167 mask 14 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 12167 mask 14 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 12167 mask 14 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 12167 mask 14 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 12167 mask 14 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 12167 mask 14 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 12167 mask 14 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 12167 mask 14 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 12167 mask 14 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 12167 mask 14 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 12167 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 12167 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 12167 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 12167 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 12167 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 12167 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 12167 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 12167 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 12167 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 12167 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 12167 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 12167 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 12167 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 12167 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 12167 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 12167 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 12167 mask 15 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 12167 mask 15 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 12167 mask 15 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 12167 mask 15 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 12167 mask 15 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 12167 mask 15 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 12167 mask 15 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 12167 mask 15 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 12167 mask 15 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 12167 mask 15 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 12167 mask 15 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 12167 mask 15 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 12167 mask 15 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 12167 mask 15 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 12167 mask 15 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 12167 mask 15 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 12167 mask 15 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 12167 mask 15 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 12167 mask 15 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 12167 mask 15 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 12167 mask 15 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 12167 mask 15 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 12167 mask 15 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 12167 mask 15 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 12167 mask 15 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 12167 mask 15 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 12167 mask 15 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 12167 mask 15 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 12167 mask 15 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 12167 mask 15 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 12167 mask 15 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 12167 mask 15 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 12167 mask 15 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 12167 mask 15 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 12167 mask 15 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 12167 mask 15 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 12167 mask 15 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 12167 mask 15 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 12167 mask 15 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 12167 mask 15 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 12167 mask 15 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 12167 mask 15 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 12167 mask 15 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 12167 mask 15 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 12167 mask 15 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 12167 mask 15 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 12167 mask 15 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 12167 mask 15 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 12167 mask 15 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 12167 mask 15 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 12167 mask 15 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 12167 mask 15 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 12167 mask 15 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 12167 mask 15 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 12167 mask 15 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 12167 mask 15 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 12167 mask 15 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 12167 mask 15 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 12167 mask 15 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 12167 mask 15 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 12167 mask 15 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 12167 mask 15 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 12167 mask 15 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 12167 mask 15 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 12167 mask 15 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 12167 mask 15 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 12167 mask 15 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 12167 mask 15 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 12167 mask 15 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 12167 mask 15 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 12167 mask 15 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 12167 mask 15 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 12167 mask 15 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 12167 mask 15 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 12167 mask 16 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 12167 mask 16 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 12167 mask 16 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 12167 mask 16 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 12167 mask 16 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 12167 mask 16 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 12167 mask 16 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 12167 mask 16 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 12167 mask 16 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 12167 mask 16 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 12167 mask 16 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 12167 mask 16 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 12167 mask 16 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 12167 mask 16 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 12167 mask 16 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 12167 mask 16 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 12167 mask 16 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 12167 mask 16 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 12167 mask 16 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 12167 mask 16 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 12167 mask 16 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 12167 mask 16 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 12167 mask 16 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 12167 mask 16 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 12167 mask 16 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 12167 mask 16 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 12167 mask 16 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 12167 mask 16 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 12167 mask 16 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 12167 mask 16 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 12167 mask 16 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 12167 mask 16 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 12167 mask 16 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 12167 mask 16 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 12167 mask 16 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 12167 mask 16 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 12167 mask 16 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 12167 mask 16 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 12167 mask 16 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 12167 mask 16 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 12167 mask 16 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 12167 mask 16 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 12167 mask 16 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 12167 mask 16 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 12167 mask 16 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 12167 mask 16 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 12167 mask 16 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 12167 mask 16 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 12167 mask 16 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 12167 mask 16 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 12167 mask 16 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 12167 mask 16 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 12167 mask 16 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 12167 mask 16 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 12167 mask 16 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 12167 mask 16 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 12167 mask 16 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 12167 mask 16 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 12167 mask 16 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 12167 mask 16 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 12167 mask 16 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 12167 mask 16 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 12167 mask 17 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 12167 mask 17 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 12167 mask 17 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 12167 mask 17 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 12167 mask 17 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 12167 mask 17 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 12167 mask 17 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 12167 mask 17 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 12167 mask 17 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 12167 mask 17 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 12167 mask 17 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 12167 mask 17 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 12167 mask 17 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 12167 mask 17 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 12167 mask 17 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 12167 mask 17 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 12167 mask 17 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 12167 mask 17 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 12167 mask 17 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 12167 mask 17 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 12167 mask 17 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 12167 mask 17 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 12167 mask 17 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 12167 mask 17 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 12167 mask 17 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 12167 mask 17 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 12167 mask 17 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 12167 mask 17 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 12167 mask 17 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 12167 mask 17 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 12167 mask 17 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 12167 mask 17 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 12167 mask 17 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 12167 mask 17 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 12167 mask 17 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 12167 mask 17 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 12167 mask 17 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 12167 mask 17 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 12167 mask 17 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 12167 mask 17 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 12167 mask 17 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 12167 mask 17 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 12167 mask 17 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 12167 mask 17 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 12167 mask 17 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 12167 mask 17 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 12167 mask 17 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 12167 mask 17 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 12167 mask 17 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 12167 mask 17 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 12167 mask 18 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 12167 mask 18 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 12167 mask 18 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 12167 mask 18 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 12167 mask 18 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 12167 mask 18 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 12167 mask 18 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 12167 mask 18 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 12167 mask 18 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 12167 mask 18 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 12167 mask 18 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 12167 mask 18 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 12167 mask 18 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 12167 mask 18 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 12167 mask 18 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 12167 mask 18 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 12167 mask 18 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 12167 mask 18 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 12167 mask 18 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 12167 mask 18 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 12167 mask 18 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 12167 mask 18 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 12167 mask 18 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 12167 mask 18 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 12167 mask 18 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 12167 mask 18 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 12167 mask 18 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 12167 mask 18 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 12167 mask 18 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 12167 mask 18 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 12167 mask 18 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 12167 mask 18 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 12167 mask 18 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 12167 mask 18 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 12167 mask 18 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 12167 mask 18 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 12167 mask 18 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 12167 mask 18 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 12167 mask 18 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 12167 mask 18 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 12167 mask 18 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 12167 mask 18 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 12167 mask 18 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 12167 mask 18 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 12167 mask 19 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 12167 mask 19 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 12167 mask 19 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 12167 mask 19 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 12167 mask 19 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 12167 mask 19 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 12167 mask 19 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 12167 mask 19 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 12167 mask 19 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 12167 mask 19 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 12167 mask 19 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 12167 mask 19 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 12167 mask 19 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 12167 mask 19 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 12167 mask 19 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 12167 mask 19 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 12167 mask 19 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 12167 mask 19 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 12167 mask 19 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 12167 mask 19 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 12167 mask 19 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 12167 mask 19 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 12167 mask 19 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 12167 mask 19 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 12167 mask 19 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 12167 mask 19 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 12167 mask 19 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 12167 mask 19 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 12167 mask 19 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 12167 mask 19 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 12167 mask 19 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 12167 mask 19 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 12167 mask 19 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 12167 mask 19 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 12167 mask 19 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 12167 mask 19 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 12167 mask 19 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 12167 mask 19 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 12167 mask 20 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 12167 mask 20 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 12167 mask 20 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 12167 mask 20 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 12167 mask 20 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 12167 mask 20 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 12167 mask 20 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 12167 mask 20 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 12167 mask 20 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 12167 mask 20 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 12167 mask 20 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 12167 mask 20 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 12167 mask 20 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 12167 mask 20 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 12167 mask 20 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 12167 mask 20 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 12167 mask 20 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 12167 mask 20 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 12167 mask 20 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 12167 mask 20 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 12167 mask 20 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 12167 mask 20 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 12167 mask 20 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 12167 mask 20 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 12167 mask 20 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 12167 mask 20 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 12167 mask 20 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 12167 mask 20 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 12167 mask 20 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 12167 mask 20 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 12167 mask 20 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 12167 mask 20 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 12167 mask 21 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 12167 mask 21 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 12167 mask 21 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 12167 mask 21 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 12167 mask 21 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 12167 mask 21 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 12167 mask 21 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 12167 mask 21 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 12167 mask 21 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 12167 mask 21 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 12167 mask 21 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 12167 mask 21 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 12167 mask 21 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 12167 mask 21 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 12167 mask 21 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 12167 mask 21 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 12167 mask 21 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 12167 mask 21 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 12167 mask 21 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 12167 mask 21 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 12167 mask 21 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 12167 mask 21 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 12167 mask 21 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 12167 mask 21 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 12167 mask 21 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 12167 mask 21 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 12167 mask 21 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 12167 mask 21 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 12167 mask 22 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 12167 mask 22 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 12167 mask 22 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 12167 mask 22 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 12167 mask 22 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 12167 mask 22 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 12167 mask 22 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 12167 mask 22 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 12167 mask 22 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 12167 mask 22 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 12167 mask 22 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 12167 mask 22 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 12167 mask 22 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 12167 mask 22 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 12167 mask 22 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 12167 mask 22 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 12167 mask 22 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 12167 mask 22 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 12167 mask 22 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 12167 mask 22 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 12167 mask 22 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 12167 mask 22 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 12167 mask 22 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 12167 mask 22 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 12167 mask 23 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 12167 mask 23 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 12167 mask 23 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 12167 mask 23 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 12167 mask 23 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 12167 mask 23 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 12167 mask 23 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 12167 mask 23 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 12167 mask 23 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 12167 mask 23 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 12167 mask 23 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 12167 mask 23 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 12167 mask 23 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 12167 mask 23 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 12167 mask 23 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 12167 mask 23 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 12167 mask 23 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 12167 mask 23 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 12167 mask 23 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 12167 mask 23 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 12167 mask 24 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 12167 mask 24 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 12167 mask 24 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 12167 mask 24 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 12167 mask 24 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 12167 mask 24 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 12167 mask 24 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 12167 mask 24 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 12167 mask 24 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 12167 mask 24 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 12167 mask 24 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 12167 mask 24 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 12167 mask 24 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 12167 mask 24 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 12167 mask 24 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 12167 mask 24 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 12167 mask 24 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 12167 mask 24 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 12167 mask 25 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 12167 mask 25 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 12167 mask 25 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 12167 mask 25 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 12167 mask 25 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 12167 mask 25 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 12167 mask 25 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 12167 mask 25 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 12167 mask 25 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 12167 mask 25 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 12167 mask 25 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 12167 mask 25 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 12167 mask 25 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 12167 mask 25 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 12167 mask 25 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 12167 mask 25 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 12167 mask 25 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 12167 mask 25 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 12167 mask 26 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 12167 mask 26 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 12167 mask 26 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 12167 mask 26 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 12167 mask 26 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 12167 mask 26 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 12167 mask 26 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 12167 mask 26 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 12167 mask 26 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 12167 mask 26 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 12167 mask 26 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 12167 mask 26 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 12167 mask 26 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 12167 mask 26 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 12167 mask 27 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 12167 mask 27 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 12167 mask 27 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 12167 mask 27 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 12167 mask 27 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 12167 mask 27 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 12167 mask 27 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 12167 mask 27 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 12167 mask 27 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 12167 mask 27 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 12167 mask 27 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 12167 mask 27 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 12167 mask 27 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 12167 mask 27 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 12167 mask 28 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 12167 mask 28 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 12167 mask 28 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 12167 mask 28 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 12167 mask 28 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 12167 mask 28 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 12167 mask 28 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 12167 mask 28 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 12167 mask 28 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 12167 mask 28 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 12167 mask 28 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 12167 mask 28 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 12167 mask 29 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 12167 mask 29 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 12167 mask 29 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 12167 mask 29 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 12167 mask 29 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 12167 mask 29 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 12167 mask 29 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 12167 mask 29 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 12167 mask 29 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 12167 mask 29 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 12167 mask 30 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 12167 mask 30 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 12167 mask 30 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 12167 mask 30 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 12167 mask 30 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 12167 mask 30 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 12167 mask 30 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 12167 mask 30 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 12167 mask 30 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 12167 mask 30 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 12167 mask 31 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 12167 mask 31 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 12167 mask 31 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 12167 mask 31 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 12167 mask 31 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 12167 mask 31 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 12167 mask 31 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 12167 mask 31 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 12167 mask 32 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 12167 mask 32 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 12167 mask 32 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 12167 mask 32 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 12167 mask 32 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 12167 mask 32 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 12167 mask 32 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 12167 mask 32 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 12167 mask 33 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 12167 mask 33 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 12167 mask 33 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 12167 mask 33 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 12167 mask 33 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 12167 mask 33 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 12167 mask 33 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 12167 mask 33 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 12167 mask 34 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 12167 mask 34 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 12167 mask 34 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 12167 mask 34 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 12167 mask 34 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 12167 mask 34 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 12167 mask 35 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 12167 mask 35 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 12167 mask 35 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 12167 mask 35 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 12167 mask 35 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 12167 mask 35 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 12167 mask 36 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 12167 mask 36 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 12167 mask 36 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 12167 mask 36 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 12167 mask 36 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 12167 mask 36 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 12167 mask 37 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 12167 mask 37 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 12167 mask 37 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 12167 mask 37 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 12167 mask 38 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 12167 mask 38 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 12167 mask 38 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 12167 mask 38 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 12167 mask 38 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 12167 mask 38 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 12167 mask 39 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 12167 mask 39 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 12167 mask 39 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 12167 mask 39 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 12167 mask 40 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 12167 mask 40 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 12167 mask 40 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 12167 mask 40 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 12167 mask 41 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 12167 mask 41 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 12167 mask 41 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 12167 mask 41 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 12167 mask 42 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 12167 mask 42 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 12167 mask 42 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 12167 mask 42 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 12167 mask 43 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 12167 mask 43 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 12167 mask 44 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 12167 mask 44 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 12167 mask 44 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 12167 mask 44 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 12167 mask 45 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 12167 mask 45 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 12167 mask 46 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 12167 mask 46 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 12167 mask 46 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 12167 mask 46 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 12167 mask 47 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 12167 mask 47 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 12167 mask 48 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 12167 mask 48 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 12167 mask 49 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 12167 mask 49 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 12167 mask 50 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 12167 mask 50 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 12167 mask 51 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 12167 mask 51 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 12167 mask 52 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 12167 mask 52 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 12167 mask 53 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 12167 mask 53 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 12167 mask 54 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 12167 mask 54 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 12167 mask 55 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 12167 mask 55 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 12167 mask 56 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 12167 mask 56 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 12167 mask 58 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 12167 mask 58 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 12167 mask 59 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 12167 mask 59 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 12167 mask 61 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 12167 mask 61 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 12167 mask 63 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 12167 mask 63 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 12167 mask 65 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 12167 mask 65 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 12167 mask 67 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 12167 mask 67 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 12167 mask 69 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 12167 mask 69 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 12167 mask 72 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 12167 mask 72 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 12167 mask 74 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 12167 mask 74 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 12167 mask 78 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 12167 mask 78 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 12167 mask 81 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 12167 mask 81 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 12167 mask 86 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 12167 mask 86 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 12167 mask 91 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 12167 mask 91 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 12167 mask 97 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 12167 mask 97 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 12167 mask 104 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 12167 mask 104 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 12167 mask 113 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 12167 mask 113 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 12167 mask 126 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 12167 mask 126 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 12167 mask 142 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 12167 mask 142 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 12167 mask 168 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 12167 mask 168 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 12167 mask 213 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 12167 mask 213 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 12167 mask 324 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 12167 mask 324 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 12167 mask 88 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 12167 mask 88 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 12167 mask 1 z609 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 23 23 23 182 P 12529 ops=true :=
  PivotSteps.verify_of_pass 23 23 23 182 P 12529 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 12167 mask 10 12519 z0 z1 step0 (PivotSteps.append 12167 mask 10 12509 z1 z2 step1 (PivotSteps.append 12167 mask 10 12499 z2 z3 step2 (PivotSteps.append 12167 mask 10 12489 z3 z4 step3 (PivotSteps.append 12167 mask 10 12479 z4 z5 step4 (PivotSteps.append 12167 mask 10 12469 z5 z6 step5 (PivotSteps.append 12167 mask 10 12459 z6 z7 step6 (PivotSteps.append 12167 mask 10 12449 z7 z8 step7 (PivotSteps.append 12167 mask 10 12439 z8 z9 step8 (PivotSteps.append 12167 mask 10 12429 z9 z10 step9 (PivotSteps.append 12167 mask 10 12419 z10 z11 step10 (PivotSteps.append 12167 mask 10 12409 z11 z12 step11 (PivotSteps.append 12167 mask 10 12399 z12 z13 step12 (PivotSteps.append 12167 mask 10 12389 z13 z14 step13 (PivotSteps.append 12167 mask 10 12379 z14 z15 step14 (PivotSteps.append 12167 mask 10 12369 z15 z16 step15 (PivotSteps.append 12167 mask 10 12359 z16 z17 step16 (PivotSteps.append 12167 mask 10 12349 z17 z18 step17 (PivotSteps.append 12167 mask 10 12339 z18 z19 step18 (PivotSteps.append 12167 mask 10 12329 z19 z20 step19 (PivotSteps.append 12167 mask 10 12319 z20 z21 step20 (PivotSteps.append 12167 mask 10 12309 z21 z22 step21 (PivotSteps.append 12167 mask 10 12299 z22 z23 step22 (PivotSteps.append 12167 mask 10 12289 z23 z24 step23 (PivotSteps.append 12167 mask 10 12279 z24 z25 step24 (PivotSteps.append 12167 mask 10 12269 z25 z26 step25 (PivotSteps.append 12167 mask 10 12259 z26 z27 step26 (PivotSteps.append 12167 mask 10 12249 z27 z28 step27 (PivotSteps.append 12167 mask 10 12239 z28 z29 step28 (PivotSteps.append 12167 mask 10 12229 z29 z30 step29 (PivotSteps.append 12167 mask 10 12219 z30 z31 step30 (PivotSteps.append 12167 mask 10 12209 z31 z32 step31 (PivotSteps.append 12167 mask 10 12199 z32 z33 step32 (PivotSteps.append 12167 mask 10 12189 z33 z34 step33 (PivotSteps.append 12167 mask 10 12179 z34 z35 step34 (PivotSteps.append 12167 mask 10 12169 z35 z36 step35 (PivotSteps.append 12167 mask 10 12159 z36 z37 step36 (PivotSteps.append 12167 mask 11 12148 z37 z38 step37 (PivotSteps.append 12167 mask 11 12137 z38 z39 step38 (PivotSteps.append 12167 mask 11 12126 z39 z40 step39 (PivotSteps.append 12167 mask 11 12115 z40 z41 step40 (PivotSteps.append 12167 mask 11 12104 z41 z42 step41 (PivotSteps.append 12167 mask 11 12093 z42 z43 step42 (PivotSteps.append 12167 mask 11 12082 z43 z44 step43 (PivotSteps.append 12167 mask 11 12071 z44 z45 step44 (PivotSteps.append 12167 mask 11 12060 z45 z46 step45 (PivotSteps.append 12167 mask 11 12049 z46 z47 step46 (PivotSteps.append 12167 mask 11 12038 z47 z48 step47 (PivotSteps.append 12167 mask 11 12027 z48 z49 step48 (PivotSteps.append 12167 mask 11 12016 z49 z50 step49 (PivotSteps.append 12167 mask 11 12005 z50 z51 step50 (PivotSteps.append 12167 mask 11 11994 z51 z52 step51 (PivotSteps.append 12167 mask 11 11983 z52 z53 step52 (PivotSteps.append 12167 mask 11 11972 z53 z54 step53 (PivotSteps.append 12167 mask 11 11961 z54 z55 step54 (PivotSteps.append 12167 mask 11 11950 z55 z56 step55 (PivotSteps.append 12167 mask 11 11939 z56 z57 step56 (PivotSteps.append 12167 mask 11 11928 z57 z58 step57 (PivotSteps.append 12167 mask 11 11917 z58 z59 step58 (PivotSteps.append 12167 mask 11 11906 z59 z60 step59 (PivotSteps.append 12167 mask 11 11895 z60 z61 step60 (PivotSteps.append 12167 mask 11 11884 z61 z62 step61 (PivotSteps.append 12167 mask 11 11873 z62 z63 step62 (PivotSteps.append 12167 mask 11 11862 z63 z64 step63 (PivotSteps.append 12167 mask 11 11851 z64 z65 step64 (PivotSteps.append 12167 mask 11 11840 z65 z66 step65 (PivotSteps.append 12167 mask 11 11829 z66 z67 step66 (PivotSteps.append 12167 mask 11 11818 z67 z68 step67 (PivotSteps.append 12167 mask 11 11807 z68 z69 step68 (PivotSteps.append 12167 mask 11 11796 z69 z70 step69 (PivotSteps.append 12167 mask 11 11785 z70 z71 step70 (PivotSteps.append 12167 mask 11 11774 z71 z72 step71 (PivotSteps.append 12167 mask 11 11763 z72 z73 step72 (PivotSteps.append 12167 mask 11 11752 z73 z74 step73 (PivotSteps.append 12167 mask 11 11741 z74 z75 step74 (PivotSteps.append 12167 mask 11 11730 z75 z76 step75 (PivotSteps.append 12167 mask 11 11719 z76 z77 step76 (PivotSteps.append 12167 mask 11 11708 z77 z78 step77 (PivotSteps.append 12167 mask 11 11697 z78 z79 step78 (PivotSteps.append 12167 mask 11 11686 z79 z80 step79 (PivotSteps.append 12167 mask 11 11675 z80 z81 step80 (PivotSteps.append 12167 mask 11 11664 z81 z82 step81 (PivotSteps.append 12167 mask 11 11653 z82 z83 step82 (PivotSteps.append 12167 mask 11 11642 z83 z84 step83 (PivotSteps.append 12167 mask 11 11631 z84 z85 step84 (PivotSteps.append 12167 mask 11 11620 z85 z86 step85 (PivotSteps.append 12167 mask 11 11609 z86 z87 step86 (PivotSteps.append 12167 mask 11 11598 z87 z88 step87 (PivotSteps.append 12167 mask 11 11587 z88 z89 step88 (PivotSteps.append 12167 mask 11 11576 z89 z90 step89 (PivotSteps.append 12167 mask 11 11565 z90 z91 step90 (PivotSteps.append 12167 mask 11 11554 z91 z92 step91 (PivotSteps.append 12167 mask 11 11543 z92 z93 step92 (PivotSteps.append 12167 mask 11 11532 z93 z94 step93 (PivotSteps.append 12167 mask 11 11521 z94 z95 step94 (PivotSteps.append 12167 mask 11 11510 z95 z96 step95 (PivotSteps.append 12167 mask 11 11499 z96 z97 step96 (PivotSteps.append 12167 mask 11 11488 z97 z98 step97 (PivotSteps.append 12167 mask 11 11477 z98 z99 step98 (PivotSteps.append 12167 mask 11 11466 z99 z100 step99 (PivotSteps.append 12167 mask 11 11455 z100 z101 step100 (PivotSteps.append 12167 mask 11 11444 z101 z102 step101 (PivotSteps.append 12167 mask 11 11433 z102 z103 step102 (PivotSteps.append 12167 mask 11 11422 z103 z104 step103 (PivotSteps.append 12167 mask 11 11411 z104 z105 step104 (PivotSteps.append 12167 mask 11 11400 z105 z106 step105 (PivotSteps.append 12167 mask 11 11389 z106 z107 step106 (PivotSteps.append 12167 mask 11 11378 z107 z108 step107 (PivotSteps.append 12167 mask 11 11367 z108 z109 step108 (PivotSteps.append 12167 mask 11 11356 z109 z110 step109 (PivotSteps.append 12167 mask 11 11345 z110 z111 step110 (PivotSteps.append 12167 mask 11 11334 z111 z112 step111 (PivotSteps.append 12167 mask 11 11323 z112 z113 step112 (PivotSteps.append 12167 mask 11 11312 z113 z114 step113 (PivotSteps.append 12167 mask 11 11301 z114 z115 step114 (PivotSteps.append 12167 mask 11 11290 z115 z116 step115 (PivotSteps.append 12167 mask 11 11279 z116 z117 step116 (PivotSteps.append 12167 mask 11 11268 z117 z118 step117 (PivotSteps.append 12167 mask 11 11257 z118 z119 step118 (PivotSteps.append 12167 mask 11 11246 z119 z120 step119 (PivotSteps.append 12167 mask 11 11235 z120 z121 step120 (PivotSteps.append 12167 mask 11 11224 z121 z122 step121 (PivotSteps.append 12167 mask 11 11213 z122 z123 step122 (PivotSteps.append 12167 mask 11 11202 z123 z124 step123 (PivotSteps.append 12167 mask 11 11191 z124 z125 step124 (PivotSteps.append 12167 mask 11 11180 z125 z126 step125 (PivotSteps.append 12167 mask 11 11169 z126 z127 step126 (PivotSteps.append 12167 mask 11 11158 z127 z128 step127 (PivotSteps.append 12167 mask 11 11147 z128 z129 step128 (PivotSteps.append 12167 mask 12 11135 z129 z130 step129 (PivotSteps.append 12167 mask 12 11123 z130 z131 step130 (PivotSteps.append 12167 mask 12 11111 z131 z132 step131 (PivotSteps.append 12167 mask 12 11099 z132 z133 step132 (PivotSteps.append 12167 mask 12 11087 z133 z134 step133 (PivotSteps.append 12167 mask 12 11075 z134 z135 step134 (PivotSteps.append 12167 mask 12 11063 z135 z136 step135 (PivotSteps.append 12167 mask 12 11051 z136 z137 step136 (PivotSteps.append 12167 mask 12 11039 z137 z138 step137 (PivotSteps.append 12167 mask 12 11027 z138 z139 step138 (PivotSteps.append 12167 mask 12 11015 z139 z140 step139 (PivotSteps.append 12167 mask 12 11003 z140 z141 step140 (PivotSteps.append 12167 mask 12 10991 z141 z142 step141 (PivotSteps.append 12167 mask 12 10979 z142 z143 step142 (PivotSteps.append 12167 mask 12 10967 z143 z144 step143 (PivotSteps.append 12167 mask 12 10955 z144 z145 step144 (PivotSteps.append 12167 mask 12 10943 z145 z146 step145 (PivotSteps.append 12167 mask 12 10931 z146 z147 step146 (PivotSteps.append 12167 mask 12 10919 z147 z148 step147 (PivotSteps.append 12167 mask 12 10907 z148 z149 step148 (PivotSteps.append 12167 mask 12 10895 z149 z150 step149 (PivotSteps.append 12167 mask 12 10883 z150 z151 step150 (PivotSteps.append 12167 mask 12 10871 z151 z152 step151 (PivotSteps.append 12167 mask 12 10859 z152 z153 step152 (PivotSteps.append 12167 mask 12 10847 z153 z154 step153 (PivotSteps.append 12167 mask 12 10835 z154 z155 step154 (PivotSteps.append 12167 mask 12 10823 z155 z156 step155 (PivotSteps.append 12167 mask 12 10811 z156 z157 step156 (PivotSteps.append 12167 mask 12 10799 z157 z158 step157 (PivotSteps.append 12167 mask 12 10787 z158 z159 step158 (PivotSteps.append 12167 mask 12 10775 z159 z160 step159 (PivotSteps.append 12167 mask 12 10763 z160 z161 step160 (PivotSteps.append 12167 mask 12 10751 z161 z162 step161 (PivotSteps.append 12167 mask 12 10739 z162 z163 step162 (PivotSteps.append 12167 mask 12 10727 z163 z164 step163 (PivotSteps.append 12167 mask 12 10715 z164 z165 step164 (PivotSteps.append 12167 mask 12 10703 z165 z166 step165 (PivotSteps.append 12167 mask 12 10691 z166 z167 step166 (PivotSteps.append 12167 mask 12 10679 z167 z168 step167 (PivotSteps.append 12167 mask 12 10667 z168 z169 step168 (PivotSteps.append 12167 mask 12 10655 z169 z170 step169 (PivotSteps.append 12167 mask 12 10643 z170 z171 step170 (PivotSteps.append 12167 mask 12 10631 z171 z172 step171 (PivotSteps.append 12167 mask 12 10619 z172 z173 step172 (PivotSteps.append 12167 mask 12 10607 z173 z174 step173 (PivotSteps.append 12167 mask 12 10595 z174 z175 step174 (PivotSteps.append 12167 mask 12 10583 z175 z176 step175 (PivotSteps.append 12167 mask 12 10571 z176 z177 step176 (PivotSteps.append 12167 mask 12 10559 z177 z178 step177 (PivotSteps.append 12167 mask 12 10547 z178 z179 step178 (PivotSteps.append 12167 mask 12 10535 z179 z180 step179 (PivotSteps.append 12167 mask 12 10523 z180 z181 step180 (PivotSteps.append 12167 mask 12 10511 z181 z182 step181 (PivotSteps.append 12167 mask 12 10499 z182 z183 step182 (PivotSteps.append 12167 mask 12 10487 z183 z184 step183 (PivotSteps.append 12167 mask 12 10475 z184 z185 step184 (PivotSteps.append 12167 mask 12 10463 z185 z186 step185 (PivotSteps.append 12167 mask 12 10451 z186 z187 step186 (PivotSteps.append 12167 mask 12 10439 z187 z188 step187 (PivotSteps.append 12167 mask 12 10427 z188 z189 step188 (PivotSteps.append 12167 mask 12 10415 z189 z190 step189 (PivotSteps.append 12167 mask 12 10403 z190 z191 step190 (PivotSteps.append 12167 mask 12 10391 z191 z192 step191 (PivotSteps.append 12167 mask 12 10379 z192 z193 step192 (PivotSteps.append 12167 mask 12 10367 z193 z194 step193 (PivotSteps.append 12167 mask 12 10355 z194 z195 step194 (PivotSteps.append 12167 mask 12 10343 z195 z196 step195 (PivotSteps.append 12167 mask 12 10331 z196 z197 step196 (PivotSteps.append 12167 mask 12 10319 z197 z198 step197 (PivotSteps.append 12167 mask 12 10307 z198 z199 step198 (PivotSteps.append 12167 mask 12 10295 z199 z200 step199 (PivotSteps.append 12167 mask 13 10282 z200 z201 step200 (PivotSteps.append 12167 mask 13 10269 z201 z202 step201 (PivotSteps.append 12167 mask 13 10256 z202 z203 step202 (PivotSteps.append 12167 mask 13 10243 z203 z204 step203 (PivotSteps.append 12167 mask 13 10230 z204 z205 step204 (PivotSteps.append 12167 mask 13 10217 z205 z206 step205 (PivotSteps.append 12167 mask 13 10204 z206 z207 step206 (PivotSteps.append 12167 mask 13 10191 z207 z208 step207 (PivotSteps.append 12167 mask 13 10178 z208 z209 step208 (PivotSteps.append 12167 mask 13 10165 z209 z210 step209 (PivotSteps.append 12167 mask 13 10152 z210 z211 step210 (PivotSteps.append 12167 mask 13 10139 z211 z212 step211 (PivotSteps.append 12167 mask 13 10126 z212 z213 step212 (PivotSteps.append 12167 mask 13 10113 z213 z214 step213 (PivotSteps.append 12167 mask 13 10100 z214 z215 step214 (PivotSteps.append 12167 mask 13 10087 z215 z216 step215 (PivotSteps.append 12167 mask 13 10074 z216 z217 step216 (PivotSteps.append 12167 mask 13 10061 z217 z218 step217 (PivotSteps.append 12167 mask 13 10048 z218 z219 step218 (PivotSteps.append 12167 mask 13 10035 z219 z220 step219 (PivotSteps.append 12167 mask 13 10022 z220 z221 step220 (PivotSteps.append 12167 mask 13 10009 z221 z222 step221 (PivotSteps.append 12167 mask 13 9996 z222 z223 step222 (PivotSteps.append 12167 mask 13 9983 z223 z224 step223 (PivotSteps.append 12167 mask 13 9970 z224 z225 step224 (PivotSteps.append 12167 mask 13 9957 z225 z226 step225 (PivotSteps.append 12167 mask 13 9944 z226 z227 step226 (PivotSteps.append 12167 mask 13 9931 z227 z228 step227 (PivotSteps.append 12167 mask 13 9918 z228 z229 step228 (PivotSteps.append 12167 mask 13 9905 z229 z230 step229 (PivotSteps.append 12167 mask 13 9892 z230 z231 step230 (PivotSteps.append 12167 mask 13 9879 z231 z232 step231 (PivotSteps.append 12167 mask 13 9866 z232 z233 step232 (PivotSteps.append 12167 mask 13 9853 z233 z234 step233 (PivotSteps.append 12167 mask 13 9840 z234 z235 step234 (PivotSteps.append 12167 mask 13 9827 z235 z236 step235 (PivotSteps.append 12167 mask 13 9814 z236 z237 step236 (PivotSteps.append 12167 mask 13 9801 z237 z238 step237 (PivotSteps.append 12167 mask 13 9788 z238 z239 step238 (PivotSteps.append 12167 mask 13 9775 z239 z240 step239 (PivotSteps.append 12167 mask 13 9762 z240 z241 step240 (PivotSteps.append 12167 mask 13 9749 z241 z242 step241 (PivotSteps.append 12167 mask 13 9736 z242 z243 step242 (PivotSteps.append 12167 mask 13 9723 z243 z244 step243 (PivotSteps.append 12167 mask 13 9710 z244 z245 step244 (PivotSteps.append 12167 mask 13 9697 z245 z246 step245 (PivotSteps.append 12167 mask 13 9684 z246 z247 step246 (PivotSteps.append 12167 mask 13 9671 z247 z248 step247 (PivotSteps.append 12167 mask 13 9658 z248 z249 step248 (PivotSteps.append 12167 mask 13 9645 z249 z250 step249 (PivotSteps.append 12167 mask 13 9632 z250 z251 step250 (PivotSteps.append 12167 mask 13 9619 z251 z252 step251 (PivotSteps.append 12167 mask 13 9606 z252 z253 step252 (PivotSteps.append 12167 mask 13 9593 z253 z254 step253 (PivotSteps.append 12167 mask 13 9580 z254 z255 step254 (PivotSteps.append 12167 mask 13 9567 z255 z256 step255 (PivotSteps.append 12167 mask 13 9554 z256 z257 step256 (PivotSteps.append 12167 mask 14 9540 z257 z258 step257 (PivotSteps.append 12167 mask 14 9526 z258 z259 step258 (PivotSteps.append 12167 mask 14 9512 z259 z260 step259 (PivotSteps.append 12167 mask 14 9498 z260 z261 step260 (PivotSteps.append 12167 mask 14 9484 z261 z262 step261 (PivotSteps.append 12167 mask 14 9470 z262 z263 step262 (PivotSteps.append 12167 mask 14 9456 z263 z264 step263 (PivotSteps.append 12167 mask 14 9442 z264 z265 step264 (PivotSteps.append 12167 mask 14 9428 z265 z266 step265 (PivotSteps.append 12167 mask 14 9414 z266 z267 step266 (PivotSteps.append 12167 mask 14 9400 z267 z268 step267 (PivotSteps.append 12167 mask 14 9386 z268 z269 step268 (PivotSteps.append 12167 mask 14 9372 z269 z270 step269 (PivotSteps.append 12167 mask 14 9358 z270 z271 step270 (PivotSteps.append 12167 mask 14 9344 z271 z272 step271 (PivotSteps.append 12167 mask 14 9330 z272 z273 step272 (PivotSteps.append 12167 mask 14 9316 z273 z274 step273 (PivotSteps.append 12167 mask 14 9302 z274 z275 step274 (PivotSteps.append 12167 mask 14 9288 z275 z276 step275 (PivotSteps.append 12167 mask 14 9274 z276 z277 step276 (PivotSteps.append 12167 mask 14 9260 z277 z278 step277 (PivotSteps.append 12167 mask 14 9246 z278 z279 step278 (PivotSteps.append 12167 mask 14 9232 z279 z280 step279 (PivotSteps.append 12167 mask 14 9218 z280 z281 step280 (PivotSteps.append 12167 mask 14 9204 z281 z282 step281 (PivotSteps.append 12167 mask 14 9190 z282 z283 step282 (PivotSteps.append 12167 mask 14 9176 z283 z284 step283 (PivotSteps.append 12167 mask 14 9162 z284 z285 step284 (PivotSteps.append 12167 mask 14 9148 z285 z286 step285 (PivotSteps.append 12167 mask 14 9134 z286 z287 step286 (PivotSteps.append 12167 mask 14 9120 z287 z288 step287 (PivotSteps.append 12167 mask 14 9106 z288 z289 step288 (PivotSteps.append 12167 mask 14 9092 z289 z290 step289 (PivotSteps.append 12167 mask 14 9078 z290 z291 step290 (PivotSteps.append 12167 mask 14 9064 z291 z292 step291 (PivotSteps.append 12167 mask 14 9050 z292 z293 step292 (PivotSteps.append 12167 mask 14 9036 z293 z294 step293 (PivotSteps.append 12167 mask 14 9022 z294 z295 step294 (PivotSteps.append 12167 mask 14 9008 z295 z296 step295 (PivotSteps.append 12167 mask 14 8994 z296 z297 step296 (PivotSteps.append 12167 mask 14 8980 z297 z298 step297 (PivotSteps.append 12167 mask 14 8966 z298 z299 step298 (PivotSteps.append 12167 mask 14 8952 z299 z300 step299 (PivotSteps.append 12167 mask 14 8938 z300 z301 step300 (PivotSteps.append 12167 mask 14 8924 z301 z302 step301 (PivotSteps.append 12167 mask 14 8910 z302 z303 step302 (PivotSteps.append 12167 mask 15 8895 z303 z304 step303 (PivotSteps.append 12167 mask 15 8880 z304 z305 step304 (PivotSteps.append 12167 mask 15 8865 z305 z306 step305 (PivotSteps.append 12167 mask 15 8850 z306 z307 step306 (PivotSteps.append 12167 mask 15 8835 z307 z308 step307 (PivotSteps.append 12167 mask 15 8820 z308 z309 step308 (PivotSteps.append 12167 mask 15 8805 z309 z310 step309 (PivotSteps.append 12167 mask 15 8790 z310 z311 step310 (PivotSteps.append 12167 mask 15 8775 z311 z312 step311 (PivotSteps.append 12167 mask 15 8760 z312 z313 step312 (PivotSteps.append 12167 mask 15 8745 z313 z314 step313 (PivotSteps.append 12167 mask 15 8730 z314 z315 step314 (PivotSteps.append 12167 mask 15 8715 z315 z316 step315 (PivotSteps.append 12167 mask 15 8700 z316 z317 step316 (PivotSteps.append 12167 mask 15 8685 z317 z318 step317 (PivotSteps.append 12167 mask 15 8670 z318 z319 step318 (PivotSteps.append 12167 mask 15 8655 z319 z320 step319 (PivotSteps.append 12167 mask 15 8640 z320 z321 step320 (PivotSteps.append 12167 mask 15 8625 z321 z322 step321 (PivotSteps.append 12167 mask 15 8610 z322 z323 step322 (PivotSteps.append 12167 mask 15 8595 z323 z324 step323 (PivotSteps.append 12167 mask 15 8580 z324 z325 step324 (PivotSteps.append 12167 mask 15 8565 z325 z326 step325 (PivotSteps.append 12167 mask 15 8550 z326 z327 step326 (PivotSteps.append 12167 mask 15 8535 z327 z328 step327 (PivotSteps.append 12167 mask 15 8520 z328 z329 step328 (PivotSteps.append 12167 mask 15 8505 z329 z330 step329 (PivotSteps.append 12167 mask 15 8490 z330 z331 step330 (PivotSteps.append 12167 mask 15 8475 z331 z332 step331 (PivotSteps.append 12167 mask 15 8460 z332 z333 step332 (PivotSteps.append 12167 mask 15 8445 z333 z334 step333 (PivotSteps.append 12167 mask 15 8430 z334 z335 step334 (PivotSteps.append 12167 mask 15 8415 z335 z336 step335 (PivotSteps.append 12167 mask 15 8400 z336 z337 step336 (PivotSteps.append 12167 mask 15 8385 z337 z338 step337 (PivotSteps.append 12167 mask 15 8370 z338 z339 step338 (PivotSteps.append 12167 mask 15 8355 z339 z340 step339 (PivotSteps.append 12167 mask 16 8339 z340 z341 step340 (PivotSteps.append 12167 mask 16 8323 z341 z342 step341 (PivotSteps.append 12167 mask 16 8307 z342 z343 step342 (PivotSteps.append 12167 mask 16 8291 z343 z344 step343 (PivotSteps.append 12167 mask 16 8275 z344 z345 step344 (PivotSteps.append 12167 mask 16 8259 z345 z346 step345 (PivotSteps.append 12167 mask 16 8243 z346 z347 step346 (PivotSteps.append 12167 mask 16 8227 z347 z348 step347 (PivotSteps.append 12167 mask 16 8211 z348 z349 step348 (PivotSteps.append 12167 mask 16 8195 z349 z350 step349 (PivotSteps.append 12167 mask 16 8179 z350 z351 step350 (PivotSteps.append 12167 mask 16 8163 z351 z352 step351 (PivotSteps.append 12167 mask 16 8147 z352 z353 step352 (PivotSteps.append 12167 mask 16 8131 z353 z354 step353 (PivotSteps.append 12167 mask 16 8115 z354 z355 step354 (PivotSteps.append 12167 mask 16 8099 z355 z356 step355 (PivotSteps.append 12167 mask 16 8083 z356 z357 step356 (PivotSteps.append 12167 mask 16 8067 z357 z358 step357 (PivotSteps.append 12167 mask 16 8051 z358 z359 step358 (PivotSteps.append 12167 mask 16 8035 z359 z360 step359 (PivotSteps.append 12167 mask 16 8019 z360 z361 step360 (PivotSteps.append 12167 mask 16 8003 z361 z362 step361 (PivotSteps.append 12167 mask 16 7987 z362 z363 step362 (PivotSteps.append 12167 mask 16 7971 z363 z364 step363 (PivotSteps.append 12167 mask 16 7955 z364 z365 step364 (PivotSteps.append 12167 mask 16 7939 z365 z366 step365 (PivotSteps.append 12167 mask 16 7923 z366 z367 step366 (PivotSteps.append 12167 mask 16 7907 z367 z368 step367 (PivotSteps.append 12167 mask 16 7891 z368 z369 step368 (PivotSteps.append 12167 mask 16 7875 z369 z370 step369 (PivotSteps.append 12167 mask 16 7859 z370 z371 step370 (PivotSteps.append 12167 mask 17 7842 z371 z372 step371 (PivotSteps.append 12167 mask 17 7825 z372 z373 step372 (PivotSteps.append 12167 mask 17 7808 z373 z374 step373 (PivotSteps.append 12167 mask 17 7791 z374 z375 step374 (PivotSteps.append 12167 mask 17 7774 z375 z376 step375 (PivotSteps.append 12167 mask 17 7757 z376 z377 step376 (PivotSteps.append 12167 mask 17 7740 z377 z378 step377 (PivotSteps.append 12167 mask 17 7723 z378 z379 step378 (PivotSteps.append 12167 mask 17 7706 z379 z380 step379 (PivotSteps.append 12167 mask 17 7689 z380 z381 step380 (PivotSteps.append 12167 mask 17 7672 z381 z382 step381 (PivotSteps.append 12167 mask 17 7655 z382 z383 step382 (PivotSteps.append 12167 mask 17 7638 z383 z384 step383 (PivotSteps.append 12167 mask 17 7621 z384 z385 step384 (PivotSteps.append 12167 mask 17 7604 z385 z386 step385 (PivotSteps.append 12167 mask 17 7587 z386 z387 step386 (PivotSteps.append 12167 mask 17 7570 z387 z388 step387 (PivotSteps.append 12167 mask 17 7553 z388 z389 step388 (PivotSteps.append 12167 mask 17 7536 z389 z390 step389 (PivotSteps.append 12167 mask 17 7519 z390 z391 step390 (PivotSteps.append 12167 mask 17 7502 z391 z392 step391 (PivotSteps.append 12167 mask 17 7485 z392 z393 step392 (PivotSteps.append 12167 mask 17 7468 z393 z394 step393 (PivotSteps.append 12167 mask 17 7451 z394 z395 step394 (PivotSteps.append 12167 mask 17 7434 z395 z396 step395 (PivotSteps.append 12167 mask 18 7416 z396 z397 step396 (PivotSteps.append 12167 mask 18 7398 z397 z398 step397 (PivotSteps.append 12167 mask 18 7380 z398 z399 step398 (PivotSteps.append 12167 mask 18 7362 z399 z400 step399 (PivotSteps.append 12167 mask 18 7344 z400 z401 step400 (PivotSteps.append 12167 mask 18 7326 z401 z402 step401 (PivotSteps.append 12167 mask 18 7308 z402 z403 step402 (PivotSteps.append 12167 mask 18 7290 z403 z404 step403 (PivotSteps.append 12167 mask 18 7272 z404 z405 step404 (PivotSteps.append 12167 mask 18 7254 z405 z406 step405 (PivotSteps.append 12167 mask 18 7236 z406 z407 step406 (PivotSteps.append 12167 mask 18 7218 z407 z408 step407 (PivotSteps.append 12167 mask 18 7200 z408 z409 step408 (PivotSteps.append 12167 mask 18 7182 z409 z410 step409 (PivotSteps.append 12167 mask 18 7164 z410 z411 step410 (PivotSteps.append 12167 mask 18 7146 z411 z412 step411 (PivotSteps.append 12167 mask 18 7128 z412 z413 step412 (PivotSteps.append 12167 mask 18 7110 z413 z414 step413 (PivotSteps.append 12167 mask 18 7092 z414 z415 step414 (PivotSteps.append 12167 mask 18 7074 z415 z416 step415 (PivotSteps.append 12167 mask 18 7056 z416 z417 step416 (PivotSteps.append 12167 mask 18 7038 z417 z418 step417 (PivotSteps.append 12167 mask 19 7019 z418 z419 step418 (PivotSteps.append 12167 mask 19 7000 z419 z420 step419 (PivotSteps.append 12167 mask 19 6981 z420 z421 step420 (PivotSteps.append 12167 mask 19 6962 z421 z422 step421 (PivotSteps.append 12167 mask 19 6943 z422 z423 step422 (PivotSteps.append 12167 mask 19 6924 z423 z424 step423 (PivotSteps.append 12167 mask 19 6905 z424 z425 step424 (PivotSteps.append 12167 mask 19 6886 z425 z426 step425 (PivotSteps.append 12167 mask 19 6867 z426 z427 step426 (PivotSteps.append 12167 mask 19 6848 z427 z428 step427 (PivotSteps.append 12167 mask 19 6829 z428 z429 step428 (PivotSteps.append 12167 mask 19 6810 z429 z430 step429 (PivotSteps.append 12167 mask 19 6791 z430 z431 step430 (PivotSteps.append 12167 mask 19 6772 z431 z432 step431 (PivotSteps.append 12167 mask 19 6753 z432 z433 step432 (PivotSteps.append 12167 mask 19 6734 z433 z434 step433 (PivotSteps.append 12167 mask 19 6715 z434 z435 step434 (PivotSteps.append 12167 mask 19 6696 z435 z436 step435 (PivotSteps.append 12167 mask 19 6677 z436 z437 step436 (PivotSteps.append 12167 mask 20 6657 z437 z438 step437 (PivotSteps.append 12167 mask 20 6637 z438 z439 step438 (PivotSteps.append 12167 mask 20 6617 z439 z440 step439 (PivotSteps.append 12167 mask 20 6597 z440 z441 step440 (PivotSteps.append 12167 mask 20 6577 z441 z442 step441 (PivotSteps.append 12167 mask 20 6557 z442 z443 step442 (PivotSteps.append 12167 mask 20 6537 z443 z444 step443 (PivotSteps.append 12167 mask 20 6517 z444 z445 step444 (PivotSteps.append 12167 mask 20 6497 z445 z446 step445 (PivotSteps.append 12167 mask 20 6477 z446 z447 step446 (PivotSteps.append 12167 mask 20 6457 z447 z448 step447 (PivotSteps.append 12167 mask 20 6437 z448 z449 step448 (PivotSteps.append 12167 mask 20 6417 z449 z450 step449 (PivotSteps.append 12167 mask 20 6397 z450 z451 step450 (PivotSteps.append 12167 mask 20 6377 z451 z452 step451 (PivotSteps.append 12167 mask 20 6357 z452 z453 step452 (PivotSteps.append 12167 mask 21 6336 z453 z454 step453 (PivotSteps.append 12167 mask 21 6315 z454 z455 step454 (PivotSteps.append 12167 mask 21 6294 z455 z456 step455 (PivotSteps.append 12167 mask 21 6273 z456 z457 step456 (PivotSteps.append 12167 mask 21 6252 z457 z458 step457 (PivotSteps.append 12167 mask 21 6231 z458 z459 step458 (PivotSteps.append 12167 mask 21 6210 z459 z460 step459 (PivotSteps.append 12167 mask 21 6189 z460 z461 step460 (PivotSteps.append 12167 mask 21 6168 z461 z462 step461 (PivotSteps.append 12167 mask 21 6147 z462 z463 step462 (PivotSteps.append 12167 mask 21 6126 z463 z464 step463 (PivotSteps.append 12167 mask 21 6105 z464 z465 step464 (PivotSteps.append 12167 mask 21 6084 z465 z466 step465 (PivotSteps.append 12167 mask 21 6063 z466 z467 step466 (PivotSteps.append 12167 mask 22 6041 z467 z468 step467 (PivotSteps.append 12167 mask 22 6019 z468 z469 step468 (PivotSteps.append 12167 mask 22 5997 z469 z470 step469 (PivotSteps.append 12167 mask 22 5975 z470 z471 step470 (PivotSteps.append 12167 mask 22 5953 z471 z472 step471 (PivotSteps.append 12167 mask 22 5931 z472 z473 step472 (PivotSteps.append 12167 mask 22 5909 z473 z474 step473 (PivotSteps.append 12167 mask 22 5887 z474 z475 step474 (PivotSteps.append 12167 mask 22 5865 z475 z476 step475 (PivotSteps.append 12167 mask 22 5843 z476 z477 step476 (PivotSteps.append 12167 mask 22 5821 z477 z478 step477 (PivotSteps.append 12167 mask 22 5799 z478 z479 step478 (PivotSteps.append 12167 mask 23 5776 z479 z480 step479 (PivotSteps.append 12167 mask 23 5753 z480 z481 step480 (PivotSteps.append 12167 mask 23 5730 z481 z482 step481 (PivotSteps.append 12167 mask 23 5707 z482 z483 step482 (PivotSteps.append 12167 mask 23 5684 z483 z484 step483 (PivotSteps.append 12167 mask 23 5661 z484 z485 step484 (PivotSteps.append 12167 mask 23 5638 z485 z486 step485 (PivotSteps.append 12167 mask 23 5615 z486 z487 step486 (PivotSteps.append 12167 mask 23 5592 z487 z488 step487 (PivotSteps.append 12167 mask 23 5569 z488 z489 step488 (PivotSteps.append 12167 mask 24 5545 z489 z490 step489 (PivotSteps.append 12167 mask 24 5521 z490 z491 step490 (PivotSteps.append 12167 mask 24 5497 z491 z492 step491 (PivotSteps.append 12167 mask 24 5473 z492 z493 step492 (PivotSteps.append 12167 mask 24 5449 z493 z494 step493 (PivotSteps.append 12167 mask 24 5425 z494 z495 step494 (PivotSteps.append 12167 mask 24 5401 z495 z496 step495 (PivotSteps.append 12167 mask 24 5377 z496 z497 step496 (PivotSteps.append 12167 mask 24 5353 z497 z498 step497 (PivotSteps.append 12167 mask 25 5328 z498 z499 step498 (PivotSteps.append 12167 mask 25 5303 z499 z500 step499 (PivotSteps.append 12167 mask 25 5278 z500 z501 step500 (PivotSteps.append 12167 mask 25 5253 z501 z502 step501 (PivotSteps.append 12167 mask 25 5228 z502 z503 step502 (PivotSteps.append 12167 mask 25 5203 z503 z504 step503 (PivotSteps.append 12167 mask 25 5178 z504 z505 step504 (PivotSteps.append 12167 mask 25 5153 z505 z506 step505 (PivotSteps.append 12167 mask 25 5128 z506 z507 step506 (PivotSteps.append 12167 mask 26 5102 z507 z508 step507 (PivotSteps.append 12167 mask 26 5076 z508 z509 step508 (PivotSteps.append 12167 mask 26 5050 z509 z510 step509 (PivotSteps.append 12167 mask 26 5024 z510 z511 step510 (PivotSteps.append 12167 mask 26 4998 z511 z512 step511 (PivotSteps.append 12167 mask 26 4972 z512 z513 step512 (PivotSteps.append 12167 mask 26 4946 z513 z514 step513 (PivotSteps.append 12167 mask 27 4919 z514 z515 step514 (PivotSteps.append 12167 mask 27 4892 z515 z516 step515 (PivotSteps.append 12167 mask 27 4865 z516 z517 step516 (PivotSteps.append 12167 mask 27 4838 z517 z518 step517 (PivotSteps.append 12167 mask 27 4811 z518 z519 step518 (PivotSteps.append 12167 mask 27 4784 z519 z520 step519 (PivotSteps.append 12167 mask 27 4757 z520 z521 step520 (PivotSteps.append 12167 mask 28 4729 z521 z522 step521 (PivotSteps.append 12167 mask 28 4701 z522 z523 step522 (PivotSteps.append 12167 mask 28 4673 z523 z524 step523 (PivotSteps.append 12167 mask 28 4645 z524 z525 step524 (PivotSteps.append 12167 mask 28 4617 z525 z526 step525 (PivotSteps.append 12167 mask 28 4589 z526 z527 step526 (PivotSteps.append 12167 mask 29 4560 z527 z528 step527 (PivotSteps.append 12167 mask 29 4531 z528 z529 step528 (PivotSteps.append 12167 mask 29 4502 z529 z530 step529 (PivotSteps.append 12167 mask 29 4473 z530 z531 step530 (PivotSteps.append 12167 mask 29 4444 z531 z532 step531 (PivotSteps.append 12167 mask 30 4414 z532 z533 step532 (PivotSteps.append 12167 mask 30 4384 z533 z534 step533 (PivotSteps.append 12167 mask 30 4354 z534 z535 step534 (PivotSteps.append 12167 mask 30 4324 z535 z536 step535 (PivotSteps.append 12167 mask 30 4294 z536 z537 step536 (PivotSteps.append 12167 mask 31 4263 z537 z538 step537 (PivotSteps.append 12167 mask 31 4232 z538 z539 step538 (PivotSteps.append 12167 mask 31 4201 z539 z540 step539 (PivotSteps.append 12167 mask 31 4170 z540 z541 step540 (PivotSteps.append 12167 mask 32 4138 z541 z542 step541 (PivotSteps.append 12167 mask 32 4106 z542 z543 step542 (PivotSteps.append 12167 mask 32 4074 z543 z544 step543 (PivotSteps.append 12167 mask 32 4042 z544 z545 step544 (PivotSteps.append 12167 mask 33 4009 z545 z546 step545 (PivotSteps.append 12167 mask 33 3976 z546 z547 step546 (PivotSteps.append 12167 mask 33 3943 z547 z548 step547 (PivotSteps.append 12167 mask 33 3910 z548 z549 step548 (PivotSteps.append 12167 mask 34 3876 z549 z550 step549 (PivotSteps.append 12167 mask 34 3842 z550 z551 step550 (PivotSteps.append 12167 mask 34 3808 z551 z552 step551 (PivotSteps.append 12167 mask 35 3773 z552 z553 step552 (PivotSteps.append 12167 mask 35 3738 z553 z554 step553 (PivotSteps.append 12167 mask 35 3703 z554 z555 step554 (PivotSteps.append 12167 mask 36 3667 z555 z556 step555 (PivotSteps.append 12167 mask 36 3631 z556 z557 step556 (PivotSteps.append 12167 mask 36 3595 z557 z558 step557 (PivotSteps.append 12167 mask 37 3558 z558 z559 step558 (PivotSteps.append 12167 mask 37 3521 z559 z560 step559 (PivotSteps.append 12167 mask 38 3483 z560 z561 step560 (PivotSteps.append 12167 mask 38 3445 z561 z562 step561 (PivotSteps.append 12167 mask 38 3407 z562 z563 step562 (PivotSteps.append 12167 mask 39 3368 z563 z564 step563 (PivotSteps.append 12167 mask 39 3329 z564 z565 step564 (PivotSteps.append 12167 mask 40 3289 z565 z566 step565 (PivotSteps.append 12167 mask 40 3249 z566 z567 step566 (PivotSteps.append 12167 mask 41 3208 z567 z568 step567 (PivotSteps.append 12167 mask 41 3167 z568 z569 step568 (PivotSteps.append 12167 mask 42 3125 z569 z570 step569 (PivotSteps.append 12167 mask 42 3083 z570 z571 step570 (PivotSteps.append 12167 mask 43 3040 z571 z572 step571 (PivotSteps.append 12167 mask 44 2996 z572 z573 step572 (PivotSteps.append 12167 mask 44 2952 z573 z574 step573 (PivotSteps.append 12167 mask 45 2907 z574 z575 step574 (PivotSteps.append 12167 mask 46 2861 z575 z576 step575 (PivotSteps.append 12167 mask 46 2815 z576 z577 step576 (PivotSteps.append 12167 mask 47 2768 z577 z578 step577 (PivotSteps.append 12167 mask 48 2720 z578 z579 step578 (PivotSteps.append 12167 mask 49 2671 z579 z580 step579 (PivotSteps.append 12167 mask 50 2621 z580 z581 step580 (PivotSteps.append 12167 mask 51 2570 z581 z582 step581 (PivotSteps.append 12167 mask 52 2518 z582 z583 step582 (PivotSteps.append 12167 mask 53 2465 z583 z584 step583 (PivotSteps.append 12167 mask 54 2411 z584 z585 step584 (PivotSteps.append 12167 mask 55 2356 z585 z586 step585 (PivotSteps.append 12167 mask 56 2300 z586 z587 step586 (PivotSteps.append 12167 mask 58 2242 z587 z588 step587 (PivotSteps.append 12167 mask 59 2183 z588 z589 step588 (PivotSteps.append 12167 mask 61 2122 z589 z590 step589 (PivotSteps.append 12167 mask 63 2059 z590 z591 step590 (PivotSteps.append 12167 mask 65 1994 z591 z592 step591 (PivotSteps.append 12167 mask 67 1927 z592 z593 step592 (PivotSteps.append 12167 mask 69 1858 z593 z594 step593 (PivotSteps.append 12167 mask 72 1786 z594 z595 step594 (PivotSteps.append 12167 mask 74 1712 z595 z596 step595 (PivotSteps.append 12167 mask 78 1634 z596 z597 step596 (PivotSteps.append 12167 mask 81 1553 z597 z598 step597 (PivotSteps.append 12167 mask 86 1467 z598 z599 step598 (PivotSteps.append 12167 mask 91 1376 z599 z600 step599 (PivotSteps.append 12167 mask 97 1279 z600 z601 step600 (PivotSteps.append 12167 mask 104 1175 z601 z602 step601 (PivotSteps.append 12167 mask 113 1062 z602 z603 step602 (PivotSteps.append 12167 mask 126 936 z603 z604 step603 (PivotSteps.append 12167 mask 142 794 z604 z605 step604 (PivotSteps.append 12167 mask 168 626 z605 z606 step605 (PivotSteps.append 12167 mask 213 413 z606 z607 step606 (PivotSteps.append 12167 mask 324 89 z607 z608 step607 (PivotSteps.append 12167 mask 88 1 z608 z609 step608 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex12167

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness12167 : BoundedSquare 23 23 :=
  LiftTwo.bounded 23 23 Ex12167.P 12529 Ex12167.ops (by decide) (by decide) Ex12167.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness12167
