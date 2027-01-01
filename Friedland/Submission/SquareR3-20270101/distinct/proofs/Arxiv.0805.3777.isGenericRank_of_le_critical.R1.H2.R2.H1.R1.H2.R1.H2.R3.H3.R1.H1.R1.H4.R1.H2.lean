import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1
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

theorem verify_of_pass (a b c r : ℕ) (P : Array Point) (m op : ℕ)
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c)))
    (hp : pass (a*(b*c)) (geometric (a*(b*c)) (r*(a+(b+c)))) m
      (groupRows (a*(b*c)) (a+(b+c)) (row a b c P) r 0,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex8712
def P : Array Point := #[(61,5676555696,8070551433),(78,4951709134,3887098692),(27,2799986260,5570308202),(185,7994536531,5784945663),(102,8029469425,320983000),(123,7215732811,8417569000),(40,333960722,1948926396),(24,2653128614,5176950434),(18,3840060158,4194325247),(6,1254110416,1669155829),(103,1073945303,3258641812),(141,6866835224,7969202945),(235,682490311,1718235885),(75,2461403094,331546794),(205,1560468292,8228106779),(196,1953288142,7723869812),(16,5863449952,5866420413),(57,3454652978,4293187514),(134,4282878102,6081213288),(138,2454383807,7349696222),(93,6181861406,1907993575),(71,890074974,6994751426),(200,3936465558,4040343750),(45,487986606,2735623316),(212,267186447,8288211961),(28,3165912401,2055905002),(68,6852769923,4802514255),(55,4168776055,2397842299),(7,2604972790,5890989781),(213,2346040178,699309272),(165,2502527426,3035361899),(207,5675511327,1402542204),(67,152788988,3692904770),(241,7880622678,5405693427),(70,5552995045,8477236810),(50,4281677609,4315922798),(43,7093620277,724594628),(80,860116276,2783586851),(242,866607330,4814455812),(161,1884692596,476048498),(188,2112860460,7671757450),(96,940862000,2581259928),(23,1904827044,2260482071),(156,7075682266,2236452152),(87,6132512910,6060958465),(172,926509400,1260362438),(100,806208707,5279412370),(130,158080444,5069836758),(64,1088290521,8005600760),(46,2257766132,4302236528),(224,3317070234,4522254380),(122,6086547262,3898271621),(72,1123938168,6631793599),(226,1395924828,3904776521),(244,8121892670,7655577914),(77,5645806251,2440997862),(2,4796860018,8318221370),(217,2446881567,6471060027),(147,8429969460,6187980959),(181,7099441167,2651967813),(218,8035446191,1682794603),(131,7375972696,5375994359),(220,173960171,2564473897),(106,1664182536,8529358256),(109,1847297940,1460477811),(154,8288976382,1861438674),(74,6752997857,2601121490),(111,8350013190,7195734476),(116,710626283,2671973999),(42,5567156711,5520606149),(60,6318880681,4035224638),(79,8163433696,5143168049),(223,5648041555,3409752815),(12,6098806985,7193927164),(21,5219407465,3793478525),(182,7736942396,330975742),(119,3440717083,7068151532),(216,5748945205,3883876288),(203,5979375525,5710793305),(133,2131980714,1597270837),(137,7982667096,749999194),(166,5497905773,3793677058),(121,6991609783,2593169594),(88,821445007,6545250218),(38,5990619454,7535689972),(51,2660928930,4675966043),(247,7588435265,5836943863),(192,5452209975,7786327806),(52,3677836128,422615544),(163,3736964764,5078375708),(162,7249272290,4239293330),(113,6290307191,7133973326),(234,6322978986,8557795950),(48,6028957818,4625242263),(92,1676936809,8270847442),(112,3427440774,4236460806),(151,5202043986,5033792107),(83,673203882,6352817898),(143,6914936010,8101709233),(170,1105262835,5249189019),(158,5994843024,7673719015),(26,7601101584,2835811743),(239,5931713242,7957606534),(59,5249890507,2953903809),(177,4524322001,8078998460),(150,4084336612,5314737116),(255,4990328849,6398795720),(32,2612533840,949700989),(85,7810093886,1578903914),(206,6710336676,3202641562),(198,3368703513,6602338051),(118,8225871037,6570272497),(227,1888249449,6235794047),(11,339255833,3448216498),(178,7281803412,2174476705),(22,484972554,8458993539),(189,6703611882,1344867398),(84,5398565451,1882443806),(5,3324789306,2526018231),(155,177709694,1079254313),(139,4637232875,8149187769)]
def ops : ℕ := 0x10008003000000400180090014007002000a003000b003400f003801200440100050013006c0160054017006001a006401d007801f0073fff00800210098024008802700a002a008c02900d002500b802b00b402f00b003000c803600c403300e003700e403b00e803500f003e00fc04100f40400110042010c0460120045011c049fffc04c012804b013404e0148051013c0530160050015405601500570168059016c05c017405f018406301800660190062017806501a0069019c06b01a806cfffc07101b806f01b407301d007201c007501dc07601e007a01e407c01ec08101f407f020007e0214082020c08a0218084021c088022408b023408e023c08c0247fff0240093024809502500960264098026809b025c0a3027409c027c09e02840a402800a502880a702a40a802ac0ac02980ae02b40b102bc0aafffc0b302c00b402d40ba02c80b602dc0bb02f40b802f00b902f80bf03000c1031c0c303100c203180c503200cb03240ca03300cd03400ce034c0cf03480d4035c0d503600d6036c0d1fffc0dc03680d9037c0dd03780e403800e103880e503a40e3039c0eb03980ea03bc0e803d00ed03b80ec03c40f003e80f303d40f203dbfff03e00f703f00fd03e40fb04000ff03f81030404107041010204141060420109042810b043010e043410f0448110044411304501160454118045c11a046411b047c11d0470120048411efffc1230488124049412604b012704b812804a412a04ac12d04bc13304c013204d013104d413704d8138050413904ec13a04f013e04f7fff050013f0508143051814505101470530148052c14f052814d052415105381500550153054815705601550568156056415b058015c057815d057c16105881640594166059c163fffc16c05a816905a016f05ac16d05c417005d016e05c817305d417705e017605e817b05e417c05f4183060017e061018205fc1810618185062418b06341870623fff063018f064018a064419206381940654197064c19a066c1980658199067019d068419f06781a006881a306941a706981a806a41aa06901ae06b41ab06bc1b006c7fff06b01b206dc1b306d41ba06d01b806f01b906ec1b606fc1be07001c206f41c307181c407141c1071c1c907281d107201cb07301cd073bfff073c1d407481d007581d3075c1d907541d807681db07741de07701e407801e1077c1e507881e307981e8079c1e907b41ee07a81eb07b01ef07d01f007cc1f207c41f507dc1fc07e3fff07fc1fa07e41fb07f41f6080420407f82020814206080c2080824200081c20b083020a083820f083421708402190848211084c2140854218086821c086ffff085821d087c21e0880221088c2220890227089422608a022a08b822908b022d08bc22b08c423008d023208cc23908d423608dc23a08e023b08f023e08fc23dfffc2440900241090824609202430924247092c24d091424a093824c093c25109402520954253095025609602570970259096825b097c25e09742600987fff0988264098c265099826709a026b09a826c09a426d09bc27309c827009b827409c427609e427b09dc27509e827809f427c09f827f0a042860a0c2820a102850a00288fffc2890a2828b0a302870a3428e0a3c2920a402950a442960a5c2930a502980a6429f0a6829d0a702a00a8829b0a8c2a10a9029e0a942a60a9ffff0aa42ad0acc2aa0aa02ac0aac2b40ab82af0ac42b20ac02b60ad42b70ae82bb0ae02bf0ae42bc0b042bd0af82c20b102c00b182c50b1c2c30b242cb0b382c80b302ca0b342cffffc2d00b442d20b4c2d50b5c2d80b502d60b6c2d90b682de0b802dc0b742df0b842e40b942e20b8c2e60ba42e80b9c2eb0ba82ec0bb42ee0bc42f4fffc2ef0bc02f50be02f20bcc2fa0bec2f70be42fe0bf03000bf42ff0bd83020c183010c0c3050c1030a0c1c30c0c343080c4430b0c2430f0c483100c383130c543140c683170c67fff0c7031d0c603160c783230c6c31f0c803210c943220c903270ca03290c9832c0ca832d0cc832b0cb83330cbc3300cd83310cdc3390cd7fff0cd033b0ce033d0cf033a0d0033f0d0433e0d083450d0c3470d103460d2434c0d2834b0d2034f0d3434e0d403520d543540d443530d583570d603590d7035b0d6835d0d783610d88360fffc3660d9035f0d9c3630d9436b0da036a0da436d0db036f0dc036e0dc43720dd43730de43740dd83770de83780dec37c0df837d0e03fff0e183830dfc3810e0838d0e103850e1c3880e2438a0e3038b0e3c3920e383930e403950e7039d0e443a20e583a00e7839f0e843a30e943a60e903a90e9c3aa0ea03ab0ec03ac0eb83ad0ec7fff0ebc3b20ed83b30ed444111143b711084481110447110c44a112c449111844d113044e114044f1154452116c458114c4511150456fffc457116845c116445d1178460118c46411a445f1198462119446711bc46a11a046b11b046e11b447011c447211d447711d047611cc47911e047b11e847c11f447e12043bcfffc480121448311fc4841220489122c487121848a123048d1238490123c4911258492124c49412604951270497126c49a126449d12784a0127ffff12844a612904a512884a712a44ad12ac4a812b04b012a84ae12c44b312c84af12d44b712d84b412ec4be12e04bc12f44bf12e44ba13044c0130c4c213184c813144cc131c3b8fffc4ca13244cb0ed04cd13384d0133c4d113484d413544d6134c4d713604e313644da136c4dc13804dd13784df13884e413a44e613844e713a83b9fffc4eb13b04ed13b84ef13a04f113c84f013d04f313dc4f613d44fa13ec4f814004f913f04fd14044ff13f850914085031410505141c508142850b143450e143c51114403befffc5121430514144c5171458518145451a146451d147851c147c51b14805251484523148852614b052b149052914a852814b852f14c452d14c3fff14d453314e453414d853714c853814e853d14ec54014f053e14fc54115085471510546152c54c150c54a1514549153454f154054e1548551154c5541554556155c55915603bd156bfff157455c156c55e157c5611580562158c567159856415a056515ac56a15b456c15b857015d056f15c857515d857315c457915e057b15ebfff15f457715f0581160057e161057f1618582160c588161c58e1624585162c58d1630590164458f164c595165c59216505981658599167459c166859b16785a1167c5a0168c3c5fffc5a716885a916945a416a05aa16985ac16b45ae16c05b116bc5b216cc5b516d85b716e05b416e45ba17005bb16f05be16fc5bd17085c1170ffff17105c617145ca171c5ce17245cb17205d1173c5cd17545d417405d317485d6175c5d817685db17645dc17785dd177c5e017845e817885e317b05e717945e617ac5e417a43c40f03fff17bc5ea17b85f017c45f317d05f617c85f517dc5fa17e05f917f45fb17f05fe1808603180460017fc60418146061820609181c60d1833fff0efc60f182c616185060a18486101860613185c61918686111870615187861d186c623187c62718846221880625189062618a862818ac62918b863318b463118b063018d03c6fffc63718c863518d863818e863b18e463c18f463f18f86401908643191c644190464619246521914648192864b193064d193864f19446531953fff19586551960657196465b196865c198065d197c65e19906611998662198c665199c66819a866d19bc66919b866b19b067219c067319d467719d067619e467819ec67e19e83c1fffc67d1a006821a1467f19f06861a046831a106871a3868a1a246881a2c68d1a3068f1a446961a406931a5c6951a506981a706991a7469a1a7c69e1a83fff1a6c6a11a986a41a886a31aa06a91a9c6a51aac6aa1ab06af1ab46ae1ac46b01ac86b41ad86b51ae06b91b186b71af46ba1af06bb1b006c11b086c31b106c91b143c2fffc6bf1af86ca1b1c6cf1b206cb1b306cd1b386d01b546d11b4c6d21b586d71b646da1b6c6d81b786df1b8c6e21b806dc1b906dd1b846e61b97fff1ba46ea1ba06ec1b9c6ed1bac6ee1bbc6f41bc06f71bc46f31bc86fc1be86f61be06fb1bf86f91bfc7021c046fd1c107031c187001c147071c207091c3070e1c2870d1c3c3c3fffc7111c2c7101c487131c507181c5c7191c6871b1c7071d1c5471f1c887261c8071e1c907211c947271c8c72a1ca072b1ca472e1cb072f1cc87301cb4736fffc7351ccc7311ce073a1cec73e1cd073f1cf07401ce47421d0473d1d0c74a1d107451d1c7461d247511d3874c1d2c7481d4874d1d3c7501d507551d4c75b1d583c7fffc75c1d5c75e1d7475a1d8075f1d647611d907621d8c7671d947661da07691dc076a1db076b1dc876e1dbc7711dcc76d1dd47741dd87781debfff1ddc77d1dec77c1df87801e087831e0477f1e187841e147871e2078a1e307891e2c78d1e4478e1e3c7901e5c7931e487951e507991e6079b1e7479c1e7879f1e847a31e803c80f37fff1e887a71e907a91e947aa1eb07a61eac7b11eb47a81eb87af1ec08821ed07b222108831ee0888221888a221c885222488b223089022343cbfffc88f2244893225089222608952238896226489d226889b225c8a122a089f22708a5228c8a722788ab22a88ac22908a622a48ad22b88af22c08b122c88b322d88b41ecc3c9fffc8b70f388b922d48b822ec8ba22f08c022fc8bd22f88c423208c523188c723088cb23248cc23288cd23388cf23448d023548db23488d723503cc2363fff234c8d623648da23748dc23788df23848e023948e323a08e923988e723a88ec23ac8ed23b88f323bc8f023c48f523c88f423d88f723e48fb23f88f823f48ff1ed43cafffc8fc24009071ed88fa1edc90124089042428908242c906242490d243c90e2430912244c9112440914245c918245891b24709152474919246bfff1ee47bc2478921247c920249c92324a0922249492924a892c24b492b24b892f24d493324c093124dc93224d893424e093b24e493e24e893d24f0943250093f25089411ef83d0fffc9460f44944252494a252094d253094b253894f255095125489552540953256c9572564958255895a257495c258895e257c96025b09612593fff258c9670f3c96525ac96925b496a25b896f25dc97125c897025e897325d497625e097b25e497c25d097e25fc97d2604982262098626009832614984262898b26309901ee83defffc98f263498e26489912658993265c9942654998266899c267499b26789a3266499f26949a126889a426809a626b49ab26b89a926c09a726b3fff26c49af26d89b226d49b826cc9b426ec9b726e89b926f89c226f09bd26fc9c327009c527049c4271c9c627209ca27309cd27409ce27449d2273c9d327549d427589d71f083df0f83fff27649d81e589da276c9dd27709df27789e027a49e4278c9e227849e527989ef279c9eb27a09f027b49ee27d89f127c89f527cc9f727e3fff0f8c7bd27d09f927e89fc27f89fd27ec9ff2804a00280ca022810a072820a052818a0a2824a0c283ca102844a0e284ca142858a152860a12286ca172870a192878a1a1efc3e1fffca1f2880a231f00a212874a222890a25289ca2a2898a2828a4a2d28bca3128aca3028c8a3428cca352900a3628e0a3928f4a372904a3b28e8a44fffc7c828f8a46290ca3c2920a3f2928a45291ca422938a4b2924a502930a552948a51294ca54295ca562964a582968a5e2974a5f2980a5b298ca5c2984a622990a651f103e229a47c1299ca6bfffca6c2998a6a29b4a6829c8a6f29dca7129d8a7329d4a7429e4a7b29f0a7a29f4a8129f8a782a00a832a10a7f2a08a872a14a86fffca881f14a892a40a8a2a38a8c2a48a8b2a34a932a50a952a58a972a64a9b2a68a9c2a74a982a78aa22a90aa12a7caa32a80aa52aa0aa62a9caaa2aa4aab2ab0aad1f0c3e4fffcaae2ad4ab12abcab42adcab32ad8ab82ae4abd2aecabf2af0abe2b04aba2b10ac22b0cac52b18ac02b1cac92b2caca2b34acf2b20ace2b5bfff2b30ad42b40ad22b60ad52b64ada2b74adc2b5cade2b6cadf2b94ae32b88ae02b84ae42b98ae82ba4aeb2b9caec2ba8aed2bb8aef2bc4af32bd8af52bc0af72be0afa1f243e6fffc7c62becaf92bfcafd2bf8b002bf0b042c0cb012c08b052c18b072c20b092c2cb0d2c38b0a2c3cb112c40b0c2c48b162c50b1b2c5cb192c6bfff2c7cb181f28b1d2c80b212c8cb1c2c98b222c94b1e2c90b282c9cb2c2ca4b2a2cbcb2b2cd4b2d2cb8b302cc8b332cc4b372ce0b3a2cf8b392cecb3c2cf4b412cfcb421f2c3e5fffcb402d0cb450fa4b442d1cb4a2d18b482d2cb492d34b4c2d48b532d38b4f2d40b562d64b512d50b5b2d68b5c2d84b582d74b5f2d78b642d80b65fffc3ec2d8cb662d88b6a2d9cb6b2da0b692db0b6d2db8b6f2dc0b712dc8b732dd0b7a2de4b7e2dd4b802ddcb7f2df4b7b2df0b812e08b842e14b872e0cb862e20b891f343e7fffcb8d2e30b8a2e38b902e3cb922e6cb8b2e68b932e70b9d2e7cb9e2e80ba22e8cba12e90ba62e9cba52ea0baa2ea4bab2eb4bae2ebccc33313fff3318cc73320cca3314ccb3324ccc3334cd13340cce3348cd3333ccd43354cd63360cdc335ccda336ccd93380cdd3378ce23398cdf3384ce93390ce5339ccec33a0bb41f1c3eafffcceb2eb0cea33b4cee33bccf133cccf033c8cf433e0cf533dccf633f0cfa33e4cfd33eccfe33fcd003404d07340cd023418d053420d093428bb0342cd0efffcd0c343cd0d3440d163444d123450d15344cd173460d1a3470d19347cd1b3478d203484d1d3488d243498d2734a8d2334b4d2934a0d2b34b0d2e34bcbbc1f303d51f3ffff1f38d3034ccd3134c8d3434d4d3634dcd3b34e0d3c34e8d393500d3e350cd3d3504d453508d3f3510d49351cd483534d4e3528d4c3543fff1f40d4f352cd511f44d553558d533560d593548d573568d5c3550d5b3574d5e357cd603588d613590d633598d6535a8d6835a4d6b35b0d6e35bcd6d35c4d7035c8bb71f583ed35d7fff1f54d732efcd7735d0d7935e0d7a35d8d7c35ecd7d35f8d7f3600d813610d82361cd833628d853618d8c362cd8f3624d933634d95364bfff1f48bbb3640d8e365cd913650d983658d9a3670d9b3664d9e3674d9f3688da13680da536b4da436acda636a0da336b0daa369cdae36bcdb136ccdb036d0dbb36d8bbe1f883eb1f74db52ec7fff36c8db936dcdb836f0dbd36e8dbe36fcdc03704dc2370cdc43718dc5371cdc83724dcb3734dd0373cdcc3738dd1374cdd8374bfff1f4cbbd3758dd93750dd73768dd53774dde3780ddc376cde43798de5377cde13788de8379cde9378cdea37b0dee37c0ded37c4df337d4df737bcdf237d0df937d8bc11f7c3ef1f98df8fffcbc22f10dfa37f0dfe37ece033808dfd3810e003804e05381ce0637fce083824e0a382ce0e3834e143840e11383ce123858e133854bc01f83fff3860e1b2f0ce173868e193878e1c3880e22387ce1d388ce213890e283894e293898e2b389ce2e38a8e2c38bce3038c4e3638c8e3b38d0e3338f8e3938e0bc51f8c3e8fffc7de2f1ce372f20e3c38d4e3a3904e3d38fce403908e433910e453918e473920e493928e4c3948e4f392ce503934e54394ce583954e593947fff1f84bc92f28e56396ce573968e5c3974e5e3980e663984e5f3988e6439a4e673994e6339a0e7139b4e6a39ace6c39b8e7239c0e7439cce7539d8e7739e8e7939ecbcb1f903ff0fcbfff1f9cbc62f34e7d39e0e7c39fce7e3a04e823a0ce803a10e863a14e8f3a1ce8a3a2ce893a30e883a38e993a44e923a4ce943a34e973a57fff1000e963a687e52f30bd23a6ce983a74e9c3a7ce9e3a84ea03a88ea53a8cea43a9cea83aa4ea63aa8eab3ab0ead3abceb33ab8eb23ac0eb53ad0eb83adceb63ae4bcf1fa43eefffc7e83afcebb3ae8ebc3af4ebe3b0cec03b24ec43b08ec73b04ec63b20ec53b2ceca3b34ece3b30ed13b54ed03b3ced33b50ed63b68ed83b6ced7fffced91fa8edc3b74edf3b80ede3b84ee33b94ee93b88ee43b98eea3b9ceeb3bb0ee83bb8eef3bc0ef43bb4ef13bd4ef23bd8ef83be4eff3bdcefb3c10efe3be8bdc1fac4033c047ee3c00efdfffcefc3c08f053c0cf063c20f093c1cf0a3c2cf0d3c30f0f3c40f173c38f123c58f113c4cf193c54f183c70f1a3c6cf1e3c77fff3c807ed3c90f223c7cf213c94f233ca0f2b3ca4f263ca8f273cb8f2c3cbcf2d3cc0f323cd0f313cccf383cfcf3a3ce4f363cecf3c3cdcf3d3cf8f423d00f413d10bd01fbc4212f7bfff1fb0f452f44f473d0cf463d2cf483d24f4d3d38f543d28f503d30f4f3d44f553d48f593d4cf573d70f583d74f5b3d7cf613d78f5a3d8ffff2f747f03d80bdf3d88f653d98f693d90f673da0f6a3db0f6f3dc4f6e3dc0f6b3db4f783dd0f733df4f763de8f723dd4f793decf7c3df8f823e04f7f3e00f843e0cbe01fc4401fffcf853e1cf8c3e20f863e34f893e28f8b3e38f8f3e40f923e44f933e58f953e50f9b3e5cf9c3e64f9a3e74f9e3e80f9f3e84fa33e98fa23e97fff3e90fa73ea4faa3ea0fab3eb4faf3eb0fae3e60f773d58f353c50ef33b48eb13a40e6f3938e2d3830deb3728da93620d673518d253410ce33ec0fb23ed4fb13ed0be21fc84022f87fff1ff8be33eccfb73eecfb83ed8fbc3ee8fbd3efcfc03f04fc33f10fbe3f14fc63f08fc73f34fc83f2cfc93f28fcc3f3cfd03f44fce3f4bfff2f90fd43f4cbe61f5cfd53f5cfda3f60fdb3f70fd93f78fe13f94fdd3f7cfe03f90fe93f88fe63f8cfe73fa0fea3fb0feb3fb4fef3fc0ff93fb8ff33fc4ff23fd4be51fd4406fffc4071fd0be82f9cbce3fd0ffa3fd8ff83fdcffd3ff8ffb400d0003ff0fff40050044015002402100a4035007401900b403900c4049009403ffff10108022fa8bb340410142fb501340590184045015407501e406501f405d021408102244151064411108441d109442d10e442910d443d10c44451134441115408cbeb1ffc4220f4bfff40911144094be94449116445d118446911b446511c447d121449d128449912944a912b44b112d44bd13244d1130449512e44c513344e3fff2fb91360f5102644dd02744d513a44f513944ed14044f114245191494521147452914b453114e4535150454514f454d154455d1564555152457515c456915840a0bf02004420fffcbf220004052fb115b458d161456515e459d16c45a916845c116b45b516e45bd17245cd17545c517845e917445a517945f117745d917b4623fff1020b9145f47f32fc517e461117f462d1824629189463118d4641193463d18e4645192465d1944655196466519b4671198467519f46691a0469519e46a51ad40a4bf4201442440b3fff40b91ac46ad1aa468d1af46c11ae46cd1b146c91b446d91b546e91b746e11bb46f91b946f11bd47011bf47111c147191cb47351ca473902b40a91d3fffd1cc47451d0473d1d247511d547591d747611da47651db47751dc47811df47851de47891e747951ee47c91eb47b51ec47bd1f047c51f347d11f540c0bf3200c3d7fffd03120191f640b502f2fbd03247f11f947e11fa47dd1fd47ed1fe48051ff48092034841200481920c483920d48212164845214483d215484bfff484c80440cd036307d03448610354865217487121b487921a488521d4881222487d223489122748a522e48b522f48c123148d523348e123248d923a48dd23440e4bf520244231fdbfff2fd903a1094c1e40f9041410103f48f123d48e523b48f9241490d24048fd2424929245491124f494524e4949256494d25049212544957fff10248073080bfe4109259406d0434111046496125b495d25d4971263497925a49892604991261497d2694999270499526f49c526b49cd27549c927649d12774114c21202840a411cbb2fffd27949e127a49f527b49f127f4a0127e4a052824a0d2854a1d2864a1128a4a4128c4a512914a492934a552964a5d2984a692994a73fff4a6cbb54a7d0484a892a04a792a14a752a44a8d2a64a952a74aad2ad4aa12b24ac52b34ad52b64ad12b84ae52b74aed2ba4af12c04af52c14af92c24afd2c4418cbff20204263001049fffd2c6413504a412d2c54b1d2c94b0d2d24b392cc4b4d2d44b552d64b5d2c84b612da4b712db4b652dd4b812de4b852e54b8d2e24b9104c4b7ffff418104e2ff50514ba92e74b992e84bbd2e94bb52f74bd12f34bd52f64be93004be12ff4be52fc4bed2fe4c052fd4c0d3024c113064c1d3084c293054188c22202c3f5fffd05f4185309419130b41a13144c593104c5530e4c5d3184c7931b4c6531d4c7131f4c693214c8132355153254c895495535324551956855290674c9bfff4199065413d3274ca13294cad32c4cbd32a4cd93354ce13374ce533a4cf533b4cf133f4d013414d0d33e559d54755a956655a5548553934255b934441a4c2320303f02e53fff30050504d150384d1d34655315515549348553d54b554155355515565555558555d55a556555b558156d557156c55bd57155c1dc855acc252e613574d5906afffd0374d255724d2d57455cd57555dd57655e957855ed58855f15795605589561d58c563558e562d58f5641dc9772958a7739592564534a4154c031f68394fffd06c10a0c284d355934d3106d55f5594565559856695975659599567159b567559e56895a856a95a956addc756b95ac56c5dea77adde877a7fff309906b41b935c0e655b04d695ad56cd5b456bd5b256d95b556e95b956e15b756ed5bd56f15c356fd5be57255cd5729e4b77b1e0977b5dcc78295cf573135d41c4c24203c42a204135bfffd0824d650704d615cb57395d2574535f57415d557595d4574d5d757655db57695dc57615dd5781e0b577ddef7835e0c7839e1078abfff208135e4d810a2414936157795e44d8d5ea57ad5ec57bd5ed57b95f057c55f257cd5f457d55f857dd5f957e9dcb57ede2c78ade1177c1dcf78c55fd57d937841bcc29207c42741cbfff4d893654d990e557f15ff57f9601580160c582d605583560f5841611584960e584d614585561678b5e2e5861e2f793de327931e4d794bfff4da50a44d9d6174da103b586561a587161b587961f587562c5889620588562e58c162658b5e53794163258bde4e58d9e5578d1e1377c9dd179b163358d136c4200c272084429fffd0834de93644db56314ddd63758d563c58e163958e963b58f963d58fd6415901642590d65079b964d79b5e6f591de7079cde7179d1e767a37fff4ded0a34dfd6544de564f4df1651595964e595d6595955652596165c597965a594d65b5975e8f7a4565f5981e9279c9e5178c1e0f77b9dcd7a39663599137d4294c2b208842cfffd37e42a50754e013814e15661598966e59bd67159c967059cd67559d167659dd67959f567a7a4d9877a41eb07abdeb37ab9eb17ac9eb57ad9382fffd3834e11073415d68259f96814e2167859f167b59fd68f5a016835a1568466196895a41eb47bc96997ae1e9579e5e5878dde1677d5dd47bc59885a45386431cc05209440dfffc80d1fe081220988231fdc827209082920a082a20b082f20b4843210084121088452118844212086a211c868219c8662128864218c8622187fff212482e20387f91f507bb1e687791d607371c586f51b506b31a48671194062f18385ed17305ab1628569152052714184e513104a312084617a5198a5a5538b4308c4021a442b30abfff20c4fb930bd08141d10844e3d0764d493875a496945a5d6985a5969b5a696935a7969c5a7598966396a0669d98f66b19aa66a19a966bbfff2ed882b3011078414d3984285389430d0884e656685a7d6a25a8d6a15a996a45ac16b15ac96b35ad56bb5add6b4662d6b866b59af66ad9907bc19c95ad938a438cca2219442efffcc2c328d39a4e6d6b94e716ba5af56bc5b056be5b096c45b0d6c55afd9b16631e9a672d9c87a5d9ca7aedef47bd9efa7bcdef87c45f147c5bfff4e8139d30c139f5b196d42f596c75b4d6d15b556d75b496d65b619b767316d966599ce7bd5ef77be59d27adde9679d5e5478cde1277c5dd07c4da0a5b6d3a143acca421b042f20c3fff429d3a34da96dc5b696df5b756de5b856e05b899cd5b959d05b8da0d6745edc67a59eb7b65ed87b5ded67b55ed47b4ded27b45ed07b3d39e2137fff421536e5b916e75ba16f25bd56f65be56f35bd16f75be16fa5bf16fe5bedf197c69f127bed6fd7ae5e9879dde5678d5e1477cddd27b699cf5c053a542a0c2d20d43f1fffcbb9406908620c90ab4cc50a64dad0aa4dc56c05a956e65bfd70067a97175c1d7035c4d71567b19b067b99ed67c19ef67e59f1682da0c6a38c3f212ffff421d0e641513ab40713a643157164e917195c5171a5c6171d5c6d71f5c7172666499b368ad9d466359f2683da1467dd9d666d59947c5da2f5c853a242d8c0220cc3f3103bfff4ea53a84e9d3b95c797055c817235c897245ca17255ca57346761735686173967cd73667d5a136849a116841a2d6839a2c68b9a1668c3fff102d3ae4ee97024efd7275cf17384eed7375ce973b5d0573e5d0d73d66c974266459f4674da156869a3368c5a3968d9a1967e19d766d99957c55a375d013bc4390ca521b442dfffd74442b13bd4ef974a5d6173f5d1d7465d157566931a3568c9a3a6935a5068edf1b6bc5f187c79f1c7cd1f327cd5f337cd9f3a7ce1f397dd13c0fffd75542253c15d5d75a5d6575d5d6d9995d7d9ba68759db67f1a3e68d1a4e6945f547cf5f1d7bf1edb7ae9e9979e1e5778d9e1577d1dd37de1a525d813c34310c2e2138410fffc84c2e54b964ea96aa4eb13af4ec17095c2172a5c1974b5c117625d8575c5d8d75e5d917765d957665da97685ded7795ddd77c5df577a5de0ca9fffd3c64f107fd30193c24f1d7805df977f5e057835e157845e1d7695d2172b5c296e95b216a75a19665591162358095e1570159f55f955d7d4da575e093c84328c31214040ffffc8342f4cbd42f54fd64dcd38c5e210774e3570d5cb9a535e197896951a4f69619936955a5669bda5c69b5a8f69c9a916a49a936a41a956a5cca72f5ffff31090e81f653c54f796ec43217974f6978a5e6578b6969aaf6a51ab26cd5ab16ac1ab56acda9869c1a5d68f1a1b67e99d966e19977d55ad25e613c942b8c0a20e03f4fffd056301d05c4f3579b5e7179a5e79a715e319b469b9ab76a75a996a59af46bc9efd7cf9f577cf1f5b7cfdf587d59f377dd5f597d69f777ed90e731050cb4ff179ffffd79d5e817a169cdab46b41af36bd57d96bddafa6bd9b127dd9f5f7cedf217c01edf7af9e9d79f1e5b78e9e1977e1dd77dfdb965e8d3ca4164c081f60397fffc8132f617a720513cb5e897a55e997a85e917ab5ea9a5f5eb1a756a7da5b6af5a176aedaba6ae5ab86af9ab66be1afb6be5b576ccdb5470688705ea4836fffd76730257b95ee97bc4f7174c5efd7bb67d97da68e17dc6755a596a6dafc6c05abc6afda9e69d9a5e68f5a1c67ed9da66e59987d71b565ef53ce423cc4420443d34f6d08bfffd3e342317be5f0d7df69ddac25f05ad36b45ac16b61ac07d09ad46b55f5d7de5f7a7dedf7d7df1f7e7e6df9a7e65f987e5df967e553dd433d0adfffd78d4f897db5fe97fb69e1ad66bf5b346dd9b136d61b5a7eddb977e01f627d05f207bfdede7af5e9c79ede5a78e5e1877dddd67e71bb85f753e14238c4520583d8fffcca641e53df4f913fd4e4978e5f013fe50717915f15ada69eda9c6e99ade6bf9b006c09aff6cd9b376e61b556ce1b596e69b5c6e65b9b6e7bfff4e393e0311d07b4eb53fb50017b84fa57fc5f89b036e717e16eddba76dd5b5b6ce5b156c15adc6b0da9a69e5a6068fda1e67f59dc66ed99a7e81bda606d43f43a8cac21c44305077fff51013ff5f797e05f8d8206c5db146c59b186c69b1c6c6db1d7d8df9d6c79fa47e95f5e7ee1fb97ee9fbc7eedfbf7ef5fda7f65fd87f5ffff5085406507d7e45f9d7fd6001adb69e9b776c7db3c6d91bb96f65bbb7f01f9e7e05f607d01f1f7bf9edd7af1e9b79e9e5978e1e1777d9dd57f6dbba5ff944143bccb221ac43130cbfff303d3cf416135042290904f313e54f413e64f9d3ee4fa140c4fa93eb5009401501140d5015407500d40850294205079422509143d5094caa302ffff423507a431940950f942350393ec4f453b24e453704d3d32e4c352ec4b2d2aa4a25268491d22648151e4470d1a2460516044fd11e7e09bfb60f540b42c0c4a20dc3f65043fff31197c4310d7c75f217c95f097ca5f397c66b75aa16a81ae16b81adf6cedb046cfdb3e6cf5ad96d01ad76de1bdb6f71bf96ff1bfd706ccab5d3cc0cfffd76b510d7ad5fa181e5fa57ff60f1c1c6fe9bdd6ef1b9d6de9b5f6ce9b196c29ae96b21aa269d1a656911a2368099e1670199f7e7dca160fd413424cc49205c3d6fffcc4b5f2d442511583e611dae46efdb416f01bbd6ef9bc26f0dbc17ef9fc17e8dfa27e85fdc7f85fdd7f7dfc37f79fe07f8dffb7f89ff97fe0cae509bfff6105801511181c69f1b426f11b7b6c81ba06ff9c1d6f61fe67f09fa77e0df617d11f237c09ee17b01e9f79f9e5d78f1e1b77e9dd97fe9c9e610944642bcc4820e43f750a4c4f5f957cffffdb9f5f99ba26e85ba46e8dba86ea5ba57d95baf7f91f867f15ffd7ff20247ff9fff8002020807e01e807601c806e01a80654473037fff607d81d69f98036de5b446d79c1f6c85bc5700dc9f8005fe77f11fa67e15f647d0df227c05ee07afde9e79f5e5c78ede1a77e5dd88089bde610d45e42c4c4d20e83f9fffd821206542e611185d6101a7d6a0184969fd8236a05a867f21fc77e120037f96004800a00580860238096027809a03f80fa03d80f203b80e886f5fa97ccfffd427602dca060958486d75b7c6015c206f7e0288021fe87f19fa87e1df667d15f247c0dee27b05ea079fde5e78f5e1c77eddda8105bff618545f4244c5020543d95183fff4251461519d4485eb9aa75ebd46251957b26d1dae36b89b656d0db636d89b616d81b686dfdb676d99be2720dc217205c1e71fdc7e71f50e950a1411fffd3d34ed54496091ca350ad8456135c237001be16f19bb06df9b6d6d15b246c2daea6b25aa86a1da666915a24680d9e267059a08101c806181463425cc5220603dc5130ca821bbfff51296cb512d3ef5db576c6009749608982660a988f60ad85e60a5828609d8896119887621984b617d8836209881620187f61fbfff4f5188450a87fa30dd44d5205863613982f60117eb5f357b05e3d76e5d3572c5c2d6ea5b256a85a1d6665915624580d5e257055a055fd55e8109ca2622146443b8cad21d4432fffcbfb40f139440f577050b57ec5fc57ef601d80860b182e60b584a613d8066189885622988d622d88c629d88e62458a4628d8a262858a0627d0ecfffd92342494695208bf96241864613183060257ed5f4d7b35e497715d4172f5c396ed5b316ab5a29669592162758195e557115a3560956180adc24629942f4324c4e213c411fffc85510ccbda42d17d16cb1b235fc90b94ecd7d06c99b257011bc86c89c017015c06711dc467115c02710dc427021c4070fdc3e70f5c3c70effff21490b20f690cd303944e6141ca572118656491c22701dbe06f1dbac6df5b6a6d19b286c1dae66b15aa46a0da626905a2067fd9de66f599c8115c4462a147f43b4cb021cc436fffd8a5519989262a98a96495b806e159276d25b6e6e06006802a00980a604380b2068811a04a812e04781260628186060817e05e817605c816ffff5fb980c51a98ac6145c41624d8676e09c896f91c26813202a801dfe97f25fa97e21f677d19f257c11ee37b09ea17a01e5f78f9e1d77f1ddb8191ca6649948043c0cb421d04343047fff304105b41698136e3db2b60294686e2d80d6e25b886e1db866f25b846e0db8e7121baa6f29c657191c497189c617181c5f7179c5d7170caf433146c314d0f2fffd8666265ca77221929712dc257025be36f31bab6e29b696d21b276c19ae56b11aa36a09a616901a1f67f99dd66f199b818dc6362b54834174c121f6c39a21dccb6fffd0f55fc13ed4f59bcb6d31bd06f35be57f29fea819606781a606681be06a8222087821a0858212083820a081820207f81fa07d81f3fff314483b42cd3f05049ca471298106f9dc8c70a6071813602d802dfeb7f31fab7e29f697d21f277c19ee57b11ea37a09e617901e1f77f9ddd822dc665fd148543e0cb121c843551b7fff62b97f56f99be961a9bd16fadbea7fb5be8814208f822606c81ae08c811208a823612c823a12a824a128849e1268496124848e122848546bfffd83161b1c0c6d358b1709dc677135c85824206d813a02e8031fec7f2dfaa7e25f687d1df267c15ee47b0dea27a05e6078fde1e77f5ddc84a5ca864a14884340c13214441410553f262affff6fb53f14fddbec70a1c2a803a00d81c206e83420cf82460cd81220cb832a0c983220c7831a0c583120c3830a0c183020bf82f9c0efffd43051bd40f0e6212b71a980e70b1c87824e0728146030803dfee7f35fac7e2df6a7d25f287c1dee67b15ea47a0de627905e2077fddde8331ca964a94864338c34214c412fffcc1a1030c332fe0bf73060c1530d4c143154c963158c54324cc573244c90323cc4c3234c8c322cc8a3224c88321cc5c3214c84320cc823204cb3fffc3f83160c36305cbfc2f6cbba2e64b782d5cb362c54af42b4cab22a44a70293ca2e28349ec272c9aa2624968251c92624148e4230c8a284b5c8264ad4704354c8e215c416434bfff425542c60598154fd18366049811614980f61518686155894614d8b0615d8af62c990d643190b642990964219076419905641190364090f3fffd92c426143252118b4625d86b615983260517f35f497b15e4176f5d3972d5c316eb5b296a95a21667591962558115e357095a1560155f84b9cac64414714344c862160417fffc878434d3f543d986d6fb9c3361a583470c1c2f7029c2d70b9c2b71a1c6b722dccc7141cca7325c86731dcc67315cc4730dcc27305cc072fffff4351487206d09664b586f6445cab723dc69713dc35702dbf26f49bb16e41b6f6d39b2d6c31aeb6b29aa96a21a676919a2568119e367099a18339ccd62d945043c4cb721d843730e107cfffd43141fd44f5150c5e5145475514947351c947451d947951b947b51e148a52254ab52354a952a14a752994a552914a352894a152810f4fffd0b8316cc395239477514d43350513f34f493b14e4136f4d3932d4c312eb4b292a94a21267491922548111e347091a1460115f44f911d84bdc8a64c14ad435cc922158418fffd4345f514356fc5c4e5241c4c71460d280be04f84520d1844a111834e10f843a10d843210b842a1098422107841a1058412103840a1018401cad506143652bdc6cfffe1386fcd90f8351c92825a07581520338049ff17f41faf7e39f6d7d31f2b7c29ee97b21ea77a19e657911e237809de18441cc861b948b4178c1d1f7039b50e7fff306548c616187361c587661c18956359898635189663498d162698cf63398cd63318cb63298c963218c763198c563118c363098c16301455523d9336457fff30598b7626d8726165833605d7f65f557b45e4d7725d457305c3d6ee5b356ac5a2d66a5925628581d5e657155a4560d56284c1cce63554b041f8c3b1ff03bb325ffff63610d8704dc0d8455c0f704a0d584c6117855a13b8552153854a151854214f853a14d853214b852a1498522147851a14585121438509c34fffcc3d42f1c707236132844d8d08359ccf8252073814a0318041fef7f39fad7e31f6b7d29f297c21ee77b19ea57a11e637909e217801ddf8555cae64494924374c98216c41afffd09950dd8384271c567155c5462d587471bdcb371c5c9071b9c8e73c1cb07345ced72a9ccb73a9ce97351ce77399ce57391ce37389ce173810f743654acfffd87a64bd8b37349cb17255c72714dc327045bf06f3dbae6e35b6c6d2db2a6c25ae86b1daa66a15a64690da2268059e066fd99e84d1ce864394944268c5a20743dd60dd4aefffd8b952d1cec73adc7573b98b8745dd167455d14744dd127445d10743dd0e7435d0c742dd0a7425d08741dd067415d04740dd027407fff524541561dd83564b9cef7341caf7245c6d7165c38705dbf66f55bb46e4db726d45b306c3daee6b35aac6a2da6a6925a28681d9e667159a48565d19644d4aa43eccba21e4438fffd0b732518d97259c7482ddc9782d60b482ce0b282c60b082be0ae82b60ac82ae0aa82a60a8829e0a682960a4828e0a282860a0827e09e8274cb5fffd0b5634dcf1856a1358459cb28365cd3825e0768156034804dff27f45fb07e3df6e7d35f2c7c2deea7b25ea87a1de667915e24780dde282e1c9364c54934358c952150413fffd0da726d914705211b8361c77846213684ce1db857613785621d7875a1d587521d3874a1d187421cf873a1cd87321cb872a1c987221c787190fafffd9327355c76856e13a8465cb4835e0b68256074814e0328045ff07f3dfae7e35f6c7d2df2a7c25ee87b1dea67a15e64790de227805de08761cf2645d4b1437cc99217441c327bfff51618bc61d5878636d8ba6461916647193564d9957655995565519536549951654194f653994d653194b6529949652194765199456510cbdfffd934646545763758bb627587c616d83a60657f85f5d7b65e557745d4d7325c456f05b3d6ae5a3566c592d62a58255e8571d5a656155648769cf465654b24370c9a2168419fffc87c43f949743e541652cd4b552e149952d953952dd53754d953554d153354c953154c152f54b952d54b152b54a952954a152754995255493fff21650db426d4b9525547a5165438505d3f64f553b44e4d3724d453304c3d2ee4b352ac4a2d26a4925228481d1e647151a4460d16245051208771d1c637d53b43f0cbb21e8439fffdc7a61e509d72620fa83e60f883de0f683d60f483ce0f283c60f083be0ee83b60ec83ae0ea83a60e8839e0e683960e4838e0e283860e0837dcd78777fff4281cb6855e139846991b836a0b98262077815a0358051ff37f49fb17e41f6f7d39f2d7c31eeb7b29ea97a21e677919e257811de383edcf864dd49842e8c5f20f03fbfffdcf564edcb784f215e85f617c85ee17a85e617885de17685d617485ce17285c617085be16e85b616c85ae16a85a6168859e1668596164858dcb88767fff6475cd9857e13d84760fc836e0ba8266078815e0368055ff47f4dfb27e45f707d3df2e7c35eec7b2deaa7a25e68791de267815de485f9cf364e14ba42ecc3e20fc3fe6368c9b72f1958fffdcb973e5cd874698d773d9d1b74d9d3574d1d3374c9d3174c1d2f74b9d2d74b1d2b74a9d2974a1d277499d257491d237488cb8fffd8dc64699397461cf77359cb57251c737149c317041bef6f39bad6e31b6b6d29b296c21ae76b19aa56a11a636909a2168019df66f999d8781d39656d4964378c9c217041b74f1d37fffe180868219f867a19d867219b866a1998662197865a1958652193864a191864218f863a18d863218b862a1898622187861a1858611cda877dcfefffe17f857213e847a0fd83720bb826a07981620378059ff57f51fb37e49f717d41f2f7c39eed7b31eab7a29e697921e277819de58689d3864794bc4278c5920683dbfffd93a84fe16087061a186fe1be86f61bc86ee1ba86e61b886de1b686d61b486ce1b286c61b086be1ae86b61ac86ae1aa86a61a8869e1a68697fff877993e868e1828586140847e0fe83760bc826e07a8166038805dff67f55fb47e4df727d45f307c3deee7b35eac7a2de6a7925e28781dde68709cfb65715384400cb921f843b515bfff747d91f0fe9d3a7575d5c756dd5a7565d58755dd567555d54754dd527545d50753dd4e7535d4c752dd4a7525d48751dd467515d44750c43d6487fff54f1d3b7479cfd7371cbb7269c797161c377059bf56f51bb36e49b716d41b2f6c39aed6b31aab6a29a696921a2768199e567119a38701d5e650145a42f8c1c20f83fd3200c7ffffcc7d31f0c7b31e8c7931e0c7731d8c7531d0c7331c8c7131c0c6f31b8c6d31b0c6b31a8c6931a0c673198c653190c633188c613180cbf3277fff3174c3a306cbfa2f64bb82e5cb762d54b342c4caf22b44ab02a3ca6e2934a2c282c9ea27249a8261c9662514924240c8e223048a0870dd6064f149a42f4c7e20f43fc4307fff42fd49c526d4fd53f14fb53e94f953e14f753d94f553d14f353c94f153c14ef53b94ed53b14eb53a94e953a14e753994e553914e3538953dfffd0c0427d4bd527947d517143b50693f94f613b74e593754d513334c492f14b412af4a3926d493122b48291e947211a7461916545111238785d3d65754ff4384ca0217c41efffd4e020714de53754dc536d4da53654d8535d4d653554d4534d4d253454d0533d4ce53354cc532d4ca53254c8531d4c653154c4530d4c2530553ffffd50020794bb527547c516d43a50653f84f5d3b64e553744d4d3324c452f04b3d2ae4a3526c492d22a48251e8471d1a64615164450d122878dd3f657d4df4380c9f217841d52fd900fffd8fe63f58fc63ed8fa63e58f863dd8f663d58f463cd8f263c58f063bd8ee63b58ec63ad8ea63a58e8639d8e663958e4638d8e2638554165859416483fff63798bd627187b616983960617f75f597b55e517735d497315c416ef5b396ad5a3166b592962958215e757195a556115638605d4063fd4be41f4c3c1fec3bafffd8be7585d8153f9d7f73e9d7d75f1d7b75e9d7975e1d7775d9d7575d1d7375c9d7175c1d6f75b9d6d75b1d6b75a9d6975a1d677599d657593fff64f5501758dd427485d007375cbe7275c7c716dc3a7065bf86f5dbb66e55b746d4db326c45af06b3daae6a35a6c692da2a68259e8671d9a68711d7e656953a43f4cbc21ec43a737d962768dda2fffdda07609d9e7675d9c766dd9a7665d98765dd967655d94764dd927645d90763dd8e7635d8c762dd8a7625d88761dd867617fff64fdd80757dd3e7475cfc736dcba7265c78715dc367055bf46f4dbb26e45b706d3db2e6c35aec6b2daaa6a25a68691da2668159e4670d9a28471d9f657953e43fccbe21f443cfffe1e58792204880e202880620087fe1fe87f61fc87ee1fa87e61f887de1f687d61f487ce1f287c61f087be1ee87b61ec87ae1ea87a61e8879ffff878a1c58692183858a14184820ff837a0bd827207b816a0398061ff77f59fb57e51f737d49f317c41eef7b39ead7a31e6b7929e297821de78815da165815404404cc021fc43efffd5225485520547d51e547551c546d51a5465518545d5165455514544d5125445510543d50e543550c542d50a5425508541d5065415504540d542fffd50253854c0527d47e517543c506d3fa4f653b84e5d3764d553344c4d2f24b452b04a3d26e493522c482d1ea47251a8461d16645151248799da5658d5234388ca1218041f7613fff7711dc37709dc17701dbf76f9dbd76f1dbb76e9db976e1db776d9db576d1db376c9db176c1daf76b9dad76b1dab76a9da976a1da7769bfff7691d837589d417481cff7379cbd7271c7b7169c397061bf76f59bb56e51b736d49b316c41aef6b39aad6a31a6b6929a2968219e767199a58819dc565095434408cc1220043ffffd984660d982660598065fd97e65f597c65ed97a65e597865dd97665d597465cd97265c597065bd96e65b596c65ad96a65a5968659d9666597fff6591943648990163818bf627987d617183b60697f95f617b75e597755d517335c496f15b416af5a3966d593162b58295e957215a75619565881ddc66615544440ccc22204440
open Friedland.Binary.PivotSteps
def mask := geometric 8712 8954
def z0 : State := (groupRows 8712 74 (row 8 33 33 P) 121 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 8712 mask 11 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 8712 mask 11 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 8712 mask 11 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 8712 mask 11 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 8712 mask 11 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 8712 mask 11 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 8712 mask 11 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 8712 mask 11 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 8712 mask 11 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 8712 mask 11 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 8712 mask 11 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 8712 mask 11 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 8712 mask 11 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 8712 mask 11 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 8712 mask 11 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 8712 mask 11 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 8712 mask 11 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 8712 mask 11 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 8712 mask 11 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 8712 mask 11 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 8712 mask 11 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 8712 mask 11 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 8712 mask 11 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 8712 mask 11 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 8712 mask 11 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 8712 mask 11 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 8712 mask 11 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 8712 mask 11 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 8712 mask 11 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 8712 mask 11 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 8712 mask 11 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 8712 mask 11 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 8712 mask 11 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 8712 mask 11 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 8712 mask 11 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 8712 mask 11 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 8712 mask 11 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 8712 mask 11 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 8712 mask 11 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 8712 mask 11 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 8712 mask 11 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 8712 mask 11 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 8712 mask 11 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 8712 mask 11 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 8712 mask 12 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 8712 mask 12 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 8712 mask 12 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 8712 mask 12 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 8712 mask 12 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 8712 mask 12 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 8712 mask 12 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 8712 mask 12 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 8712 mask 12 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 8712 mask 12 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 8712 mask 12 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 8712 mask 12 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 8712 mask 12 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 8712 mask 12 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 8712 mask 12 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 8712 mask 12 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 8712 mask 12 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 8712 mask 12 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 8712 mask 12 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 8712 mask 12 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 8712 mask 12 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 8712 mask 12 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 8712 mask 12 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 8712 mask 12 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 8712 mask 12 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 8712 mask 12 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 8712 mask 12 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 8712 mask 12 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 8712 mask 12 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 8712 mask 12 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 8712 mask 12 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 8712 mask 12 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 8712 mask 12 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 8712 mask 12 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 8712 mask 12 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 8712 mask 12 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 8712 mask 12 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 8712 mask 12 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 8712 mask 12 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 8712 mask 12 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 8712 mask 12 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 8712 mask 12 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 8712 mask 12 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 8712 mask 12 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 8712 mask 12 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 8712 mask 12 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 8712 mask 12 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 8712 mask 12 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 8712 mask 12 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 8712 mask 12 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 8712 mask 12 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 8712 mask 12 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 8712 mask 12 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 8712 mask 12 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 8712 mask 12 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 8712 mask 12 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 8712 mask 12 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 8712 mask 12 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 8712 mask 12 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 8712 mask 12 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 8712 mask 12 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 8712 mask 12 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 8712 mask 12 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 8712 mask 12 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 8712 mask 12 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 8712 mask 12 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 8712 mask 12 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 8712 mask 12 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 8712 mask 12 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 8712 mask 12 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 8712 mask 12 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 8712 mask 12 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 8712 mask 12 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 8712 mask 12 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 8712 mask 12 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 8712 mask 12 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 8712 mask 12 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 8712 mask 12 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 8712 mask 12 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 8712 mask 12 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 8712 mask 12 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 8712 mask 12 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 8712 mask 12 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 8712 mask 12 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 8712 mask 12 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 8712 mask 12 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 8712 mask 12 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 8712 mask 12 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 8712 mask 12 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 8712 mask 12 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 8712 mask 12 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 8712 mask 12 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 8712 mask 12 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 8712 mask 12 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 8712 mask 12 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 8712 mask 12 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 8712 mask 12 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 8712 mask 12 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 8712 mask 12 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 8712 mask 12 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 8712 mask 12 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 8712 mask 12 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 8712 mask 12 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 8712 mask 12 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 8712 mask 12 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 8712 mask 12 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 8712 mask 12 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 8712 mask 12 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 8712 mask 12 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 8712 mask 12 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 8712 mask 12 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 8712 mask 12 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 8712 mask 13 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 8712 mask 13 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 8712 mask 13 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 8712 mask 13 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 8712 mask 13 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 8712 mask 13 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 8712 mask 13 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 8712 mask 13 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 8712 mask 13 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 8712 mask 13 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 8712 mask 13 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 8712 mask 13 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 8712 mask 13 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 8712 mask 13 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 8712 mask 13 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 8712 mask 13 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 8712 mask 13 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 8712 mask 13 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 8712 mask 13 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 8712 mask 13 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 8712 mask 13 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 8712 mask 13 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 8712 mask 13 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 8712 mask 13 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 8712 mask 13 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 8712 mask 13 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 8712 mask 13 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 8712 mask 13 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 8712 mask 13 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 8712 mask 13 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 8712 mask 13 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 8712 mask 13 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 8712 mask 13 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 8712 mask 13 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 8712 mask 13 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 8712 mask 13 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 8712 mask 13 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 8712 mask 13 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 8712 mask 13 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 8712 mask 13 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 8712 mask 13 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 8712 mask 13 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 8712 mask 13 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 8712 mask 13 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 8712 mask 13 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 8712 mask 13 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 8712 mask 13 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 8712 mask 13 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 8712 mask 13 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 8712 mask 13 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 8712 mask 13 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 8712 mask 13 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 8712 mask 13 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 8712 mask 13 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 8712 mask 13 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 8712 mask 13 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 8712 mask 13 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 8712 mask 13 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 8712 mask 13 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 8712 mask 13 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 8712 mask 13 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 8712 mask 13 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 8712 mask 13 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 8712 mask 13 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 8712 mask 13 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 8712 mask 13 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 8712 mask 13 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 8712 mask 13 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 8712 mask 13 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 8712 mask 13 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 8712 mask 13 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 8712 mask 13 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 8712 mask 13 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 8712 mask 13 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 8712 mask 13 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 8712 mask 13 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 8712 mask 13 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 8712 mask 13 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 8712 mask 13 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 8712 mask 13 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 8712 mask 13 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 8712 mask 13 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 8712 mask 13 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 8712 mask 13 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 8712 mask 13 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 8712 mask 13 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 8712 mask 13 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 8712 mask 13 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 8712 mask 14 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 8712 mask 14 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 8712 mask 14 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 8712 mask 14 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 8712 mask 14 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 8712 mask 14 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 8712 mask 14 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 8712 mask 14 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 8712 mask 14 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 8712 mask 14 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 8712 mask 14 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 8712 mask 14 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 8712 mask 14 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 8712 mask 14 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 8712 mask 14 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 8712 mask 14 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 8712 mask 14 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 8712 mask 14 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 8712 mask 14 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 8712 mask 14 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 8712 mask 14 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 8712 mask 14 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 8712 mask 14 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 8712 mask 14 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 8712 mask 14 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 8712 mask 14 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 8712 mask 14 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 8712 mask 14 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 8712 mask 14 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 8712 mask 14 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 8712 mask 14 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 8712 mask 14 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 8712 mask 14 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 8712 mask 14 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 8712 mask 14 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 8712 mask 14 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 8712 mask 14 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 8712 mask 14 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 8712 mask 14 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 8712 mask 14 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 8712 mask 14 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 8712 mask 14 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 8712 mask 14 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 8712 mask 14 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 8712 mask 14 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 8712 mask 14 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 8712 mask 14 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 8712 mask 14 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 8712 mask 14 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 8712 mask 14 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 8712 mask 14 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 8712 mask 14 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 8712 mask 14 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 8712 mask 14 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 8712 mask 14 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 8712 mask 14 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 8712 mask 14 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 8712 mask 14 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 8712 mask 14 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 8712 mask 14 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 8712 mask 14 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 8712 mask 14 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 8712 mask 14 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 8712 mask 14 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 8712 mask 14 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 8712 mask 14 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 8712 mask 14 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 8712 mask 14 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 8712 mask 14 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 8712 mask 14 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 8712 mask 14 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 8712 mask 14 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 8712 mask 15 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 8712 mask 15 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 8712 mask 15 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 8712 mask 15 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 8712 mask 15 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 8712 mask 15 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 8712 mask 15 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 8712 mask 15 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 8712 mask 15 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 8712 mask 15 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 8712 mask 15 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 8712 mask 15 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 8712 mask 15 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 8712 mask 15 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 8712 mask 15 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 8712 mask 15 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 8712 mask 15 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 8712 mask 15 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 8712 mask 15 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 8712 mask 15 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 8712 mask 15 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 8712 mask 15 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 8712 mask 15 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 8712 mask 15 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 8712 mask 15 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 8712 mask 15 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 8712 mask 15 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 8712 mask 15 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 8712 mask 15 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 8712 mask 15 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 8712 mask 15 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 8712 mask 15 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 8712 mask 15 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 8712 mask 15 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 8712 mask 15 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 8712 mask 15 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 8712 mask 15 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 8712 mask 15 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 8712 mask 15 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 8712 mask 15 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 8712 mask 15 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 8712 mask 15 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 8712 mask 15 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 8712 mask 15 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 8712 mask 15 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 8712 mask 15 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 8712 mask 15 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 8712 mask 15 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 8712 mask 15 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 8712 mask 15 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 8712 mask 15 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 8712 mask 15 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 8712 mask 15 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 8712 mask 15 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 8712 mask 15 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 8712 mask 15 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 8712 mask 15 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 8712 mask 15 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 8712 mask 16 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 8712 mask 16 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 8712 mask 16 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 8712 mask 16 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 8712 mask 16 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 8712 mask 16 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 8712 mask 16 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 8712 mask 16 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 8712 mask 16 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 8712 mask 16 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 8712 mask 16 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 8712 mask 16 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 8712 mask 16 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 8712 mask 16 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 8712 mask 16 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 8712 mask 16 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 8712 mask 16 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 8712 mask 16 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 8712 mask 16 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 8712 mask 16 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 8712 mask 16 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 8712 mask 16 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 8712 mask 16 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 8712 mask 16 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 8712 mask 16 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 8712 mask 16 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 8712 mask 16 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 8712 mask 16 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 8712 mask 16 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 8712 mask 16 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 8712 mask 16 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 8712 mask 16 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 8712 mask 16 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 8712 mask 16 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 8712 mask 16 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 8712 mask 16 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 8712 mask 16 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 8712 mask 16 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 8712 mask 16 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 8712 mask 16 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 8712 mask 16 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 8712 mask 16 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 8712 mask 16 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 8712 mask 16 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 8712 mask 16 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 8712 mask 16 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 8712 mask 16 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 8712 mask 16 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 8712 mask 17 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 8712 mask 17 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 8712 mask 17 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 8712 mask 17 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 8712 mask 17 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 8712 mask 17 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 8712 mask 17 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 8712 mask 17 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 8712 mask 17 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 8712 mask 17 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 8712 mask 17 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 8712 mask 17 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 8712 mask 17 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 8712 mask 17 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 8712 mask 17 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 8712 mask 17 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 8712 mask 17 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 8712 mask 17 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 8712 mask 17 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 8712 mask 17 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 8712 mask 17 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 8712 mask 17 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 8712 mask 17 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 8712 mask 17 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 8712 mask 17 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 8712 mask 17 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 8712 mask 17 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 8712 mask 17 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 8712 mask 17 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 8712 mask 17 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 8712 mask 17 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 8712 mask 17 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 8712 mask 17 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 8712 mask 17 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 8712 mask 17 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 8712 mask 17 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 8712 mask 17 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 8712 mask 17 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 8712 mask 17 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 8712 mask 17 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 8712 mask 18 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 8712 mask 18 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 8712 mask 18 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 8712 mask 18 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 8712 mask 18 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 8712 mask 18 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 8712 mask 18 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 8712 mask 18 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 8712 mask 18 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 8712 mask 18 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 8712 mask 18 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 8712 mask 18 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 8712 mask 18 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 8712 mask 18 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 8712 mask 18 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 8712 mask 18 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 8712 mask 18 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 8712 mask 18 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 8712 mask 18 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 8712 mask 18 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 8712 mask 18 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 8712 mask 18 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 8712 mask 18 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 8712 mask 18 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 8712 mask 18 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 8712 mask 18 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 8712 mask 18 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 8712 mask 18 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 8712 mask 18 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 8712 mask 18 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 8712 mask 18 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 8712 mask 18 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 8712 mask 18 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 8712 mask 18 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 8712 mask 19 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 8712 mask 19 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 8712 mask 19 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 8712 mask 19 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 8712 mask 19 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 8712 mask 19 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 8712 mask 19 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 8712 mask 19 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 8712 mask 19 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 8712 mask 19 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 8712 mask 19 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 8712 mask 19 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 8712 mask 19 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 8712 mask 19 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 8712 mask 19 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 8712 mask 19 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 8712 mask 19 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 8712 mask 19 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 8712 mask 19 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 8712 mask 19 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 8712 mask 19 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 8712 mask 19 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 8712 mask 19 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 8712 mask 19 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 8712 mask 19 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 8712 mask 19 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 8712 mask 19 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 8712 mask 19 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 8712 mask 19 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 8712 mask 19 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 8712 mask 20 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 8712 mask 20 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 8712 mask 20 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 8712 mask 20 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 8712 mask 20 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 8712 mask 20 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 8712 mask 20 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 8712 mask 20 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 8712 mask 20 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 8712 mask 20 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 8712 mask 20 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 8712 mask 20 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 8712 mask 20 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 8712 mask 20 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 8712 mask 20 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 8712 mask 20 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 8712 mask 20 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 8712 mask 20 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 8712 mask 20 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 8712 mask 20 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 8712 mask 20 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 8712 mask 20 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 8712 mask 20 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 8712 mask 20 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 8712 mask 21 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 8712 mask 21 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 8712 mask 21 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 8712 mask 21 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 8712 mask 21 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 8712 mask 21 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 8712 mask 21 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 8712 mask 21 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 8712 mask 21 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 8712 mask 21 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 8712 mask 21 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 8712 mask 21 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 8712 mask 21 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 8712 mask 21 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 8712 mask 21 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 8712 mask 21 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 8712 mask 21 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 8712 mask 21 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 8712 mask 21 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 8712 mask 21 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 8712 mask 21 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 8712 mask 21 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 8712 mask 22 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 8712 mask 22 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 8712 mask 22 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 8712 mask 22 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 8712 mask 22 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 8712 mask 22 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 8712 mask 22 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 8712 mask 22 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 8712 mask 22 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 8712 mask 22 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 8712 mask 22 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 8712 mask 22 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 8712 mask 22 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 8712 mask 22 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 8712 mask 22 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 8712 mask 22 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 8712 mask 22 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 8712 mask 22 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 8712 mask 23 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 8712 mask 23 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 8712 mask 23 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 8712 mask 23 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 8712 mask 23 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 8712 mask 23 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 8712 mask 23 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 8712 mask 23 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 8712 mask 23 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 8712 mask 23 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 8712 mask 23 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 8712 mask 23 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 8712 mask 23 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 8712 mask 23 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 8712 mask 23 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 8712 mask 23 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 8712 mask 23 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 8712 mask 23 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 8712 mask 24 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 8712 mask 24 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 8712 mask 24 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 8712 mask 24 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 8712 mask 24 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 8712 mask 24 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 8712 mask 24 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 8712 mask 24 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 8712 mask 24 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 8712 mask 24 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 8712 mask 24 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 8712 mask 24 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 8712 mask 24 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 8712 mask 24 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 8712 mask 25 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 8712 mask 25 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 8712 mask 25 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 8712 mask 25 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 8712 mask 25 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 8712 mask 25 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 8712 mask 25 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 8712 mask 25 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 8712 mask 25 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 8712 mask 25 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 8712 mask 25 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 8712 mask 25 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 8712 mask 26 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 8712 mask 26 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 8712 mask 26 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 8712 mask 26 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 8712 mask 26 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 8712 mask 26 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 8712 mask 26 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 8712 mask 26 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 8712 mask 26 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 8712 mask 26 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 8712 mask 26 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 8712 mask 26 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 8712 mask 27 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 8712 mask 27 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 8712 mask 27 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 8712 mask 27 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 8712 mask 27 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 8712 mask 27 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 8712 mask 27 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 8712 mask 27 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 8712 mask 27 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 8712 mask 27 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 8712 mask 28 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 8712 mask 28 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 8712 mask 28 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 8712 mask 28 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 8712 mask 28 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 8712 mask 28 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 8712 mask 28 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 8712 mask 28 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 8712 mask 28 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 8712 mask 28 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 8712 mask 29 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 8712 mask 29 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 8712 mask 29 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 8712 mask 29 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 8712 mask 29 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 8712 mask 29 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 8712 mask 29 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 8712 mask 29 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 8712 mask 30 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 8712 mask 30 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 8712 mask 30 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 8712 mask 30 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 8712 mask 30 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 8712 mask 30 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 8712 mask 30 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 8712 mask 30 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 8712 mask 31 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 8712 mask 31 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 8712 mask 31 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 8712 mask 31 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 8712 mask 31 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 8712 mask 31 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 8712 mask 32 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 8712 mask 32 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 8712 mask 32 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 8712 mask 32 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 8712 mask 32 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 8712 mask 32 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 8712 mask 33 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 8712 mask 33 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 8712 mask 33 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 8712 mask 33 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 8712 mask 33 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 8712 mask 33 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 8712 mask 34 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 8712 mask 34 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 8712 mask 34 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 8712 mask 34 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 8712 mask 34 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 8712 mask 34 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 8712 mask 35 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 8712 mask 35 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 8712 mask 35 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 8712 mask 35 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 8712 mask 36 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 8712 mask 36 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 8712 mask 36 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 8712 mask 36 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 8712 mask 37 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 8712 mask 37 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 8712 mask 37 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 8712 mask 37 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 8712 mask 38 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 8712 mask 38 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 8712 mask 38 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 8712 mask 38 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 8712 mask 39 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 8712 mask 39 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 8712 mask 39 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 8712 mask 39 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 8712 mask 40 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 8712 mask 40 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 8712 mask 40 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 8712 mask 40 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 8712 mask 41 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 8712 mask 41 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 8712 mask 42 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 8712 mask 42 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 8712 mask 43 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 8712 mask 43 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 8712 mask 43 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 8712 mask 43 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 8712 mask 44 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 8712 mask 44 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 8712 mask 45 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 8712 mask 45 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 8712 mask 46 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 8712 mask 46 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 8712 mask 47 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 8712 mask 47 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 8712 mask 48 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 8712 mask 48 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 8712 mask 49 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 8712 mask 49 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 8712 mask 50 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 8712 mask 50 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 8712 mask 51 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 8712 mask 51 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 8712 mask 53 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 8712 mask 53 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 8712 mask 54 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 8712 mask 54 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 8712 mask 56 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 8712 mask 56 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 8712 mask 58 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 8712 mask 58 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 8712 mask 60 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 8712 mask 60 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 8712 mask 62 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 8712 mask 62 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 8712 mask 64 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 8712 mask 64 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 8712 mask 67 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 8712 mask 67 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 8712 mask 70 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 8712 mask 70 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 8712 mask 73 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 8712 mask 73 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 8712 mask 77 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 8712 mask 77 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 8712 mask 82 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 8712 mask 82 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 8712 mask 88 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 8712 mask 88 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 8712 mask 95 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 8712 mask 95 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 8712 mask 104 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 8712 mask 104 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 8712 mask 116 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 8712 mask 116 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 8712 mask 133 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 8712 mask 133 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 8712 mask 160 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 8712 mask 160 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 8712 mask 212 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 8712 mask 212 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 8712 mask 278 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 8712 mask 278 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 8712 mask 1 z397 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 33 33 121 P 8953 ops=true :=
  PivotSteps.verify_of_pass 8 33 33 121 P 8953 ops (by decide) (by decide)
    (PivotSteps.append 8712 mask 11 8942 z0 z1 step0 (PivotSteps.append 8712 mask 11 8931 z1 z2 step1 (PivotSteps.append 8712 mask 11 8920 z2 z3 step2 (PivotSteps.append 8712 mask 11 8909 z3 z4 step3 (PivotSteps.append 8712 mask 11 8898 z4 z5 step4 (PivotSteps.append 8712 mask 11 8887 z5 z6 step5 (PivotSteps.append 8712 mask 11 8876 z6 z7 step6 (PivotSteps.append 8712 mask 11 8865 z7 z8 step7 (PivotSteps.append 8712 mask 11 8854 z8 z9 step8 (PivotSteps.append 8712 mask 11 8843 z9 z10 step9 (PivotSteps.append 8712 mask 11 8832 z10 z11 step10 (PivotSteps.append 8712 mask 11 8821 z11 z12 step11 (PivotSteps.append 8712 mask 11 8810 z12 z13 step12 (PivotSteps.append 8712 mask 11 8799 z13 z14 step13 (PivotSteps.append 8712 mask 11 8788 z14 z15 step14 (PivotSteps.append 8712 mask 11 8777 z15 z16 step15 (PivotSteps.append 8712 mask 11 8766 z16 z17 step16 (PivotSteps.append 8712 mask 11 8755 z17 z18 step17 (PivotSteps.append 8712 mask 11 8744 z18 z19 step18 (PivotSteps.append 8712 mask 11 8733 z19 z20 step19 (PivotSteps.append 8712 mask 11 8722 z20 z21 step20 (PivotSteps.append 8712 mask 11 8711 z21 z22 step21 (PivotSteps.append 8712 mask 12 8699 z22 z23 step22 (PivotSteps.append 8712 mask 12 8687 z23 z24 step23 (PivotSteps.append 8712 mask 12 8675 z24 z25 step24 (PivotSteps.append 8712 mask 12 8663 z25 z26 step25 (PivotSteps.append 8712 mask 12 8651 z26 z27 step26 (PivotSteps.append 8712 mask 12 8639 z27 z28 step27 (PivotSteps.append 8712 mask 12 8627 z28 z29 step28 (PivotSteps.append 8712 mask 12 8615 z29 z30 step29 (PivotSteps.append 8712 mask 12 8603 z30 z31 step30 (PivotSteps.append 8712 mask 12 8591 z31 z32 step31 (PivotSteps.append 8712 mask 12 8579 z32 z33 step32 (PivotSteps.append 8712 mask 12 8567 z33 z34 step33 (PivotSteps.append 8712 mask 12 8555 z34 z35 step34 (PivotSteps.append 8712 mask 12 8543 z35 z36 step35 (PivotSteps.append 8712 mask 12 8531 z36 z37 step36 (PivotSteps.append 8712 mask 12 8519 z37 z38 step37 (PivotSteps.append 8712 mask 12 8507 z38 z39 step38 (PivotSteps.append 8712 mask 12 8495 z39 z40 step39 (PivotSteps.append 8712 mask 12 8483 z40 z41 step40 (PivotSteps.append 8712 mask 12 8471 z41 z42 step41 (PivotSteps.append 8712 mask 12 8459 z42 z43 step42 (PivotSteps.append 8712 mask 12 8447 z43 z44 step43 (PivotSteps.append 8712 mask 12 8435 z44 z45 step44 (PivotSteps.append 8712 mask 12 8423 z45 z46 step45 (PivotSteps.append 8712 mask 12 8411 z46 z47 step46 (PivotSteps.append 8712 mask 12 8399 z47 z48 step47 (PivotSteps.append 8712 mask 12 8387 z48 z49 step48 (PivotSteps.append 8712 mask 12 8375 z49 z50 step49 (PivotSteps.append 8712 mask 12 8363 z50 z51 step50 (PivotSteps.append 8712 mask 12 8351 z51 z52 step51 (PivotSteps.append 8712 mask 12 8339 z52 z53 step52 (PivotSteps.append 8712 mask 12 8327 z53 z54 step53 (PivotSteps.append 8712 mask 12 8315 z54 z55 step54 (PivotSteps.append 8712 mask 12 8303 z55 z56 step55 (PivotSteps.append 8712 mask 12 8291 z56 z57 step56 (PivotSteps.append 8712 mask 12 8279 z57 z58 step57 (PivotSteps.append 8712 mask 12 8267 z58 z59 step58 (PivotSteps.append 8712 mask 12 8255 z59 z60 step59 (PivotSteps.append 8712 mask 12 8243 z60 z61 step60 (PivotSteps.append 8712 mask 12 8231 z61 z62 step61 (PivotSteps.append 8712 mask 12 8219 z62 z63 step62 (PivotSteps.append 8712 mask 12 8207 z63 z64 step63 (PivotSteps.append 8712 mask 12 8195 z64 z65 step64 (PivotSteps.append 8712 mask 12 8183 z65 z66 step65 (PivotSteps.append 8712 mask 12 8171 z66 z67 step66 (PivotSteps.append 8712 mask 12 8159 z67 z68 step67 (PivotSteps.append 8712 mask 12 8147 z68 z69 step68 (PivotSteps.append 8712 mask 12 8135 z69 z70 step69 (PivotSteps.append 8712 mask 12 8123 z70 z71 step70 (PivotSteps.append 8712 mask 12 8111 z71 z72 step71 (PivotSteps.append 8712 mask 12 8099 z72 z73 step72 (PivotSteps.append 8712 mask 12 8087 z73 z74 step73 (PivotSteps.append 8712 mask 12 8075 z74 z75 step74 (PivotSteps.append 8712 mask 12 8063 z75 z76 step75 (PivotSteps.append 8712 mask 12 8051 z76 z77 step76 (PivotSteps.append 8712 mask 12 8039 z77 z78 step77 (PivotSteps.append 8712 mask 13 8026 z78 z79 step78 (PivotSteps.append 8712 mask 13 8013 z79 z80 step79 (PivotSteps.append 8712 mask 13 8000 z80 z81 step80 (PivotSteps.append 8712 mask 13 7987 z81 z82 step81 (PivotSteps.append 8712 mask 13 7974 z82 z83 step82 (PivotSteps.append 8712 mask 13 7961 z83 z84 step83 (PivotSteps.append 8712 mask 13 7948 z84 z85 step84 (PivotSteps.append 8712 mask 13 7935 z85 z86 step85 (PivotSteps.append 8712 mask 13 7922 z86 z87 step86 (PivotSteps.append 8712 mask 13 7909 z87 z88 step87 (PivotSteps.append 8712 mask 13 7896 z88 z89 step88 (PivotSteps.append 8712 mask 13 7883 z89 z90 step89 (PivotSteps.append 8712 mask 13 7870 z90 z91 step90 (PivotSteps.append 8712 mask 13 7857 z91 z92 step91 (PivotSteps.append 8712 mask 13 7844 z92 z93 step92 (PivotSteps.append 8712 mask 13 7831 z93 z94 step93 (PivotSteps.append 8712 mask 13 7818 z94 z95 step94 (PivotSteps.append 8712 mask 13 7805 z95 z96 step95 (PivotSteps.append 8712 mask 13 7792 z96 z97 step96 (PivotSteps.append 8712 mask 13 7779 z97 z98 step97 (PivotSteps.append 8712 mask 13 7766 z98 z99 step98 (PivotSteps.append 8712 mask 13 7753 z99 z100 step99 (PivotSteps.append 8712 mask 13 7740 z100 z101 step100 (PivotSteps.append 8712 mask 13 7727 z101 z102 step101 (PivotSteps.append 8712 mask 13 7714 z102 z103 step102 (PivotSteps.append 8712 mask 13 7701 z103 z104 step103 (PivotSteps.append 8712 mask 13 7688 z104 z105 step104 (PivotSteps.append 8712 mask 13 7675 z105 z106 step105 (PivotSteps.append 8712 mask 13 7662 z106 z107 step106 (PivotSteps.append 8712 mask 13 7649 z107 z108 step107 (PivotSteps.append 8712 mask 13 7636 z108 z109 step108 (PivotSteps.append 8712 mask 13 7623 z109 z110 step109 (PivotSteps.append 8712 mask 13 7610 z110 z111 step110 (PivotSteps.append 8712 mask 13 7597 z111 z112 step111 (PivotSteps.append 8712 mask 13 7584 z112 z113 step112 (PivotSteps.append 8712 mask 13 7571 z113 z114 step113 (PivotSteps.append 8712 mask 13 7558 z114 z115 step114 (PivotSteps.append 8712 mask 13 7545 z115 z116 step115 (PivotSteps.append 8712 mask 13 7532 z116 z117 step116 (PivotSteps.append 8712 mask 13 7519 z117 z118 step117 (PivotSteps.append 8712 mask 13 7506 z118 z119 step118 (PivotSteps.append 8712 mask 13 7493 z119 z120 step119 (PivotSteps.append 8712 mask 13 7480 z120 z121 step120 (PivotSteps.append 8712 mask 13 7467 z121 z122 step121 (PivotSteps.append 8712 mask 14 7453 z122 z123 step122 (PivotSteps.append 8712 mask 14 7439 z123 z124 step123 (PivotSteps.append 8712 mask 14 7425 z124 z125 step124 (PivotSteps.append 8712 mask 14 7411 z125 z126 step125 (PivotSteps.append 8712 mask 14 7397 z126 z127 step126 (PivotSteps.append 8712 mask 14 7383 z127 z128 step127 (PivotSteps.append 8712 mask 14 7369 z128 z129 step128 (PivotSteps.append 8712 mask 14 7355 z129 z130 step129 (PivotSteps.append 8712 mask 14 7341 z130 z131 step130 (PivotSteps.append 8712 mask 14 7327 z131 z132 step131 (PivotSteps.append 8712 mask 14 7313 z132 z133 step132 (PivotSteps.append 8712 mask 14 7299 z133 z134 step133 (PivotSteps.append 8712 mask 14 7285 z134 z135 step134 (PivotSteps.append 8712 mask 14 7271 z135 z136 step135 (PivotSteps.append 8712 mask 14 7257 z136 z137 step136 (PivotSteps.append 8712 mask 14 7243 z137 z138 step137 (PivotSteps.append 8712 mask 14 7229 z138 z139 step138 (PivotSteps.append 8712 mask 14 7215 z139 z140 step139 (PivotSteps.append 8712 mask 14 7201 z140 z141 step140 (PivotSteps.append 8712 mask 14 7187 z141 z142 step141 (PivotSteps.append 8712 mask 14 7173 z142 z143 step142 (PivotSteps.append 8712 mask 14 7159 z143 z144 step143 (PivotSteps.append 8712 mask 14 7145 z144 z145 step144 (PivotSteps.append 8712 mask 14 7131 z145 z146 step145 (PivotSteps.append 8712 mask 14 7117 z146 z147 step146 (PivotSteps.append 8712 mask 14 7103 z147 z148 step147 (PivotSteps.append 8712 mask 14 7089 z148 z149 step148 (PivotSteps.append 8712 mask 14 7075 z149 z150 step149 (PivotSteps.append 8712 mask 14 7061 z150 z151 step150 (PivotSteps.append 8712 mask 14 7047 z151 z152 step151 (PivotSteps.append 8712 mask 14 7033 z152 z153 step152 (PivotSteps.append 8712 mask 14 7019 z153 z154 step153 (PivotSteps.append 8712 mask 14 7005 z154 z155 step154 (PivotSteps.append 8712 mask 14 6991 z155 z156 step155 (PivotSteps.append 8712 mask 14 6977 z156 z157 step156 (PivotSteps.append 8712 mask 14 6963 z157 z158 step157 (PivotSteps.append 8712 mask 15 6948 z158 z159 step158 (PivotSteps.append 8712 mask 15 6933 z159 z160 step159 (PivotSteps.append 8712 mask 15 6918 z160 z161 step160 (PivotSteps.append 8712 mask 15 6903 z161 z162 step161 (PivotSteps.append 8712 mask 15 6888 z162 z163 step162 (PivotSteps.append 8712 mask 15 6873 z163 z164 step163 (PivotSteps.append 8712 mask 15 6858 z164 z165 step164 (PivotSteps.append 8712 mask 15 6843 z165 z166 step165 (PivotSteps.append 8712 mask 15 6828 z166 z167 step166 (PivotSteps.append 8712 mask 15 6813 z167 z168 step167 (PivotSteps.append 8712 mask 15 6798 z168 z169 step168 (PivotSteps.append 8712 mask 15 6783 z169 z170 step169 (PivotSteps.append 8712 mask 15 6768 z170 z171 step170 (PivotSteps.append 8712 mask 15 6753 z171 z172 step171 (PivotSteps.append 8712 mask 15 6738 z172 z173 step172 (PivotSteps.append 8712 mask 15 6723 z173 z174 step173 (PivotSteps.append 8712 mask 15 6708 z174 z175 step174 (PivotSteps.append 8712 mask 15 6693 z175 z176 step175 (PivotSteps.append 8712 mask 15 6678 z176 z177 step176 (PivotSteps.append 8712 mask 15 6663 z177 z178 step177 (PivotSteps.append 8712 mask 15 6648 z178 z179 step178 (PivotSteps.append 8712 mask 15 6633 z179 z180 step179 (PivotSteps.append 8712 mask 15 6618 z180 z181 step180 (PivotSteps.append 8712 mask 15 6603 z181 z182 step181 (PivotSteps.append 8712 mask 15 6588 z182 z183 step182 (PivotSteps.append 8712 mask 15 6573 z183 z184 step183 (PivotSteps.append 8712 mask 15 6558 z184 z185 step184 (PivotSteps.append 8712 mask 15 6543 z185 z186 step185 (PivotSteps.append 8712 mask 15 6528 z186 z187 step186 (PivotSteps.append 8712 mask 16 6512 z187 z188 step187 (PivotSteps.append 8712 mask 16 6496 z188 z189 step188 (PivotSteps.append 8712 mask 16 6480 z189 z190 step189 (PivotSteps.append 8712 mask 16 6464 z190 z191 step190 (PivotSteps.append 8712 mask 16 6448 z191 z192 step191 (PivotSteps.append 8712 mask 16 6432 z192 z193 step192 (PivotSteps.append 8712 mask 16 6416 z193 z194 step193 (PivotSteps.append 8712 mask 16 6400 z194 z195 step194 (PivotSteps.append 8712 mask 16 6384 z195 z196 step195 (PivotSteps.append 8712 mask 16 6368 z196 z197 step196 (PivotSteps.append 8712 mask 16 6352 z197 z198 step197 (PivotSteps.append 8712 mask 16 6336 z198 z199 step198 (PivotSteps.append 8712 mask 16 6320 z199 z200 step199 (PivotSteps.append 8712 mask 16 6304 z200 z201 step200 (PivotSteps.append 8712 mask 16 6288 z201 z202 step201 (PivotSteps.append 8712 mask 16 6272 z202 z203 step202 (PivotSteps.append 8712 mask 16 6256 z203 z204 step203 (PivotSteps.append 8712 mask 16 6240 z204 z205 step204 (PivotSteps.append 8712 mask 16 6224 z205 z206 step205 (PivotSteps.append 8712 mask 16 6208 z206 z207 step206 (PivotSteps.append 8712 mask 16 6192 z207 z208 step207 (PivotSteps.append 8712 mask 16 6176 z208 z209 step208 (PivotSteps.append 8712 mask 16 6160 z209 z210 step209 (PivotSteps.append 8712 mask 16 6144 z210 z211 step210 (PivotSteps.append 8712 mask 17 6127 z211 z212 step211 (PivotSteps.append 8712 mask 17 6110 z212 z213 step212 (PivotSteps.append 8712 mask 17 6093 z213 z214 step213 (PivotSteps.append 8712 mask 17 6076 z214 z215 step214 (PivotSteps.append 8712 mask 17 6059 z215 z216 step215 (PivotSteps.append 8712 mask 17 6042 z216 z217 step216 (PivotSteps.append 8712 mask 17 6025 z217 z218 step217 (PivotSteps.append 8712 mask 17 6008 z218 z219 step218 (PivotSteps.append 8712 mask 17 5991 z219 z220 step219 (PivotSteps.append 8712 mask 17 5974 z220 z221 step220 (PivotSteps.append 8712 mask 17 5957 z221 z222 step221 (PivotSteps.append 8712 mask 17 5940 z222 z223 step222 (PivotSteps.append 8712 mask 17 5923 z223 z224 step223 (PivotSteps.append 8712 mask 17 5906 z224 z225 step224 (PivotSteps.append 8712 mask 17 5889 z225 z226 step225 (PivotSteps.append 8712 mask 17 5872 z226 z227 step226 (PivotSteps.append 8712 mask 17 5855 z227 z228 step227 (PivotSteps.append 8712 mask 17 5838 z228 z229 step228 (PivotSteps.append 8712 mask 17 5821 z229 z230 step229 (PivotSteps.append 8712 mask 17 5804 z230 z231 step230 (PivotSteps.append 8712 mask 18 5786 z231 z232 step231 (PivotSteps.append 8712 mask 18 5768 z232 z233 step232 (PivotSteps.append 8712 mask 18 5750 z233 z234 step233 (PivotSteps.append 8712 mask 18 5732 z234 z235 step234 (PivotSteps.append 8712 mask 18 5714 z235 z236 step235 (PivotSteps.append 8712 mask 18 5696 z236 z237 step236 (PivotSteps.append 8712 mask 18 5678 z237 z238 step237 (PivotSteps.append 8712 mask 18 5660 z238 z239 step238 (PivotSteps.append 8712 mask 18 5642 z239 z240 step239 (PivotSteps.append 8712 mask 18 5624 z240 z241 step240 (PivotSteps.append 8712 mask 18 5606 z241 z242 step241 (PivotSteps.append 8712 mask 18 5588 z242 z243 step242 (PivotSteps.append 8712 mask 18 5570 z243 z244 step243 (PivotSteps.append 8712 mask 18 5552 z244 z245 step244 (PivotSteps.append 8712 mask 18 5534 z245 z246 step245 (PivotSteps.append 8712 mask 18 5516 z246 z247 step246 (PivotSteps.append 8712 mask 18 5498 z247 z248 step247 (PivotSteps.append 8712 mask 19 5479 z248 z249 step248 (PivotSteps.append 8712 mask 19 5460 z249 z250 step249 (PivotSteps.append 8712 mask 19 5441 z250 z251 step250 (PivotSteps.append 8712 mask 19 5422 z251 z252 step251 (PivotSteps.append 8712 mask 19 5403 z252 z253 step252 (PivotSteps.append 8712 mask 19 5384 z253 z254 step253 (PivotSteps.append 8712 mask 19 5365 z254 z255 step254 (PivotSteps.append 8712 mask 19 5346 z255 z256 step255 (PivotSteps.append 8712 mask 19 5327 z256 z257 step256 (PivotSteps.append 8712 mask 19 5308 z257 z258 step257 (PivotSteps.append 8712 mask 19 5289 z258 z259 step258 (PivotSteps.append 8712 mask 19 5270 z259 z260 step259 (PivotSteps.append 8712 mask 19 5251 z260 z261 step260 (PivotSteps.append 8712 mask 19 5232 z261 z262 step261 (PivotSteps.append 8712 mask 19 5213 z262 z263 step262 (PivotSteps.append 8712 mask 20 5193 z263 z264 step263 (PivotSteps.append 8712 mask 20 5173 z264 z265 step264 (PivotSteps.append 8712 mask 20 5153 z265 z266 step265 (PivotSteps.append 8712 mask 20 5133 z266 z267 step266 (PivotSteps.append 8712 mask 20 5113 z267 z268 step267 (PivotSteps.append 8712 mask 20 5093 z268 z269 step268 (PivotSteps.append 8712 mask 20 5073 z269 z270 step269 (PivotSteps.append 8712 mask 20 5053 z270 z271 step270 (PivotSteps.append 8712 mask 20 5033 z271 z272 step271 (PivotSteps.append 8712 mask 20 5013 z272 z273 step272 (PivotSteps.append 8712 mask 20 4993 z273 z274 step273 (PivotSteps.append 8712 mask 20 4973 z274 z275 step274 (PivotSteps.append 8712 mask 21 4952 z275 z276 step275 (PivotSteps.append 8712 mask 21 4931 z276 z277 step276 (PivotSteps.append 8712 mask 21 4910 z277 z278 step277 (PivotSteps.append 8712 mask 21 4889 z278 z279 step278 (PivotSteps.append 8712 mask 21 4868 z279 z280 step279 (PivotSteps.append 8712 mask 21 4847 z280 z281 step280 (PivotSteps.append 8712 mask 21 4826 z281 z282 step281 (PivotSteps.append 8712 mask 21 4805 z282 z283 step282 (PivotSteps.append 8712 mask 21 4784 z283 z284 step283 (PivotSteps.append 8712 mask 21 4763 z284 z285 step284 (PivotSteps.append 8712 mask 21 4742 z285 z286 step285 (PivotSteps.append 8712 mask 22 4720 z286 z287 step286 (PivotSteps.append 8712 mask 22 4698 z287 z288 step287 (PivotSteps.append 8712 mask 22 4676 z288 z289 step288 (PivotSteps.append 8712 mask 22 4654 z289 z290 step289 (PivotSteps.append 8712 mask 22 4632 z290 z291 step290 (PivotSteps.append 8712 mask 22 4610 z291 z292 step291 (PivotSteps.append 8712 mask 22 4588 z292 z293 step292 (PivotSteps.append 8712 mask 22 4566 z293 z294 step293 (PivotSteps.append 8712 mask 22 4544 z294 z295 step294 (PivotSteps.append 8712 mask 23 4521 z295 z296 step295 (PivotSteps.append 8712 mask 23 4498 z296 z297 step296 (PivotSteps.append 8712 mask 23 4475 z297 z298 step297 (PivotSteps.append 8712 mask 23 4452 z298 z299 step298 (PivotSteps.append 8712 mask 23 4429 z299 z300 step299 (PivotSteps.append 8712 mask 23 4406 z300 z301 step300 (PivotSteps.append 8712 mask 23 4383 z301 z302 step301 (PivotSteps.append 8712 mask 23 4360 z302 z303 step302 (PivotSteps.append 8712 mask 23 4337 z303 z304 step303 (PivotSteps.append 8712 mask 24 4313 z304 z305 step304 (PivotSteps.append 8712 mask 24 4289 z305 z306 step305 (PivotSteps.append 8712 mask 24 4265 z306 z307 step306 (PivotSteps.append 8712 mask 24 4241 z307 z308 step307 (PivotSteps.append 8712 mask 24 4217 z308 z309 step308 (PivotSteps.append 8712 mask 24 4193 z309 z310 step309 (PivotSteps.append 8712 mask 24 4169 z310 z311 step310 (PivotSteps.append 8712 mask 25 4144 z311 z312 step311 (PivotSteps.append 8712 mask 25 4119 z312 z313 step312 (PivotSteps.append 8712 mask 25 4094 z313 z314 step313 (PivotSteps.append 8712 mask 25 4069 z314 z315 step314 (PivotSteps.append 8712 mask 25 4044 z315 z316 step315 (PivotSteps.append 8712 mask 25 4019 z316 z317 step316 (PivotSteps.append 8712 mask 26 3993 z317 z318 step317 (PivotSteps.append 8712 mask 26 3967 z318 z319 step318 (PivotSteps.append 8712 mask 26 3941 z319 z320 step319 (PivotSteps.append 8712 mask 26 3915 z320 z321 step320 (PivotSteps.append 8712 mask 26 3889 z321 z322 step321 (PivotSteps.append 8712 mask 26 3863 z322 z323 step322 (PivotSteps.append 8712 mask 27 3836 z323 z324 step323 (PivotSteps.append 8712 mask 27 3809 z324 z325 step324 (PivotSteps.append 8712 mask 27 3782 z325 z326 step325 (PivotSteps.append 8712 mask 27 3755 z326 z327 step326 (PivotSteps.append 8712 mask 27 3728 z327 z328 step327 (PivotSteps.append 8712 mask 28 3700 z328 z329 step328 (PivotSteps.append 8712 mask 28 3672 z329 z330 step329 (PivotSteps.append 8712 mask 28 3644 z330 z331 step330 (PivotSteps.append 8712 mask 28 3616 z331 z332 step331 (PivotSteps.append 8712 mask 28 3588 z332 z333 step332 (PivotSteps.append 8712 mask 29 3559 z333 z334 step333 (PivotSteps.append 8712 mask 29 3530 z334 z335 step334 (PivotSteps.append 8712 mask 29 3501 z335 z336 step335 (PivotSteps.append 8712 mask 29 3472 z336 z337 step336 (PivotSteps.append 8712 mask 30 3442 z337 z338 step337 (PivotSteps.append 8712 mask 30 3412 z338 z339 step338 (PivotSteps.append 8712 mask 30 3382 z339 z340 step339 (PivotSteps.append 8712 mask 30 3352 z340 z341 step340 (PivotSteps.append 8712 mask 31 3321 z341 z342 step341 (PivotSteps.append 8712 mask 31 3290 z342 z343 step342 (PivotSteps.append 8712 mask 31 3259 z343 z344 step343 (PivotSteps.append 8712 mask 32 3227 z344 z345 step344 (PivotSteps.append 8712 mask 32 3195 z345 z346 step345 (PivotSteps.append 8712 mask 32 3163 z346 z347 step346 (PivotSteps.append 8712 mask 33 3130 z347 z348 step347 (PivotSteps.append 8712 mask 33 3097 z348 z349 step348 (PivotSteps.append 8712 mask 33 3064 z349 z350 step349 (PivotSteps.append 8712 mask 34 3030 z350 z351 step350 (PivotSteps.append 8712 mask 34 2996 z351 z352 step351 (PivotSteps.append 8712 mask 34 2962 z352 z353 step352 (PivotSteps.append 8712 mask 35 2927 z353 z354 step353 (PivotSteps.append 8712 mask 35 2892 z354 z355 step354 (PivotSteps.append 8712 mask 36 2856 z355 z356 step355 (PivotSteps.append 8712 mask 36 2820 z356 z357 step356 (PivotSteps.append 8712 mask 37 2783 z357 z358 step357 (PivotSteps.append 8712 mask 37 2746 z358 z359 step358 (PivotSteps.append 8712 mask 38 2708 z359 z360 step359 (PivotSteps.append 8712 mask 38 2670 z360 z361 step360 (PivotSteps.append 8712 mask 39 2631 z361 z362 step361 (PivotSteps.append 8712 mask 39 2592 z362 z363 step362 (PivotSteps.append 8712 mask 40 2552 z363 z364 step363 (PivotSteps.append 8712 mask 40 2512 z364 z365 step364 (PivotSteps.append 8712 mask 41 2471 z365 z366 step365 (PivotSteps.append 8712 mask 42 2429 z366 z367 step366 (PivotSteps.append 8712 mask 43 2386 z367 z368 step367 (PivotSteps.append 8712 mask 43 2343 z368 z369 step368 (PivotSteps.append 8712 mask 44 2299 z369 z370 step369 (PivotSteps.append 8712 mask 45 2254 z370 z371 step370 (PivotSteps.append 8712 mask 46 2208 z371 z372 step371 (PivotSteps.append 8712 mask 47 2161 z372 z373 step372 (PivotSteps.append 8712 mask 48 2113 z373 z374 step373 (PivotSteps.append 8712 mask 49 2064 z374 z375 step374 (PivotSteps.append 8712 mask 50 2014 z375 z376 step375 (PivotSteps.append 8712 mask 51 1963 z376 z377 step376 (PivotSteps.append 8712 mask 53 1910 z377 z378 step377 (PivotSteps.append 8712 mask 54 1856 z378 z379 step378 (PivotSteps.append 8712 mask 56 1800 z379 z380 step379 (PivotSteps.append 8712 mask 58 1742 z380 z381 step380 (PivotSteps.append 8712 mask 60 1682 z381 z382 step381 (PivotSteps.append 8712 mask 62 1620 z382 z383 step382 (PivotSteps.append 8712 mask 64 1556 z383 z384 step383 (PivotSteps.append 8712 mask 67 1489 z384 z385 step384 (PivotSteps.append 8712 mask 70 1419 z385 z386 step385 (PivotSteps.append 8712 mask 73 1346 z386 z387 step386 (PivotSteps.append 8712 mask 77 1269 z387 z388 step387 (PivotSteps.append 8712 mask 82 1187 z388 z389 step388 (PivotSteps.append 8712 mask 88 1099 z389 z390 step389 (PivotSteps.append 8712 mask 95 1004 z390 z391 step390 (PivotSteps.append 8712 mask 104 900 z391 z392 step391 (PivotSteps.append 8712 mask 116 784 z392 z393 step392 (PivotSteps.append 8712 mask 133 651 z393 z394 step393 (PivotSteps.append 8712 mask 160 491 z394 z395 step394 (PivotSteps.append 8712 mask 212 279 z395 z396 step395 (PivotSteps.append 8712 mask 278 1 z396 z397 step396 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex8712

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness8712 : BoundedSquare 8 33 :=
  LiftTwo.bounded 8 33 Ex8712.P 8953 Ex8712.ops (by decide) (by decide) Ex8712.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness8712
