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
namespace Friedland.Binary.Ex9248
def P : Array Point := #[(217,6230121090,13243390130),(99,11425666897,3116232238),(195,12868829426,4238366007),(228,16823134417,14610691989),(108,7702272603,7209167052),(11,4648756593,1357970476),(67,2631883399,917081461),(248,10679196533,15965785611),(131,7001429512,12895027548),(125,3629580547,12123539092),(104,1043830062,10859163282),(236,7436689587,419980566),(201,9093022547,9100622931),(213,5241838101,2788573789),(78,3412707897,8047281902),(123,5723199198,9792451319),(92,3504320068,4202690752),(150,13317007886,4725240092),(229,13513506811,16552538136),(233,2996472583,10293731711),(56,13079180722,349375933),(130,11054670442,14064788833),(36,16793390899,14830428377),(73,10884297390,3403080981),(244,2923108077,7994479912),(194,114661865,9162971502),(25,2727303857,15122002283),(159,15489105537,11385027297),(205,2473699104,1490581367),(65,1680231638,3744626686),(137,14474640831,14080662943),(181,4211286946,79776131),(208,8746237204,174647439),(155,92928120,7219826176),(38,17012499778,6693086933),(80,9384383019,8360164825),(26,4827092987,12620498539),(187,9494353819,16792682932),(19,3439180444,13065309966),(176,12614186489,16102411434),(85,8687785012,11602101756),(121,10417953558,7109725064),(144,13320842014,11649487399),(219,1116347427,8172077859),(91,948454522,7044352828),(112,7073492121,14484559286),(81,5799468441,2310386537),(157,774459494,5187650938),(164,6458069615,6816652152),(53,8759064843,38212704),(142,9023388017,4943606886),(240,8539404930,5726945414),(114,5151193903,7686372942),(134,14424885183,3085931549),(249,7437158092,14337700221),(16,16485487043,2665190899),(141,12534785015,4471932616),(4,9317607731,703775688),(24,2888969235,12807223399),(185,17036197817,5538492856),(103,13134228780,14580520535),(182,2904264545,2355722128),(172,3631070994,1260173502),(161,10060155762,10643206703),(1,1076693936,13914431677),(223,15448101382,4502226800),(127,10489658886,13656221512),(86,750843994,10836418218),(63,10615550326,4599321063),(84,14645432160,14616500186),(224,15329222494,5705953021),(17,15069322788,1781215745),(49,9927584961,9016855780),(146,5828922088,8197621782),(57,12187661929,6330801770),(62,1077747588,16496317962),(37,10997694200,17077775461),(140,4348380875,1475972383),(115,3185037724,2057660953),(197,10032685199,7299706189),(21,8786199537,1831955275),(82,1206384020,5591631325),(247,13916254114,11745666060),(126,8388626648,3841417823),(28,10102731868,3950033510),(241,9826360814,11281771169),(227,10132691973,14497968538),(75,16951831467,17070607448),(32,15606828190,2743962365),(199,2667504741,13167659670),(188,7368529008,363653026),(139,10256455928,3220665295),(206,14664813597,4557630982),(222,2795305862,33719837),(166,8596481072,10281326868),(151,9415897784,6524071335),(74,1436244342,14811384926),(203,1028283730,14983503658),(216,7032576880,11102012430),(153,10216215666,2917582314),(254,12349849425,1816934710),(174,15325093643,1581971555),(148,1779861934,17130301199),(180,14612625802,9710562590),(168,11604269869,3337619764),(48,14681171259,1852080196),(183,11434044258,1539833324),(238,200917232,13159169677),(9,1912773092,16593945191),(243,9703305729,3015084888),(122,4972225973,12468336056),(18,15150811213,14824559753),(23,14977691686,2907353430),(34,11001150380,4805683098),(39,3244782400,6004165012),(10,3796214881,9479989134),(175,6419183696,13065726133),(101,14225181851,16956364896),(135,2005286886,9517193829),(71,16359727377,628587761),(202,16643068390,5145242145),(61,7784262878,5918602222),(235,9397394013,15231634495),(251,17177379639,649976181),(136,15603997382,12836325327)]
def ops : ℕ := 0x10008000000c004001400800180070028009002c010003400e0030013003c01400440120058017006001a0054019006c01e007001dfffc01f00980200088023009002500a402700a002a00ac02c00b402f00c003100c802e00d003500d803300dc03a00e003b00f003d00e403f00f804201040440114040011c046012404b012804c013c04dfffc04e01200500144053015005501600520158059015c05a017405e017005b017c0610180063019806d0188064019c06801ac069fffc06a01b006e01c407001bc07301d007201d407901d807801dc08001e807b01f007e01fc07d0208081020c08802140840228086022408d023808c022c08f024009502440920258094fffc0930264097026009b027009a027809f02800a1028809d02940a4028c0a702b80aa02980ab02a00b002b40af02cc0ac02d00b202d40b102d80b8fffc0b702e80b902ec0be02f40bc02fc0c003040c703080c303140ca03180cd03240c803480c403300ce033c0d403440d303540d903400d6035c0d8036c0dc03680df03800de03840dd0397fff03980e803880f3038c0e403a40e703a80eb03b00ef03b80f003d40f103c80f703e00f603d00fa03f40ff03e40fb03f00fe040410004081030417fff041010704181080428109043410b043011004441130448114043811504581170464118046c11d046811c047811f048012204901210498123049c12504a412804a812b04b012d04bbfff04c013204bc13504e413604ec13304dc13804e813c04f413f050413404f8143050014805081440518145052414a052c147053414f0530151fffc1500548154053815505581580568161055c15b057015e05801590574162059c15f058c165059016805b016605a416a05c416d05ac16e05bc17005c817305d017d05d817705f017b05e017905e817efffc17f0600183061018506181810624182061c18b062018a063818c0634191063c1a00640194064c1920654198066c196066419afffc19c067c19e06881a1068c19d06941a6069c1a806a81a906ac1ad06901ae06b01b006c81af06d01b306d81b106dc1bc06d41ba06e01bb06f41c006f81c106fc1c2072c1c3071c1c4fffc1c907141c607201ca07341cc073c1d107381d207501d0074c1d507581d707601d907681dc07781dd077c1e007841e407981e507881e3079c1e807a41ec07abfff07c01ed07ac1ee07d01f107c81ef07cc1f707d41f807f81f607e41fa07ec1fc07fc2000804205080c2090808206081c20d0810208082c20a083020e083c2110840214fffc212084c2150864216085c218086821c086c21e0874220089822808882230884224089c22508ac22908a822d08c022c08b823108bc23208cc236fffc23408d423708e023908ec23c08f423a08f824008fc2430918242091c2440920245092424a093024e093c2500934251092c253094825709502550958258096425a096c25c0978260fffc25f0974261099426b0988264099c26909a026a099826c09b826d09cc26f09c027109d827509c827709e027a09e427409f427b09f027e0a0027f0a07fff0a182830a1c2820a102880a2c28c0a282890a342900a3c28e0a482910a4c2960a642950a5c2940a6029b0a6829d0a7029f0a782a10a882a00a902a30a942a80a982a90aa82adfffc2ab0abc2b10ab82ac0adc2b40ac02b20acc2b90ae82b80ad42b60aec2be0af42bc0b002c10b082bf0b102c30b182c50b2c2ca0b3c2cc0b342d10b482cefffc2d00b4c2d50b582d40b602d70b642dd0b682db0b782df0b842e00b882dc0b8c2e50ba02e40b982ea0b9c2ec0ba42f10bb82ef0bd02f50bb42f20bc02f30bd82f90bdc2fc0bf7fff0be02fb0bf82fa0bfc3020c0c3010c143040c183070c2c30f0c003080c403090c3030a0c383110c4c3120c6c3170c5831d0c6031a0c503150c8031cfffc31e0c7c3190c8c3240c943210c883260ca43280ca832d0c9c32b0cb832c0cc43300cc83350ccc3340cd83380cdc33d0cf03390ce833b0cf83460cfc3400d083410d0c3440d17fff0d203490d3034b0d283470d343500d3834f0d483530d5c3560d503550d603590d6c35c0d7835a0d7c3600d883610d743630d903650d9c366fffc3680db03690dac36a0dc436f0db836d0dc03780dd03760dd43790de83770dfc37b0df037e0df43810e143840e083800e203830e183870e2438a0e2c3910e3438c0e3c38e0e5c3960e74398fffc39a0e6c39c0e6439e0e7c3a20e843a40e803a50e8c3a60e9c3ab0ea03aa0ea43ad0eb03ae0ebc3b80ec43b00ed03ba0ec83b90eec3bdfffc3bc0efc3c00f083ca0ef83c10f0c3c50f3448412144881228486122c48912344871238491123c4901230493124849a12504961260495126c4971274499127049e127c4a012843c6fffc4a212903c912944a312984a8129c4a912b04aa12b44ab12bc4ae12c84b012c44b312f04b412d44b612dc4ba12f44b912e04bf12f84bb13004c2fffc4c10f204c713104c313204c513184ca132c4c913304cd13444ce133c4d013484d4134c4d713544d613684d913604dc136c4dd13804df13784e2138c4e113a84e413984e513a03c4fffc4e70f3c4e913ac4ec13b84ef13b44f013c44f313d04f213d44f713d84f813e84f913f04fb13f44fe13fc50114005061408505140c507142050a1413fff142c3cb142450c143450f14385121444515144c519145051b145c510146051a145851c147451e147c52014885271490529148c52d1498521149452f14ac52814d053014dc3cc14a8538fffc53114b053314c852e14d453f14e853d14ec53614f853914f054015045441514542150c546151c5491528548152c54c153454f1538550fffc55115485551558553156c554155c558156455a157055d158455e157c56015905651588566159c56315a056915b056b15a856f15c457215b456e15c057315d457a15d857415dc3c7fffc57815f057d15fc58115e458015f8582161058715ec589160c58b161858a161458d1640588164458e163c58c164c5921650595165c596166059d166c599166bfff167c59c16805a1168859e168c5a616945a816905a716a45aa16b05ab16b45ae16c05b316bc5b516c45b216d05b916d85b816dc5ba16ec5bd16fc5c016f05c1170c3d1fffc5c517105c217185c716f85c917205ca17305cb17345ce17405cf17445d2174c5d517505d817585d917745d717685de17845df178c5db17705e217805e417985e5179c5edfffc5e817a45ea17b85f317ac5ec17c45f017bc5f417c85f617d45f817e45fa17f05fb17f85f717fc5fd1808600180460318206051818604181c60918283b3183060b0f3bfff183460f18446141840612185460e1860616185c6191868613187061d186c61f188061e188c621188862618a0625189c62a1890629fffc62b0f4862c18b862f18d063118b463018cc63218dc63618d463918f463a18f063b18e0640190463e18fc642190c645191c6441918649192c648192864c193464e193c65019483d30f40651194ffff195865419546571968658196465c196c65d197c65e1980663199066719846651998668198866919a866b19b066d19c066e19bc673fffc3da19c867119d067619d467819dc67919e867d19ec67c1a0067e19fc6811a146821a186831a246841a1c6881a2c68a1a3c68c1a346901a486941a4c6981a386911a546961a5c3d81a6469bfffc69a1a7469e1a946a11a7c69c1aa06a21a806a41a8c6a61aac6a71aa46aa1ab06ae1ab46af1ac86b11acc6b51ac06b61ad06b91adc6b8fffc6bc1af46be1ae86bf1aec6c31b006c11b086c51b106d01b1c6c61b206ca1b246cc1b2c6cd1b386d11b3c6d21b4c6d41b546d61b606d71b646db1b686e01b786dd1b906df1b943defffc6e11b706e91b886e61b9c3db1bac6e31ba06ee1ba86ec1bc06ed1bbc6f41bcc6f61bc46f51be06f21be46fa1bec6f71bf46fc1bf87001c046fffffc7040f807021c147031c187071c287091c2070c1c4870e1c4070f1c2c7131c5070d1c587111c5c7151c647181c6871d1c7071b1c7871f1c807221c847231c9c7261c947241ca43ddfffc72f1ca872c1cac7281cc072e1cd07321cb47351cc47371ccc7361ce073a1cf87391cf473b1cfc7401d047431cf07451d187471d247421d287441d2074c1d37fff1d2c74e1d3c7501d487511d507561d4c7581d5475a1d5c7591d6c75c1d747611d787601d7c7631d887651d907681d9c7661da87691dbc76b1db876d1db07701dc43dc1dc87741dcffff1dd87781ddc7791df47751de877e1e0877b1df07801dfc7831e107851e187881e047871e2478a1e2c78c1e3878f1e4478d1e50792fffc7981e4c7901e587951e5c7991e6c79e1e7079d1e6879f1e807a11e887a41e8c7a61e947a91e9c7aa1eac7ad1ea07ac1eb87af1ec07b11ec87b61ed07b71ed47b91ecc7b81ee83df1ef07bb1ef7fff1f107c31ef87c01efc7c21f047c61f1c7cd1f207c51f247ca1f2c7d01f3c7cc1f387d21f4c7d41f547d11f587d71f707d91f687dbfffc7d81f747de1f7c7e11f887e01f8c7e41f947e71f987e91fa07ed1fbc7eb1fa87ee1fb07f31fc07f11fd07f21fe07f61fd47fa1fdc7fb1fe47fd1ff080320007fe20108021ffc3e12004805fffc80620248072028808203480f203080b204480e204081320508122058815206881b207481c207881f209082120808232088825209c826fffc82b20a082a20c082920b081720b882d20d082f20c483220d883520e083920dc83320e883c20f483e20fc841210884021108432114846211c849212084a213884d214884b21303e5fffc3e2213c8512140853215c855215885b2150858216485e217c85a2188860218c8642184866219486721b4909242c90c243490a242090e244090f2447fff0f908682454912244c91a24609142458917246c919247491c2484923247c91e249892224a8920249092b249c92f24a492824c892d24b892c24c493024cc93724f093421b03e6fffc86924d493624e493d24fc93824ec93e250094124e89492510942250c9452528946252094e252c94c25349532540951253c9542554957256095221a89592578956fffc95f256c95c2574960258496a25689642588963259c96525a096b25b896c259896f25c096d25c497225d097325d897725e497b25f497c25d497825f898521ac3e8fffc97a0f5086e25fc98026049862608989260c9872620984263098a263898f264498d264099326489952650996265c99b2668998267899c266499d0f8c86f267ffff26809a126889a426949a726989a326a89a826a49ab26b09ae26c09af26c49b226cc9b526d09b626dc9b826e49ba26ec9bc27009be27049c327089c626f49c521c83d5271ffff0fa49c426fc9c927289c827309cb27349ce27449d527489d0274c9d427589d727609db27649da27749de27709df27809e127889e527989e4fffc3ea278c9e727a09e927b09ea27b89ed27bc9eb27cc9f027d09f227d49f627dc9f827ec9f927f09fa27f49fe2804a02280c9ff2810a002814a062824a072820a0a282ca0c21c03ebfffc8732838a122834a11283ca142858a10285ca192854a182868a1b2870a1e2874a1f2880a232884a222890a2628a0a25289ca2b28b4a2928a8a2cfffc87528b8a3128c8a2f28cca3428d8a3928c0a3c28dca3a28e0a4128f4a3b2900a3e2914a3f290ca422918a48291ca492928a442934a4f292ca512938a4c2940a532948a5521d03e729583ec2970a5a2980a582950a5dfffca5e296ca622964a6129a0a632990a65297ca6629a8a6729a4a6d29b8a6c29aca6f29c0a7129d4a7329d0a720fbca78fffca7629dca7e2a00a7a29eca7d29fca812a08a832a10a7c2a28a872a14a8c2a18a882a24a912a34a8b2a38a8f2a40a922a4ca942a54a9a2a64a962a60a9e2a84a9721d83ed2a77fff2a708712a7caa32a80aa22a94aa62aacaa42aa0aa92a9cab02ab0aaa2ab4aaf2ac8ab32ab8ab42ac4ab52ad8ab72ae4aba2af0abf2ae0abbfffcac12200ac22af8ac02b0cac42b18ac52b1cac92b20aca2b30acb2b38acd2b40acf2b44ad22b4cad42b58ad52b68ad72b60ad92b6cade2b74ae02b70ae22b84ae62b90ae521e03ee2208ae8fffcae72b8caeb2bb0aea2ba4aed2bb8af02bbcaf12bf4af22bd0af52bccaf92bd8afb2bdcaf82be8afc2bf8b002c08aff2c10b052c0cb06fffc8852c24b082c1cb0b2c40b0a2c38b0d2c30b132c3cb122c44b142c54b162c5cb192c6cb1a2c60b1c2c74b262c90b1f2c78b202c84b252c88b272ca4b282cb0b2b2cb8b2d22043f22cc8b2f2ca8b302cd3fff2cd4b332ce0b312cdcb362cecb3a2ce4b3c2cf4b3e2cfcb402d04b432d34b422d10b492d1cb482d28b462d30b502d2cb552d3ffff2d48b4e2d50b512d58b532d60b5b2d5cb592d78b5a2d70b5d2d84b5f2d90b602d88b632d94b662db4b682da4b6c2da8b6b2dd0b6f2db8b712dc0b722dccb762dd4b7922183f4fffc8842ddcb782de8b7b2df0b7e2dfcb7d2e00b812e08b832e10b852e1cb882e28b862e2cb8c2e34b8f2e44b8e2e50b902e4cb922e58b992e54b9b221cb97fffcb982e80b9f2e74b9a2e70ba12e78ba22e90ba32e9cba82e94ba62ea4bae2ea8bac2eb4bb02ec4baf2eccbb42ec8bb52ed8bb72ee4bba2ee0bbc2eecbbd2f00bbe220c3f02efcbc2fffcbc42f14bc62f0cbc72f28bce2f04bc82f2cbcc2f3cbc92f48bd12f58bd42f4cbd02f54bd72f60bd92f68bdb2f70be12f74be32f7cbe0fffcbe22f78be62f90be72f94be82fa4bea2fb0bee2fb4bf72facbf02fd0bf52fc4bf62fe4bfa2fecbfc2fe0bfd2ffcbfe3000c013008c03301cc053010c063028c083024c0c22203f1fffcc0b2224c0d3038c143040c0f3048c133058c193060c15305cc1a306cc203070c263084c1d308cc1e307cc243088c273094c2930a8c2b30a0c2cfffc88a30b4c2e30bcc3130c8c3530dcc3030d0c3630e0c3a30e4c3b30f0c3f30f8c4130f4c403108c433110c453118c473120c4a3130c4b3138c4d3140c493144c4f314cc5422303f7fffc88f3158c52315cc5e3168c593160c5b3170c603174c5f3184c633188c653198c6a3190c6731a0c6931b8c6d31b0c6b31ccc6f31c8c7031ecc71fffc88b31d0c7531f0c7831f4c7f3204c7e3200c833210c823218c85321cc8b3220c893228c8c3238c8d3244c94324cc8f3278c9f3280c90328cca43288ca13298ca532a8cab223841efffc3f5329cca832a4cac32b8cb332b4cb73630d8d3638d90363cd943644d92364cd96365cd983664d95367cd9a366cd9c3678d9d3680da33684da2fffc42332c0da632d0da4369cdad36a0da536a4dab36b8db036c4db336b0daf36f4db436d8db736e4db536c8dbb36e0dbc36e8dbf3700dc13708dc336f8dc4371cdca3720caf223442232c4cb5fffcdc53718dc932c8dcd3738dcb3740dcf3748dd13750ddb3758dd3375cdd83754dda378cddf3770dd93774dde3784de63788de03790de7fffccb932f0de537a0de932d8dea37c4deb37b0df237d0df537b4df337d8df737e4df037e8df837bcdfd37f0e0037ecdfe3804dff380ce023814e043818e08381ce0a3824cb82240420107c891fffccbe32fce0b3830e0f3834e0e3848e113850e133854e173858e1b3860e193868e1f3870e1e3874e22389ce233884e243894e2638a8e2d1087fff2248cc03880cbd38a4e2c38a0e2f38ace3338c4e2e38c0e3438d4e3638dce3838e4e3a38f0e3d38f8e3b38fce403904e423914e47390ce483910e463930e493928cc1224c424fffc8973308e4d3938e4f3948e4b3940e563944e55394ce573964e5b3960e5a3988e5c3974e60397ce613978e683990e653998e6339a4e6739a8e6bfffccc3228ce6c39b4e6f39c4e6e39c0e7239d0e7339d4e7739e8e7839e4e7b39fce7c39f4e803a04e833a14e7e3a08e873a10e883a18e893a2ce903a28e8c3a34e8e3a3ccc422884253317fff2254e922250cc93a50e913a54e9732e8e933a64e9d3a58e9b3a68e9e3a80e9c3a7cea23a84ea33a90ea53a9cea83aa4ea63aa8eab3ab0eae22a08963abffff3318cc73ac0c763ac4ead3acceb23ad4eb43ad8eb83adceb93af0ebd3aecebf3b00ebe3b04ec33b08ec53b20ec63b1cec43b24ecc3b28ecd3b2cece3b3ccc8226c3903330ed0332bfff3b60ed13b48ccd3b5ceda3b54ed63b6ced33b50ede3b80ed93b74edf3b90ee13b8cee53b88ee63b9ceeb3ba4ee83bb8eec3bc0eedfffccce333cccb3bc4eef3bc8ef43bdceea3bccef53be4ef63bfcefa3be0efb3bf0f003c04f023bf4f033c10f063c30f073c28f0b3c14f083c24f0d3c38f133c3cf123c54cd722904263343fff3348f183c5cf143c44f103c58f193c6cf1a3c74f1c3c84f1f3c98f1e3c8cf243c9cf223ca0f253ca4f2a3cacf2c3cc0f2d3cb8f313cccf2ffffcf323344f363cd0f3f3cd4c953ce4f373ce0f3c3cf4f3b3ce8f3e3d00f413d0cf473d10f493d18f453d20f4a3d2cf503d30f4e3d34f4f3d44f563d48f533d54f543d64cd3229442821e442a3d5ffff3d60f5a3d70f5b3d78f5d3d84f5f3d88f603d94f633d9cf663da0f6c3da8f6d3dc0f693dc4f6b3db8f753dd8f6f3dc8f733ddcf793dd0427fffcf7a229cf783decf7c3df4f7f3e10f7e3e00f823e0cf873e04f853e30f883e28f8b3e34f8e3e24f8f3e40f913e50f933e48f973e54f963e64f983e68f9b3e70cd822a8429335042b3e77fff22a4f9e3e7cfa03e84fa23e8cfa53e98fa73e90faa3ea4fab3ebcfac3eb4fb13ec8fae3eccfb03ed0fb73ed4fb63ee0fb93ef0fba10b3fff2298cd63ef4fbb3f00fbf3ef8fc13f10fc73f08fc53f18fc83f2cfce3f0cfcc3f34fc93f3cfd03f44fd23f4cfd63f54fd83f50fd73f64fda3f6cfdc3f78fdd3f84ce422b042dfffc8ab10bcfdf3f88fe33f80fe43f94fed3fa0fe93f98fee3fa8fe73facff13fbcff33fc8ff83fc0ff43fd4ff73fd8ff93fe8ffb3ff0ffd4004ffffffc4404000ffe40148c44009004400d0074021006403d00b402500a40310104035012405901440450134055017406d01a4061019407901d408d022407d01c40910214080cd522b4441fffc2c8409ccd94098cdc409502840a502a40ad02c40b902f40c902d40c503340d503440dd03640e503a40e103c40ed03d40fd03e410d044411d04110c4cdb339ffff41190454101042412104b413d049412904d41310514139050414d0544155056416105b415d05d416505e41690624171061417d060418d0644195069419cce222642c7419bfff41a8ce341a044241b506c41b907041bd07341ad07841c507241e907941ed08041f107e41fd07d4211081420d08742090864215088422508afffc443339908c423d08b423508e42450904249095424d09d425109a425d09b42790a0427d09c42850a2428d0a4429d0a542990a842a50aa42bd0ab42c10b342b10ae42b4ce5231c444231bfff33a50b242d10b542c50b642e50ba42dd0bc42f90bd42fd0c043110c343050bb43090c743150c643210cd43290cc43250cb43390cf43450d02317fff43510d243550d6435d0d343610d9436d0dc33b90df43810dd43990de438d0e143890e443950e8439d0ea43a50ec43ad0ee43b50f043c90f343d50ef43e50f143d0ce82324447fffd0f643dd0fb43f50fe43e10fa33a90ff484910148411004845213485121548592174869218486521d486d21e487121f48812244885222488d226fffd1024894ceb4415228489d23248d922948d523348dd22a48e523848b523b48d123f48e923c490923e490524348f52444921240492d2464925245493124a493d254440ccef232044a22611040f5ffff4959106441d255491d2574969258496525b497125d497d26749852604979268498d2624995269499127149a926c49ad26649b9278fffd10922b83d64429276442d27949dd27a49ed27d49b527f49f127e4a052804a092834a112864a152894a1d2884a4128a4a2d28d4a31272494122e4a3d2994a4d2984438cf12328445341ffff33dd1104a5110c4a6929b4a3929c4a7529f4a792a24a852a44a812a34a952a94aa12a64a9d2aa4aad2ac4ac12ae4ab52b24ad52af4ae92b6fffd1113414d084ac52be4aed1164af12bf4af52c04b092c14b152c74b192c84b0d2ce4b112cc4b252ca4b2d2cd4b412cf4b4d2d74b452d24b752de4b712e24b7d2d44420d092330463fffc44833691122340d044b6110f4b852e34b992e04b9d2ea4b912e94bad2ed4bb12e54bc52e84bbd2ee4bc92f54bc12f44bcd2f64be52ff4be92fefffc449448d30121f0cde4498c964c013024c113034c153064c313074c2130b4c353124c293094c5130f4c413164c4d30e4c553174c4531b4c613214c813254c713264434d0c232c4464c8bfff4c913274ca0d0b4ca5323448932c4cb932d4cad32a4cbd3314cc13334cd93324cdd3344cd53394cf53384d0d33a4d0933e4d153464d25344fffcd104d291184d1d34d4d393484d3d34b4d313504d4d3514d493544d5935a4d613554d6535c4d5d35f4d813644d6d36a4d993674d953684db536c4dbd3694dad36e44a4d0d234444cfffcc7a31e511321e91174dd13724dc13714dd93734ddd3784dd537a4de537b4df13814e313864df537e4e1d3894e2d3824e293884e353914e3d3922338d06449138efffd1254e40c924e513934e553994e5d3964e6139a4e6d39e4e713a34e7d39d4e913a04eb53ae4ea13ac4ea53ab4ea93b14ed53b04ed93b24ebd3b3449ccec21dc3f3fffc8cd344cce044a112a4edd3b44ee53b84ee93bd4eed3be4efd3c04f053bc4f093c64f293cf4f153cb4f353ce4f313d24f413d34f453d74f593d4fffcd0a22c512c44accdf4f553db4f613dc4f753d94f793df4f853da4f813e24fa13e74f8d3ec4fbd3e44fb53ee4fc93f04fc53f44fd53f34fdd3f64fe53f84fed3fd44bcd0e2398450343ffff345112d4ff13fe44b94024ffd3fa5005400500d4045015406503d40a503940950414125045414504d415505d41c505941a5061419507541bfffcd1644c4d11508941e44c142150814235099424507d427509542b50b143050a143150d143250cd43650d543750e943950e143d50ed43f50f1442511143e510144144ccd12233c44bfffc3720fe041a1064418105c4161054414104c4121044410103c40e103440c102c40a1024408101c4061014404100c40210044000ffc3fe0ff43fc113444e10d3fff0fd83d90ed43920dcc3510cbc30d0bac2c90a9c285098c241087c1fd076c1b9065c175054c131043c0ed032c0a9021c065010c0215119445512144344d0d15227041dfffcd175129132511d44d514d44e515545451254565149457516145b516945d517945c5165461518145f5189463519146751a946651d96965195695fffcd2844dd46851d547951d147851f147a520147b51f947f520547752094835215487521148651f5488522548b523148d523948a5add4915a51697524969b5b6d49744d4d1823a04655261136525bfff5269499526d49d52716985a6949e527d69d5a6569c5a7969f5a816a25a956a35a856a65a9d6a45aa16a95ae56b85aad6ba5ad96da5281138fffd4a152914a35ab96ac52896aa5abd6b15ac96c25af56b35af16bb5afd6be5b056c05b116c65b0d6c55b1d6c85b396d85b7d6d95b316d15b296c95b794a644e8d1922bc42e3469139fffd13d5b356d35b2c89a52956dc5b416dd5b856d55b816e35b516e25b916e55b9d6ea5bb16e85b996e95bad6ef5bb96fa5bed6fd5bf16fe346d13bfffc89e45114a75bd56ed5bc16f25bcd6f65bfd6f75c117065c017015c097035c1d7055c2170e5c297095c2d70f5c3171d5c497105c357115c517155c714a94514d2622c0430fffd14834b514652e14a852e54ab52b17175c617195c8971e5c7d7205c857235c957265c9d7245ca17295ca972b5cb172d5cb97365cc172f5cc5732fffcd2752ed14745254ba52f173353014be5cd17375cfd73a5ce573b5d0573e5d0d7405d157425d117465d1d7495d2174a5d2d74d5d397515d3d7535d417525d314bd452cd1d239c464234ffff52fd13c5d517555d5914a5d617595d7575b5d8175c5d857625d957635d997675d917685da976d5dad7695db176f5dc17725db97745dc5773fffc8d244f94c345397755de17765ddd77a5ded77d5df97825dfd7855e0d7845e197875e2178a5e2578b5e3578e5e317905e3d7945e457935e5979a5e657955e494c14530d2923a446bfffc3b644654aa52cd11520ed4b052b54ae53114c253194c753214c953154ca532d4cc533d4ce53354d553454d253694d053594dc536d4df53814dd45348d4fffd14f53794e10edd4e2538d4e6539d4e453a14d352bd48f51b544b50a54074f953c34e8537f4d7533b4c652f74b552b34a4526f493522b5e617975e754e94540d2c22cc433325cc9a3384cedfffcd1e33c0cf533c8cf833e4d253480cf633e8cf433ccd1c347cd2b34a8d3234b8d2f34c4d333520d4a3524d353534d6c352cd4cfffcd4e34d0d2133f8cdd32ecc9931dcc5530ccc112fbcbcd2eacb892d9cb452c8cb012b7cabd2a6ca79295ca35284c9f1273c9ad262c969251c9257ef97a45e714ec4544d5123a844f34c3fff456115422c94ea53957a153ad15253bd79f5e994ed5e817a55e9d7a85ea57aa5ead7ad5eb17ae5ebd7b35ec17b25ec57b55ed17b75ef17b9fffcd4f22e515953f115353f51565efd4f153cd7c153c17bb5ee17b65ee97be5f0d7c25f257cc5f1d7c85f397c65f297cf5f2d7cd5f417d25f4d7d15f597d85f514fe4554d6a23b846223ad157fffd47051bd15f540146c51ad4ff51a550154094ee540d505541150654315075421509542950d544150e543d511542d513545151e5465512fffd13f22d115c545d522545951a5455520548551853d14d452c549051b944c50a94084f993c44e893804d7933c4c692f84b592b44a49270493922c5f5d7d55f6951f4578d5423b0466fffd098114916654954b2548d5265f717d95fa57db5f8d7e05f757e15f917de5fad7e55fa17ec5fa97ee5fb57ef5fc57f35fc17f25fe57f65fd57f411a3fff426515a5491528549d7f75fe17fa5fed7fd5ff17ff52d17fe6009805600180b6035806600d807604580e604d80a603d80c605181260598187e75815604152b4584d5323544543541168fffcd6f54a552a54b581754b111a606581b606952f607181d6079820608581f6089824609582960a182760b582e60b18307e79f9c7efdf9ffffcd52456cd2254c182f54d511460cd53254b983253dd83160d183560e583660dd83860e983b60f183d60fd841610983e61018437e81fe17f01fa27f81b18611153445a8d6b23b446722e3fff45bd16745ad53854c5539611984a6125847612d8516139850614984f6165854614d857615585a6159858617585b617985c618185f6c65b1a45cffff22dd16d45a553354d986155018646199862618d86961a187561b586561ad87261c186c61cd87661c587461e58776c7d87861e987c6cedb1b8099b5c61ed54245c4d56236845645b3fff35555445505546550d882620187d621987e61fd88362058886239884621588b621d893623589462298926259fc16265fe38009fe27f9a00445bbfff34d954a551d548552d895623d897626189a626d89d62798a0627189f628d8a162898a462958a76299b1c62a58aa7f0a0248015fe47f11fa48095b7e62bd54545dcd582358453355ffff54e917054ed54e55358a8554519062b58ac62c18b462d58b162dd8b862d98ba62f18c46c81b1e6d75fc66cea06e6e06027811a06a80b202afffcd5b45c917855258b9554154f62ed54c62f58bf53d98c063098c363158be6325b1d63298c16cf1b806cfdb5e811db7f813a0287fa1fed7f2dfa9800dba063195544620d7423bc46c5549555631d8c8632d16063318cefffd8d2634d8d7633d8d163598d8637d8d963698dc63858de63758e4636d8e363958e2639d8e063a58ea63a18ebfffd15d55598e663b555363c18ec63b98f163d18f363d58f863e98f963bd8cd62ad889619d845608d8015f7d7bd5e6d7795d5d7355c4d6f15b3d6ad81a1b6163ed557463cd6d23c446a5563fff63fd55963f190063f955a640990163f5903641590764199046425908642990b80c590c6e8db606d7e00a6e860486f0a049823604a833e06b556ffff558990e557190d6441911644990f6459913645d91a647591c647d91b6d01b216479b3e6f11b826e89b62822a06c813202e8021fea7f21fa6822dbc564815644628d59236445721effff33ed55d45d9174559d922648d56564859246499925649db3d64a9bc364a592b8019ba56f1e00c6d060536f920976e9208c8142069833a08e23c15694635563fffd93064a0c9864b158464b593541d592e64c5b2664bd93c6da9b426579b836f41ba68249be9824206f813602b8025fe77f15fa38341c2864f558645d4cfc21f43f93568455fffd18b462556655ad56864d156c64c993364dd91564f9940650d9416509b48651193864fdb436c89b636d11b866f19b6470a9be570a5c4a11a7fff463156d35b917a55bd94555b956a651d94e65199486525962652d95f658596365a5b656e15b236d15c2b6e11be66f21ba76e1db676d19b248349be765915714638d5d236045dfffd192464d570464596054dd572659996a6595968659d96e65b596b65b197165d1be865bdb8a6e21b896601ba86fadc0c702dc0a7025c08701dc064653fff465553c45e5585561d973660d98166119826625986661598a661d9886d9998c6c95b8b6e31b476f25c346ea9bea6f39bac6e35b686d25b278345c12663558c4658d5c235c45145effff340517c562158a562d589663998b64e5990664598f665199666499a36ebdbae6eadc4b6eb5bcc6ea5bcb7035c727051c2c7131c6e71b5c6c46a999334dd55efffd16456359a4563d5a8665599766899a566999a76799b4a6da5bcf6ca1b8e6ec1bee7135c2d703dbed6f55bb36e45b6b6d35b2b8355c7167115ea45f4cfd21f83fa2287fff450558e56495aa45f9972564199866a59aa66a19ae66b19ab6db1bec66bdbf082e5c2f70ba0b670c60b482ce0b26f2a0b082be0ae82b60ac46608db55cffff56995ab460d591652999b66b59b166c19ba66cd9c86db61be6d2db8f6ec5bd16ca5bd38351bf58246073814602f8035feb7f25fa782ddbf168215a94664d24228041cfffcbf241d94f86fc907753d59756ca94f265c1b2d65d9c3070cdc4e7141c4f7145c588359cb0825207271be0d883de0f672c60f483ce0f283c60f0fffd5af46b9575569d9b7671511c6fbd9c770d5c0e2fcdc5271d1c8e72ca1bd71c1cb57349d1674e1cf4835e0b5824e071813e02d802dfe97f1dfa583e1d9e66c95c8465cd7023cc46f23cbfff35cd5ad56c59b6572d9b967259b467199b867299e76fcd9cb70c9bd270ddbf470e1c73723dc907245c967255c94724dc9272cdcb772d1e26fffc8dd34e15ac56c15ae673197866ed9ce67a59d067359eb6d31b6e6e41bcd6ec9c3a6fd9cb8725dc76714dc3d7041bf76f5dbb56e4db716d3db2e83e5cb6682967347bcd7223d046dfffcd0046019b556c95ce57b15cc66fd9e8673d9ea706d9d37065c18705dc167055c36704dc567045c987269c7872edcb97301cba73ddcf673d5d5afffd9ec46695b433fd59456cd9d25735a0c6d41a2a6e51a2c6dc9bb66f61c1c6fe5c3b72f1cbe726dc757151c397075bfb6f65bb76e55b736d45b2f81d5cf868b95eb47c0d7123d846efffda3368b518171e5a2f68c8d767271a6e69c1c5772f5c7a734dcd472fdcdb7355cd6803dcd982560fb83f613c84ee13a735e13884de13684d6134fffd99e34e5a9046b19ed67b99f07275a0d7165c7b7361cfa7369cc173f61bc756dd9f745dd7d73e60f5834e0b1823e06d812e029801dfe57f0dfa184e5dc068c15ed46acd7723e8476fffd1ad467558055d157e55f557c55ed57a55e557855dd57656d559557295c956e55b656dd5d4564d5d057455d2574d5ef57cd5d757b960e57c15f45831142fffd19c57c95cf56f159655fd55f54f551b53e54d752d549351c544f50b540b4fa53c74e953834d8533f4c752fb4b652b74a55273494522f84f5cde69cd60f46c4d3a22d8432fffd9f168c5a927309a7169c91f373edad6737dcfe7465d0073f1d1a7471d187479d1b84f9d1d8366160857e07084fe15c856e15a8566158855e156fffd99946c1a9169bd9ef68ada097265cc67155c777371cff7485d3a74e61bf7571d7e78a214377060fa836e0bb826607781560338045fef7f35fab8595da06b555fa47c8d7b23dc473fffc8e1565d5b8566159956ed5ba56f95da57555d657615d9576d5dc57755f857c565e59755f557dd5f6596565858356565845654594d652594565059dffff22d561257ed5df56fd59a560556054f951c53e94d852d949451c945050b940c4fa93c84e993844d893404c792fc4b692b84a5927449492308709de36b51655450cd5f23704586543fff47d199d566d67659e96746759a34731dc3e7315a356dbdcdd7381d017385d1f7515d20750dd427505d4074fdd3e74f5d3c74eddc27815de2fffda3646bd59e57e561057059f2683da99789da777791dc5768dd7c757dd487489d027389cc37279c7c7169c3c7069bf86f51bb46e49b706d39b2c870de066b5d67547b8d7523d44712177fff653d94c65355de655999a6545953674595267619f467d99f867e9a0b67d5a0e6841a37684da116849a146855a3868eda3d68fda396935a4cfffdad8585da9469d085c68e9a1767dd9d566f19a065dd95964e991863d98d462c989061b984c60a98085f997c45e897805d7973c5c696f85b596b48701e04690567247d8d7823e4472326ffff447d5a2748dd2456819f3751959c770dd447529d4b7711dc97729dc68375dc783fddcb8506163860615d85fe17e85f617c85ee17a85e617835e565747c561359e5a4e71f7fff727dbd6716dce37585d037495da576061c17721de9858a14078260fc836a0b8825a074814a0308039fec7f29fa88601e2b685959d4480c9c206039447dd5e635f95e059f5954fffd95759e195a655595c70fdc5c656dbfa7175c5e8485c5f847e11e847611c846e11a8466118845e1168456114844e112fffcd6157f919b58555e268f159f67e5a93693d9d469d9d5d773dda175fe1c578a6183859214277960fe83720ba826207681520328041fee7f31faa8481e076b6567e47d4d7a23e04706941a3e6945a527411d267417fff7535a547525d477799dd07731dcd779ddea87121c7860a18487221c68bde2f68bd61c98bce2f28bc62f08bbe2ee6861adafffda9569e1a447205c60728dd277425ce77579dce77b5da276021ca78aa18a857a146849210283820be827207a81620368051ff27f41fae8bd1e08695961446ccd3d22e8435fffd61858691f97581d677589d6375991b47591d6575bdd6875a616875add6a861a20e86161cb858620a8826208881e2068816204880e2028806200fffd1b257fd19e5859ca47209d2c8be1d4e7429ce877b1dd17829d70760a1cf78b218b85a6147849610383860bf827607b81660378055ff37f45faf8835da46a5967b47e0d7c23f047865e517ffffd97c227519f65ed5bd65f597e720dd8374adc8071fdc7e7635d8c762dd8a7625d88761dd867615d84793dde87935e4c792de4a7925e4847eda4022f3fff46d95e469e9a1f6955adc78b9e0c77c1dd27699d8e75b1d5174a1d067391cc47281c85718dc41707dbfd6f6dbb96e5db756d4db318be5e506a616194680d23227c41b34ed6004687fff46d5a426969a5857f5a57694da597325d4c87c61f0763dd4f87b61ec87ae1ea87a61e8879e1e687961e4878e1e287861e0877e1de35f565bfffd1fa587d9fb691511b8c01a5b69e59d96b75da9775a20b78b61ce783e18d85ae149849e105838e0c1827e07d816e039805dff57f4dfb187cde536a6d6024700d3c22f8438fffd1b7580d60176a9dab769ddb376b5dac76a1db486bddb086b61ac76bddae861e1a8869e1a686961a4868e1a286861a0867e19e867619c866e19afffd65a46e1d6e5701ca27399d2a8be9db27421d9077addd4782e20f87ca1d0794618c85aa148849a104838a0c0827a07c816a0388059ff47f49fb086b9e2f6a7167c47f4d7f23ec475fffd58257155c4570d5c2578d5c657f160458156225881628589161e587561c588d61b58ed63a58e563858dd63658d563458cd63258c563058bd62e59fd663fffd62158195e5571d5a1560d56154fd51d53ed4d952dd49551cd45150bd40d4fad3c94e9d3854d8d3414c7d2fd4b6d2b94a5d275494d2318831e0d6a6963c46f0d3e22f4436fffd5a40e4d5a344759bd67fda006881a196875c618852236884e2347285ca788c623088be22e88b622c88ae22a88a6228889e2268896224888e22211dd65c480162767f1a5c77bbfff8beda9d69ed9da6b79e5278c221187be1cd86ae189859e145848e101837e0bd826e079815e035804dff17f3dfad88cde0e68695a54484c9d206439546effff58f563e670164157a5a5d667d9c27395ca58746235895e2128955ceb86a62528946250893e24e893624c892e24a8926248891e246891624447f9660fffd62a5a015e17841a1c8bf1e3169d59d76b6de5488ca21087ba1cc86aa188859a144848a100837a0bc826a078815a0348049ff07f39fac8951dd56a5d63f46e4d3f22ec437686cd80fffda1e4805ae26b8568174bda4374b5e3c7645df174a5df278dde3677cde3477bde327a5de967a55e947a4de4e7a45e907a3de8e7a35e8cfffda4735011ba688564069f5a5e6a7de5878e1e1477d9dd776d5d9275c5d5074b9d0b73a5cc87299c847189c407079bfc6f69bb86e59b746d49b308961e926b7d68247f0d8323fc474fffd9e4678d9e26785642677d9de67759dc676da2268a1a486a05a806895a7e6b05a7c6afdabe6af5abc6aedaba6ae5ab86addab66ad5ab46acdab2fffdae4590daa06a09a636929a2667f59e567059a165fd95d64ed91963dd8d562cd89161bd84d60ad8095f9d7c55e8d7815d7d73d5c6d6f95b5d6b58bf9e9c6b096844808d8123f4479fffd60777e047b77d1e337a65e357a61e9a7a79e9b885623789e627889de27689d627489ce27289c627089be26e89b626c89ae26a89a6268899e266fffc459764dd735985d0d7959db78c05dd978f5df7784a25388ea21887da1d486ca19085ba14c84aa108839a0c4828a080817a03c8069ff87f59fb489f9e9d6b8d68347fcd8223f847a681da066815a046807fff688da2769899fe697da616a0db0a6b81b0869fdb066c15b046c0db026c05b006bfdafe6bf5afc6bedafa6be5af86bddaf6fffdae56b01a9e6a15a606919a2468099e066f999c65e995864d991463c98d062b988c61a984860998045f897c05e7977c5d697385c596f45b496b08bf5d956c1d6854810d86240847efffd165458d6256990d416995aa269a22e47651cea89ea2e08b7e2de8b762dc8b6e2da8b662d88b5e2d68b562d48b4e2d28b462d08b3e2ce8b362cc481cd60fffd1a35a19a667861ae68c09e3a6c35aa489f225688e221687d21d286c218e85b214a84a210683920c2828207e817203a8061ff67f51fb28b85e5c6b1964446f4d422300439fffdac410f16466a851a27431a296a9a2a0741e29e8a7629c8a6e29a8a662988a5e2968a562948a4e2928a462908a3e28e8a3628c8a2e28a8a26288fffd1c310e9aa85989df97855ae98bfe2e3670dac389ee25a88e621787d61d386c618f85b614b84a610783960c3828607f817603b8065ff77f55fb38a7de596c25687480cd84240047c5a27fff7845e137859e1a786de19787634a896e27d8b8a3468d163448d0e3428c0e3408cfe33e8cf633c8cee33a8ce63388cde3368cd63348cce332fffd65f76c5d6d774ddf5785de9f8c162e578e62a189fe25c88ee21987de1d586ce19185be14d84ae109839e0c5828e081817e03d806dff97f5dfb58d05e556c4568d4814d85240447d692d5e8fffda6a58a5a69699da6b77edd7278fdec47b0dec27a89ec07afdebe7af5ebc7aedeba7ae5eb87addeb67ad5eb47acdeb27ac5eb07abdeae6c31aeafffd6266a115e76925ea16a95e5a78ede1c77e9dd876d9d9675d1d5274c1d0e73b1cca72a1c867191c427081bfe6f71bba6e61b766d51b328c11ec56b2164546fcd44230443dfffd62c35796645995a036a8ddfc7985e3e797de5e7975e7e796de7c79ede7a795de7879dde7679d5e7479cde7279c5e7079bde6e79b5e6c79ade6a5a2bfff35156475825aa97b05ea36b15e627901e1e77f5dda76e1d9775d5d5374c5d0f73b5ccb72a5c877195c437085bff6f75bbb6e65b776d55b338d1de796b9d6684690d62237845a69b7fff6aadaa74695aae787de847a0de607a05e8079fdee479f5ee27b85ee07b7dede7b75edc7b6deda7b65ed87b5ded67b55ed47b4ded27b45ed06c39aecfffd1a86a19a6c7b19ea47a09e637905e2077f9ddb76e5d9875d9d5474c9d1073b9ccc72a9c887199c447089c006f79bbc6e69b786d59b348c19ee36b296484708d46230843e461962dfffd62b6a1daaa76e9a8889662c28b062c08afe2be8af62bc8aee2ba8ae62b88ade2b68ad62b48ace2b28ac62b08abe2ae8ab62ac8aae2aa5a23fff59291a76a25ea58d21acc8c222e66c422a28a0225e88f221a87e21d686d219285c214e84b210a83a20c68292082818203e8071ffa7f61fb68b11ee66bad6664608d67238c45ffffd6494711aac6b1da8a777232a89763288c9e3268c1e3248c8e3228c863208c7e31e8c7631c8c6e31a8c663188c5e3168c563148c4e3128c46310fffd66a4715aaf6a31ea78d2daee8c3a2ec8b2a2a88a1a264890a22087fa1dc86ea19885da15484ca11083ba0cc82aa088819a044808a0007f79fbc8cc1ee86c5968c4818d8a241848246fa3745829a8e6a37fff790a36e8c9636c8dae36a8da63688d9e3668d963648d8e3628d863608d7e35e8d7635c8d6e35a8d663588d5e3568d563544823fff6b25b0f5a2dee78d263298c262e78b0e2a38a0625f88f621b87e61d786d619385c614f84b610b83a60c78296083818603f8075ffb7f65fb78db5ec76bb56674704d63237c45bfffcd0246156086a2de867a15ea07ba5f0a7c25f087b95f067c15f047c0df027c05f007bfdefe7bf5efc7bedefa7be5ef87bddef67bd5ef47bcdef24824d655931acdfffdeea7b21ea67a21e647911e227801dde76f1d9a75e1d5674d1d1273c1cce72b1c8a71a1c467091c026f81bbe6e71b7a6d61b368d31f0c6a3d60b461cd0321fc3fbfffd64e5935e666ab5ea87b25f2e7b29f2c7cadf2a7badf077c9df267c95f247c8df227c85f207c7df1e7c75f1c7c6df1a7c65f187c5df167c55f145a49669fffdab07c2deec7b31eaa7a2de69791de25780dde176fdd9d75edd5974ddd1573cdcd172bdc8d71adc49709dc056f8dbc16e7db7d6d6db398d35f2d6b2d64f4718d47230c43ffffe3527c35f107ca1f298cae3908e3e38e8e3638c8e2e38a8e263888e1e3868e163848e0e3828e063808dfe37e8df637c8dee37a8de63788dde3767ab7fff7bb9ecf7c3a36f8d3a32c8c2a2e88b1a2a48a0a26088fa21c87ea1d886da19485ca15084ba10c83aa0c8829a084818a0408079ffc7f69fb88e45f2f6ba166c472cd64238045cfffe39659b5ace6b423708f563d48f4e3d28f463d08f3e3ce8f363cc8f2e3ca8f263c88f1e3c68f163c48f0e3c28f063c08efe3be8ef63bc8eee3bafffd66b6b4daef8e4a3718d3e32d8c2e2e98b162a58a0e26188fe21d87ee1d986de19585ce15184be10d83ae0c9829e085818e041807dffd7f6dfb98f59f356c4968e482cd87240c47f7bc5ad26b45f13fffdf307d45f507d3df4e7d35f4c7d2df4a7d25f487d1df467d15f447d0df427d05f407cfdf3e7cf5f3c7cedf3a7ce5f387cddf366c2daf0fffdf317c3deed7b2dea97a1de65790de2177fdddd76edd9975ddd5574cdd1173bdccd72adc89719dc45708dc016f7dbbd6e6db796d5db358f5df526b3d64b471cd4322fc43b46a51ca4727fff47a51e8479d1e647951e4478d1e247851e0477d1de47751dc476d1da47651d8475d1d647551d4474d1d247451d0473d1ce47351cc482bfff47211a64611162450111e43f10da42e109641d105240c100e3fb0fca3ea0f863d90f423c80efe3b70eba3a60e763950e323840dee3730daa8b1df536bc566e47a8d66238845e7d5ffff47adf547dd5f747dcdf727dc5f707dbdf6e7db5f6c7dadf6a7da5f687d9df667d95f647d8df627d85f607d7df5e7d75f5c7d6df5a7d65f58483bfff7d59f347c49ef07b39eac7a29e687919e247809de076f9d9c75e9d5874d9d1473c9cd072b9c8c71a9c487099c046f89bc06e79b7c6d69b388f69f786bd167047b0d682390460fffe3b86bcdb138e4e3b48ece3b28ec63b08ebe3ae8eb63ac8eae3aa8ea63a88e9e3a68e963a48e8e3a28e863a08e7e39e8e7639c8e6e39a8e66398fffdaf28f61ab18e523728d4232e8c322ea8b222a68a12262890221e87f21da86e219685d215284c210e83b20ca82a208681920428081ffe7f71fba8ed5f766c5d68f483cd8b241c4835a4e41efffe3b6906e41a9066418905e4169056414904e4129046410903e40e903640c902e40a9026408901e4069016404900e40290064008ffe3fefffd66f8f663b78e563738d4632f8c362eb8b262a78a16263890621f87f61db86e619785d615384c610f83b60cb82a608781960438085fff7f75fbb9071f326c516904830d8824104807e6df9afffdf987e5df967e55f947e4df927e45f907e3df8e7e35f8c7e2df8a7e25f887e1df867e15f847e0df827e05f807dfdf7e7df5f7c7dedf7afffdf777d55f337c45eef7b35eab7a25e677915e237805ddf76f5d9b75e5d5774d5d1373c5ccf72b5c8b71a5c477095c036f85bbf6e75b7b6d65b379075f996c556914834d892414481fffe3fc8fee3fa8fe63f88fde3f68fd63f48fce3f28fc63f08fbe3ee8fb63ec8fae3ea8fa63e88f9e3e68f963e48f8e3e28f863e08f7e3de8f763dc907ffff8f6e3b98e5e3758d4e3318c3e2ed8b2e2a98a1e265890e22187fe1dd86ee19985de15584ce11183be0cd82ae089819e045808e0017f7dfbd8ff5f796bd567147b4d692394461
open Friedland.Binary.PivotSteps
def mask := geometric 9248 9500
def z0 : State := (groupRows 9248 76 (row 8 34 34 P) 125 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 9248 mask 11 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 9248 mask 11 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 9248 mask 11 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 9248 mask 11 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 9248 mask 11 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 9248 mask 11 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 9248 mask 11 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 9248 mask 11 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 9248 mask 11 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 9248 mask 11 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 9248 mask 11 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 9248 mask 11 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 9248 mask 11 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 9248 mask 11 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 9248 mask 11 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 9248 mask 11 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 9248 mask 11 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 9248 mask 11 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 9248 mask 11 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 9248 mask 11 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 9248 mask 11 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 9248 mask 11 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 9248 mask 11 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 9248 mask 11 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 9248 mask 11 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 9248 mask 11 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 9248 mask 11 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 9248 mask 11 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 9248 mask 11 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 9248 mask 11 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 9248 mask 11 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 9248 mask 11 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 9248 mask 11 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 9248 mask 11 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 9248 mask 11 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 9248 mask 11 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 9248 mask 11 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 9248 mask 11 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 9248 mask 11 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 9248 mask 11 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 9248 mask 11 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 9248 mask 11 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 9248 mask 11 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 9248 mask 11 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 9248 mask 11 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 9248 mask 11 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 9248 mask 12 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 9248 mask 12 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 9248 mask 12 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 9248 mask 12 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 9248 mask 12 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 9248 mask 12 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 9248 mask 12 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 9248 mask 12 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 9248 mask 12 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 9248 mask 12 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 9248 mask 12 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 9248 mask 12 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 9248 mask 12 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 9248 mask 12 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 9248 mask 12 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 9248 mask 12 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 9248 mask 12 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 9248 mask 12 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 9248 mask 12 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 9248 mask 12 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 9248 mask 12 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 9248 mask 12 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 9248 mask 12 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 9248 mask 12 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 9248 mask 12 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 9248 mask 12 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 9248 mask 12 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 9248 mask 12 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 9248 mask 12 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 9248 mask 12 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 9248 mask 12 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 9248 mask 12 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 9248 mask 12 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 9248 mask 12 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 9248 mask 12 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 9248 mask 12 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 9248 mask 12 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 9248 mask 12 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 9248 mask 12 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 9248 mask 12 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 9248 mask 12 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 9248 mask 12 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 9248 mask 12 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 9248 mask 12 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 9248 mask 12 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 9248 mask 12 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 9248 mask 12 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 9248 mask 12 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 9248 mask 12 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 9248 mask 12 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 9248 mask 12 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 9248 mask 12 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 9248 mask 12 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 9248 mask 12 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 9248 mask 12 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 9248 mask 12 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 9248 mask 12 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 9248 mask 12 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 9248 mask 12 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 9248 mask 12 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 9248 mask 12 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 9248 mask 12 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 9248 mask 12 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 9248 mask 12 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 9248 mask 12 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 9248 mask 12 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 9248 mask 12 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 9248 mask 12 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 9248 mask 12 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 9248 mask 12 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 9248 mask 12 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 9248 mask 12 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 9248 mask 12 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 9248 mask 12 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 9248 mask 12 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 9248 mask 12 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 9248 mask 12 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 9248 mask 12 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 9248 mask 12 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 9248 mask 12 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 9248 mask 12 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 9248 mask 12 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 9248 mask 12 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 9248 mask 12 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 9248 mask 12 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 9248 mask 12 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 9248 mask 12 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 9248 mask 12 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 9248 mask 12 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 9248 mask 12 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 9248 mask 12 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 9248 mask 12 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 9248 mask 12 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 9248 mask 12 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 9248 mask 12 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 9248 mask 12 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 9248 mask 12 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 9248 mask 12 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 9248 mask 12 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 9248 mask 12 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 9248 mask 12 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 9248 mask 12 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 9248 mask 12 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 9248 mask 12 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 9248 mask 12 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 9248 mask 12 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 9248 mask 12 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 9248 mask 12 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 9248 mask 12 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 9248 mask 12 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 9248 mask 12 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 9248 mask 12 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 9248 mask 12 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 9248 mask 12 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 9248 mask 12 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 9248 mask 12 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 9248 mask 12 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 9248 mask 12 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 9248 mask 13 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 9248 mask 13 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 9248 mask 13 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 9248 mask 13 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 9248 mask 13 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 9248 mask 13 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 9248 mask 13 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 9248 mask 13 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 9248 mask 13 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 9248 mask 13 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 9248 mask 13 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 9248 mask 13 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 9248 mask 13 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 9248 mask 13 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 9248 mask 13 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 9248 mask 13 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 9248 mask 13 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 9248 mask 13 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 9248 mask 13 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 9248 mask 13 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 9248 mask 13 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 9248 mask 13 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 9248 mask 13 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 9248 mask 13 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 9248 mask 13 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 9248 mask 13 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 9248 mask 13 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 9248 mask 13 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 9248 mask 13 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 9248 mask 13 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 9248 mask 13 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 9248 mask 13 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 9248 mask 13 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 9248 mask 13 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 9248 mask 13 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 9248 mask 13 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 9248 mask 13 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 9248 mask 13 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 9248 mask 13 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 9248 mask 13 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 9248 mask 13 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 9248 mask 13 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 9248 mask 13 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 9248 mask 13 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 9248 mask 13 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 9248 mask 13 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 9248 mask 13 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 9248 mask 13 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 9248 mask 13 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 9248 mask 13 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 9248 mask 13 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 9248 mask 13 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 9248 mask 13 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 9248 mask 13 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 9248 mask 13 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 9248 mask 13 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 9248 mask 13 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 9248 mask 13 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 9248 mask 13 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 9248 mask 13 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 9248 mask 13 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 9248 mask 13 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 9248 mask 13 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 9248 mask 13 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 9248 mask 13 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 9248 mask 13 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 9248 mask 13 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 9248 mask 13 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 9248 mask 13 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 9248 mask 13 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 9248 mask 13 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 9248 mask 13 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 9248 mask 13 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 9248 mask 13 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 9248 mask 13 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 9248 mask 13 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 9248 mask 13 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 9248 mask 13 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 9248 mask 13 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 9248 mask 13 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 9248 mask 13 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 9248 mask 13 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 9248 mask 13 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 9248 mask 13 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 9248 mask 13 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 9248 mask 13 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 9248 mask 13 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 9248 mask 13 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 9248 mask 13 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 9248 mask 13 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 9248 mask 13 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 9248 mask 13 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 9248 mask 13 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 9248 mask 13 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 9248 mask 14 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 9248 mask 14 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 9248 mask 14 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 9248 mask 14 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 9248 mask 14 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 9248 mask 14 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 9248 mask 14 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 9248 mask 14 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 9248 mask 14 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 9248 mask 14 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 9248 mask 14 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 9248 mask 14 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 9248 mask 14 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 9248 mask 14 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 9248 mask 14 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 9248 mask 14 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 9248 mask 14 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 9248 mask 14 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 9248 mask 14 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 9248 mask 14 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 9248 mask 14 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 9248 mask 14 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 9248 mask 14 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 9248 mask 14 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 9248 mask 14 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 9248 mask 14 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 9248 mask 14 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 9248 mask 14 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 9248 mask 14 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 9248 mask 14 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 9248 mask 14 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 9248 mask 14 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 9248 mask 14 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 9248 mask 14 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 9248 mask 14 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 9248 mask 14 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 9248 mask 14 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 9248 mask 14 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 9248 mask 14 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 9248 mask 14 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 9248 mask 14 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 9248 mask 14 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 9248 mask 14 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 9248 mask 14 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 9248 mask 14 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 9248 mask 14 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 9248 mask 14 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 9248 mask 14 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 9248 mask 14 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 9248 mask 14 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 9248 mask 14 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 9248 mask 14 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 9248 mask 14 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 9248 mask 14 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 9248 mask 14 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 9248 mask 14 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 9248 mask 14 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 9248 mask 14 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 9248 mask 14 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 9248 mask 14 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 9248 mask 14 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 9248 mask 14 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 9248 mask 14 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 9248 mask 14 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 9248 mask 14 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 9248 mask 14 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 9248 mask 14 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 9248 mask 14 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 9248 mask 14 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 9248 mask 14 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 9248 mask 14 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 9248 mask 14 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 9248 mask 14 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 9248 mask 14 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 9248 mask 14 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 9248 mask 14 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 9248 mask 15 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 9248 mask 15 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 9248 mask 15 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 9248 mask 15 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 9248 mask 15 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 9248 mask 15 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 9248 mask 15 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 9248 mask 15 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 9248 mask 15 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 9248 mask 15 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 9248 mask 15 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 9248 mask 15 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 9248 mask 15 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 9248 mask 15 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 9248 mask 15 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 9248 mask 15 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 9248 mask 15 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 9248 mask 15 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 9248 mask 15 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 9248 mask 15 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 9248 mask 15 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 9248 mask 15 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 9248 mask 15 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 9248 mask 15 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 9248 mask 15 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 9248 mask 15 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 9248 mask 15 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 9248 mask 15 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 9248 mask 15 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 9248 mask 15 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 9248 mask 15 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 9248 mask 15 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 9248 mask 15 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 9248 mask 15 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 9248 mask 15 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 9248 mask 15 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 9248 mask 15 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 9248 mask 15 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 9248 mask 15 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 9248 mask 15 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 9248 mask 15 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 9248 mask 15 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 9248 mask 15 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 9248 mask 15 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 9248 mask 15 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 9248 mask 15 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 9248 mask 15 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 9248 mask 15 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 9248 mask 15 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 9248 mask 15 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 9248 mask 15 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 9248 mask 15 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 9248 mask 15 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 9248 mask 15 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 9248 mask 15 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 9248 mask 15 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 9248 mask 15 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 9248 mask 15 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 9248 mask 15 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 9248 mask 15 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 9248 mask 15 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 9248 mask 15 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 9248 mask 16 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 9248 mask 16 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 9248 mask 16 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 9248 mask 16 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 9248 mask 16 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 9248 mask 16 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 9248 mask 16 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 9248 mask 16 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 9248 mask 16 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 9248 mask 16 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 9248 mask 16 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 9248 mask 16 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 9248 mask 16 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 9248 mask 16 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 9248 mask 16 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 9248 mask 16 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 9248 mask 16 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 9248 mask 16 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 9248 mask 16 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 9248 mask 16 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 9248 mask 16 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 9248 mask 16 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 9248 mask 16 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 9248 mask 16 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 9248 mask 16 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 9248 mask 16 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 9248 mask 16 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 9248 mask 16 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 9248 mask 16 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 9248 mask 16 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 9248 mask 16 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 9248 mask 16 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 9248 mask 16 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 9248 mask 16 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 9248 mask 16 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 9248 mask 16 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 9248 mask 16 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 9248 mask 16 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 9248 mask 16 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 9248 mask 16 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 9248 mask 16 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 9248 mask 16 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 9248 mask 16 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 9248 mask 16 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 9248 mask 16 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 9248 mask 16 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 9248 mask 16 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 9248 mask 16 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 9248 mask 16 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 9248 mask 16 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 9248 mask 17 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 9248 mask 17 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 9248 mask 17 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 9248 mask 17 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 9248 mask 17 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 9248 mask 17 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 9248 mask 17 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 9248 mask 17 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 9248 mask 17 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 9248 mask 17 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 9248 mask 17 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 9248 mask 17 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 9248 mask 17 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 9248 mask 17 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 9248 mask 17 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 9248 mask 17 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 9248 mask 17 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 9248 mask 17 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 9248 mask 17 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 9248 mask 17 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 9248 mask 17 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 9248 mask 17 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 9248 mask 17 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 9248 mask 17 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 9248 mask 17 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 9248 mask 17 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 9248 mask 17 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 9248 mask 17 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 9248 mask 17 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 9248 mask 17 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 9248 mask 17 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 9248 mask 17 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 9248 mask 17 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 9248 mask 17 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 9248 mask 17 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 9248 mask 17 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 9248 mask 17 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 9248 mask 17 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 9248 mask 17 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 9248 mask 17 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 9248 mask 17 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 9248 mask 17 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 9248 mask 17 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 9248 mask 17 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 9248 mask 18 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 9248 mask 18 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 9248 mask 18 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 9248 mask 18 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 9248 mask 18 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 9248 mask 18 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 9248 mask 18 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 9248 mask 18 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 9248 mask 18 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 9248 mask 18 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 9248 mask 18 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 9248 mask 18 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 9248 mask 18 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 9248 mask 18 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 9248 mask 18 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 9248 mask 18 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 9248 mask 18 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 9248 mask 18 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 9248 mask 18 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 9248 mask 18 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 9248 mask 18 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 9248 mask 18 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 9248 mask 18 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 9248 mask 18 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 9248 mask 18 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 9248 mask 18 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 9248 mask 18 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 9248 mask 18 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 9248 mask 18 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 9248 mask 18 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 9248 mask 18 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 9248 mask 18 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 9248 mask 18 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 9248 mask 18 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 9248 mask 18 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 9248 mask 18 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 9248 mask 19 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 9248 mask 19 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 9248 mask 19 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 9248 mask 19 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 9248 mask 19 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 9248 mask 19 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 9248 mask 19 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 9248 mask 19 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 9248 mask 19 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 9248 mask 19 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 9248 mask 19 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 9248 mask 19 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 9248 mask 19 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 9248 mask 19 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 9248 mask 19 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 9248 mask 19 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 9248 mask 19 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 9248 mask 19 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 9248 mask 19 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 9248 mask 19 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 9248 mask 19 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 9248 mask 19 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 9248 mask 19 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 9248 mask 19 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 9248 mask 19 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 9248 mask 19 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 9248 mask 19 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 9248 mask 19 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 9248 mask 19 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 9248 mask 19 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 9248 mask 20 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 9248 mask 20 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 9248 mask 20 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 9248 mask 20 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 9248 mask 20 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 9248 mask 20 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 9248 mask 20 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 9248 mask 20 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 9248 mask 20 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 9248 mask 20 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 9248 mask 20 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 9248 mask 20 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 9248 mask 20 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 9248 mask 20 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 9248 mask 20 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 9248 mask 20 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 9248 mask 20 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 9248 mask 20 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 9248 mask 20 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 9248 mask 20 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 9248 mask 20 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 9248 mask 20 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 9248 mask 20 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 9248 mask 20 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 9248 mask 20 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 9248 mask 20 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 9248 mask 20 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 9248 mask 20 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 9248 mask 21 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 9248 mask 21 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 9248 mask 21 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 9248 mask 21 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 9248 mask 21 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 9248 mask 21 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 9248 mask 21 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 9248 mask 21 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 9248 mask 21 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 9248 mask 21 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 9248 mask 21 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 9248 mask 21 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 9248 mask 21 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 9248 mask 21 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 9248 mask 21 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 9248 mask 21 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 9248 mask 21 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 9248 mask 21 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 9248 mask 21 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 9248 mask 21 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 9248 mask 21 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 9248 mask 21 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 9248 mask 22 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 9248 mask 22 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 9248 mask 22 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 9248 mask 22 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 9248 mask 22 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 9248 mask 22 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 9248 mask 22 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 9248 mask 22 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 9248 mask 22 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 9248 mask 22 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 9248 mask 22 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 9248 mask 22 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 9248 mask 22 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 9248 mask 22 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 9248 mask 22 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 9248 mask 22 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 9248 mask 22 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 9248 mask 22 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 9248 mask 22 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 9248 mask 22 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 9248 mask 23 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 9248 mask 23 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 9248 mask 23 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 9248 mask 23 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 9248 mask 23 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 9248 mask 23 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 9248 mask 23 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 9248 mask 23 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 9248 mask 23 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 9248 mask 23 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 9248 mask 23 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 9248 mask 23 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 9248 mask 23 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 9248 mask 23 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 9248 mask 23 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 9248 mask 23 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 9248 mask 23 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 9248 mask 23 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 9248 mask 24 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 9248 mask 24 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 9248 mask 24 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 9248 mask 24 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 9248 mask 24 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 9248 mask 24 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 9248 mask 24 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 9248 mask 24 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 9248 mask 24 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 9248 mask 24 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 9248 mask 24 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 9248 mask 24 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 9248 mask 24 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 9248 mask 24 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 9248 mask 25 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 9248 mask 25 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 9248 mask 25 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 9248 mask 25 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 9248 mask 25 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 9248 mask 25 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 9248 mask 25 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 9248 mask 25 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 9248 mask 25 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 9248 mask 25 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 9248 mask 25 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 9248 mask 25 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 9248 mask 25 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 9248 mask 25 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 9248 mask 26 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 9248 mask 26 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 9248 mask 26 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 9248 mask 26 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 9248 mask 26 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 9248 mask 26 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 9248 mask 26 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 9248 mask 26 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 9248 mask 26 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 9248 mask 26 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 9248 mask 26 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 9248 mask 26 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 9248 mask 27 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 9248 mask 27 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 9248 mask 27 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 9248 mask 27 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 9248 mask 27 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 9248 mask 27 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 9248 mask 27 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 9248 mask 27 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 9248 mask 27 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 9248 mask 27 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 9248 mask 27 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 9248 mask 27 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 9248 mask 28 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 9248 mask 28 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 9248 mask 28 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 9248 mask 28 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 9248 mask 28 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 9248 mask 28 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 9248 mask 28 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 9248 mask 28 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 9248 mask 28 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 9248 mask 28 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 9248 mask 29 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 9248 mask 29 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 9248 mask 29 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 9248 mask 29 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 9248 mask 29 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 9248 mask 29 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 9248 mask 29 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 9248 mask 29 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 9248 mask 30 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 9248 mask 30 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 9248 mask 30 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 9248 mask 30 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 9248 mask 30 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 9248 mask 30 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 9248 mask 30 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 9248 mask 30 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 9248 mask 31 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 9248 mask 31 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 9248 mask 31 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 9248 mask 31 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 9248 mask 31 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 9248 mask 31 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 9248 mask 31 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 9248 mask 31 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 9248 mask 32 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 9248 mask 32 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 9248 mask 32 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 9248 mask 32 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 9248 mask 32 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 9248 mask 32 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 9248 mask 33 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 9248 mask 33 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 9248 mask 33 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 9248 mask 33 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 9248 mask 33 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 9248 mask 33 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 9248 mask 34 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 9248 mask 34 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 9248 mask 34 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 9248 mask 34 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 9248 mask 34 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 9248 mask 34 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 9248 mask 35 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 9248 mask 35 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 9248 mask 35 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 9248 mask 35 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 9248 mask 36 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 9248 mask 36 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 9248 mask 36 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 9248 mask 36 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 9248 mask 36 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 9248 mask 36 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 9248 mask 37 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 9248 mask 37 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 9248 mask 37 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 9248 mask 37 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 9248 mask 38 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 9248 mask 38 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 9248 mask 38 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 9248 mask 38 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 9248 mask 39 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 9248 mask 39 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 9248 mask 39 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 9248 mask 39 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 9248 mask 40 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 9248 mask 40 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 9248 mask 41 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 9248 mask 41 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 9248 mask 41 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 9248 mask 41 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 9248 mask 42 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 9248 mask 42 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 9248 mask 43 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 9248 mask 43 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 9248 mask 43 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 9248 mask 43 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 9248 mask 44 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 9248 mask 44 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 9248 mask 45 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 9248 mask 45 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 9248 mask 46 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 9248 mask 46 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 9248 mask 47 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 9248 mask 47 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 9248 mask 48 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 9248 mask 48 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 9248 mask 49 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 9248 mask 49 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 9248 mask 50 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 9248 mask 50 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 9248 mask 51 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 9248 mask 51 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 9248 mask 52 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 9248 mask 52 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 9248 mask 53 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 9248 mask 53 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 9248 mask 55 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 9248 mask 55 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 9248 mask 56 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 9248 mask 56 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 9248 mask 58 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 9248 mask 58 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 9248 mask 60 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 9248 mask 60 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 9248 mask 62 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 9248 mask 62 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 9248 mask 64 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 9248 mask 64 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 9248 mask 67 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 9248 mask 67 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 9248 mask 69 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 9248 mask 69 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 9248 mask 73 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 9248 mask 73 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 9248 mask 76 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 9248 mask 76 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 9248 mask 81 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 9248 mask 81 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 9248 mask 86 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 9248 mask 86 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 9248 mask 92 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 9248 mask 92 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 9248 mask 100 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 9248 mask 100 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 9248 mask 109 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 9248 mask 109 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 9248 mask 123 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 9248 mask 123 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 9248 mask 142 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 9248 mask 142 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 9248 mask 174 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 9248 mask 174 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 9248 mask 240 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 9248 mask 240 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 9248 mask 220 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 9248 mask 220 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 9248 mask 1 z421 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 34 34 125 P 9497 ops=true :=
  PivotSteps.verify_of_pass 8 34 34 125 P 9497 ops (by decide) (by decide)
    (PivotSteps.append 9248 mask 11 9486 z0 z1 step0 (PivotSteps.append 9248 mask 11 9475 z1 z2 step1 (PivotSteps.append 9248 mask 11 9464 z2 z3 step2 (PivotSteps.append 9248 mask 11 9453 z3 z4 step3 (PivotSteps.append 9248 mask 11 9442 z4 z5 step4 (PivotSteps.append 9248 mask 11 9431 z5 z6 step5 (PivotSteps.append 9248 mask 11 9420 z6 z7 step6 (PivotSteps.append 9248 mask 11 9409 z7 z8 step7 (PivotSteps.append 9248 mask 11 9398 z8 z9 step8 (PivotSteps.append 9248 mask 11 9387 z9 z10 step9 (PivotSteps.append 9248 mask 11 9376 z10 z11 step10 (PivotSteps.append 9248 mask 11 9365 z11 z12 step11 (PivotSteps.append 9248 mask 11 9354 z12 z13 step12 (PivotSteps.append 9248 mask 11 9343 z13 z14 step13 (PivotSteps.append 9248 mask 11 9332 z14 z15 step14 (PivotSteps.append 9248 mask 11 9321 z15 z16 step15 (PivotSteps.append 9248 mask 11 9310 z16 z17 step16 (PivotSteps.append 9248 mask 11 9299 z17 z18 step17 (PivotSteps.append 9248 mask 11 9288 z18 z19 step18 (PivotSteps.append 9248 mask 11 9277 z19 z20 step19 (PivotSteps.append 9248 mask 11 9266 z20 z21 step20 (PivotSteps.append 9248 mask 11 9255 z21 z22 step21 (PivotSteps.append 9248 mask 11 9244 z22 z23 step22 (PivotSteps.append 9248 mask 12 9232 z23 z24 step23 (PivotSteps.append 9248 mask 12 9220 z24 z25 step24 (PivotSteps.append 9248 mask 12 9208 z25 z26 step25 (PivotSteps.append 9248 mask 12 9196 z26 z27 step26 (PivotSteps.append 9248 mask 12 9184 z27 z28 step27 (PivotSteps.append 9248 mask 12 9172 z28 z29 step28 (PivotSteps.append 9248 mask 12 9160 z29 z30 step29 (PivotSteps.append 9248 mask 12 9148 z30 z31 step30 (PivotSteps.append 9248 mask 12 9136 z31 z32 step31 (PivotSteps.append 9248 mask 12 9124 z32 z33 step32 (PivotSteps.append 9248 mask 12 9112 z33 z34 step33 (PivotSteps.append 9248 mask 12 9100 z34 z35 step34 (PivotSteps.append 9248 mask 12 9088 z35 z36 step35 (PivotSteps.append 9248 mask 12 9076 z36 z37 step36 (PivotSteps.append 9248 mask 12 9064 z37 z38 step37 (PivotSteps.append 9248 mask 12 9052 z38 z39 step38 (PivotSteps.append 9248 mask 12 9040 z39 z40 step39 (PivotSteps.append 9248 mask 12 9028 z40 z41 step40 (PivotSteps.append 9248 mask 12 9016 z41 z42 step41 (PivotSteps.append 9248 mask 12 9004 z42 z43 step42 (PivotSteps.append 9248 mask 12 8992 z43 z44 step43 (PivotSteps.append 9248 mask 12 8980 z44 z45 step44 (PivotSteps.append 9248 mask 12 8968 z45 z46 step45 (PivotSteps.append 9248 mask 12 8956 z46 z47 step46 (PivotSteps.append 9248 mask 12 8944 z47 z48 step47 (PivotSteps.append 9248 mask 12 8932 z48 z49 step48 (PivotSteps.append 9248 mask 12 8920 z49 z50 step49 (PivotSteps.append 9248 mask 12 8908 z50 z51 step50 (PivotSteps.append 9248 mask 12 8896 z51 z52 step51 (PivotSteps.append 9248 mask 12 8884 z52 z53 step52 (PivotSteps.append 9248 mask 12 8872 z53 z54 step53 (PivotSteps.append 9248 mask 12 8860 z54 z55 step54 (PivotSteps.append 9248 mask 12 8848 z55 z56 step55 (PivotSteps.append 9248 mask 12 8836 z56 z57 step56 (PivotSteps.append 9248 mask 12 8824 z57 z58 step57 (PivotSteps.append 9248 mask 12 8812 z58 z59 step58 (PivotSteps.append 9248 mask 12 8800 z59 z60 step59 (PivotSteps.append 9248 mask 12 8788 z60 z61 step60 (PivotSteps.append 9248 mask 12 8776 z61 z62 step61 (PivotSteps.append 9248 mask 12 8764 z62 z63 step62 (PivotSteps.append 9248 mask 12 8752 z63 z64 step63 (PivotSteps.append 9248 mask 12 8740 z64 z65 step64 (PivotSteps.append 9248 mask 12 8728 z65 z66 step65 (PivotSteps.append 9248 mask 12 8716 z66 z67 step66 (PivotSteps.append 9248 mask 12 8704 z67 z68 step67 (PivotSteps.append 9248 mask 12 8692 z68 z69 step68 (PivotSteps.append 9248 mask 12 8680 z69 z70 step69 (PivotSteps.append 9248 mask 12 8668 z70 z71 step70 (PivotSteps.append 9248 mask 12 8656 z71 z72 step71 (PivotSteps.append 9248 mask 12 8644 z72 z73 step72 (PivotSteps.append 9248 mask 12 8632 z73 z74 step73 (PivotSteps.append 9248 mask 12 8620 z74 z75 step74 (PivotSteps.append 9248 mask 12 8608 z75 z76 step75 (PivotSteps.append 9248 mask 12 8596 z76 z77 step76 (PivotSteps.append 9248 mask 12 8584 z77 z78 step77 (PivotSteps.append 9248 mask 12 8572 z78 z79 step78 (PivotSteps.append 9248 mask 12 8560 z79 z80 step79 (PivotSteps.append 9248 mask 12 8548 z80 z81 step80 (PivotSteps.append 9248 mask 12 8536 z81 z82 step81 (PivotSteps.append 9248 mask 13 8523 z82 z83 step82 (PivotSteps.append 9248 mask 13 8510 z83 z84 step83 (PivotSteps.append 9248 mask 13 8497 z84 z85 step84 (PivotSteps.append 9248 mask 13 8484 z85 z86 step85 (PivotSteps.append 9248 mask 13 8471 z86 z87 step86 (PivotSteps.append 9248 mask 13 8458 z87 z88 step87 (PivotSteps.append 9248 mask 13 8445 z88 z89 step88 (PivotSteps.append 9248 mask 13 8432 z89 z90 step89 (PivotSteps.append 9248 mask 13 8419 z90 z91 step90 (PivotSteps.append 9248 mask 13 8406 z91 z92 step91 (PivotSteps.append 9248 mask 13 8393 z92 z93 step92 (PivotSteps.append 9248 mask 13 8380 z93 z94 step93 (PivotSteps.append 9248 mask 13 8367 z94 z95 step94 (PivotSteps.append 9248 mask 13 8354 z95 z96 step95 (PivotSteps.append 9248 mask 13 8341 z96 z97 step96 (PivotSteps.append 9248 mask 13 8328 z97 z98 step97 (PivotSteps.append 9248 mask 13 8315 z98 z99 step98 (PivotSteps.append 9248 mask 13 8302 z99 z100 step99 (PivotSteps.append 9248 mask 13 8289 z100 z101 step100 (PivotSteps.append 9248 mask 13 8276 z101 z102 step101 (PivotSteps.append 9248 mask 13 8263 z102 z103 step102 (PivotSteps.append 9248 mask 13 8250 z103 z104 step103 (PivotSteps.append 9248 mask 13 8237 z104 z105 step104 (PivotSteps.append 9248 mask 13 8224 z105 z106 step105 (PivotSteps.append 9248 mask 13 8211 z106 z107 step106 (PivotSteps.append 9248 mask 13 8198 z107 z108 step107 (PivotSteps.append 9248 mask 13 8185 z108 z109 step108 (PivotSteps.append 9248 mask 13 8172 z109 z110 step109 (PivotSteps.append 9248 mask 13 8159 z110 z111 step110 (PivotSteps.append 9248 mask 13 8146 z111 z112 step111 (PivotSteps.append 9248 mask 13 8133 z112 z113 step112 (PivotSteps.append 9248 mask 13 8120 z113 z114 step113 (PivotSteps.append 9248 mask 13 8107 z114 z115 step114 (PivotSteps.append 9248 mask 13 8094 z115 z116 step115 (PivotSteps.append 9248 mask 13 8081 z116 z117 step116 (PivotSteps.append 9248 mask 13 8068 z117 z118 step117 (PivotSteps.append 9248 mask 13 8055 z118 z119 step118 (PivotSteps.append 9248 mask 13 8042 z119 z120 step119 (PivotSteps.append 9248 mask 13 8029 z120 z121 step120 (PivotSteps.append 9248 mask 13 8016 z121 z122 step121 (PivotSteps.append 9248 mask 13 8003 z122 z123 step122 (PivotSteps.append 9248 mask 13 7990 z123 z124 step123 (PivotSteps.append 9248 mask 13 7977 z124 z125 step124 (PivotSteps.append 9248 mask 13 7964 z125 z126 step125 (PivotSteps.append 9248 mask 13 7951 z126 z127 step126 (PivotSteps.append 9248 mask 13 7938 z127 z128 step127 (PivotSteps.append 9248 mask 13 7925 z128 z129 step128 (PivotSteps.append 9248 mask 14 7911 z129 z130 step129 (PivotSteps.append 9248 mask 14 7897 z130 z131 step130 (PivotSteps.append 9248 mask 14 7883 z131 z132 step131 (PivotSteps.append 9248 mask 14 7869 z132 z133 step132 (PivotSteps.append 9248 mask 14 7855 z133 z134 step133 (PivotSteps.append 9248 mask 14 7841 z134 z135 step134 (PivotSteps.append 9248 mask 14 7827 z135 z136 step135 (PivotSteps.append 9248 mask 14 7813 z136 z137 step136 (PivotSteps.append 9248 mask 14 7799 z137 z138 step137 (PivotSteps.append 9248 mask 14 7785 z138 z139 step138 (PivotSteps.append 9248 mask 14 7771 z139 z140 step139 (PivotSteps.append 9248 mask 14 7757 z140 z141 step140 (PivotSteps.append 9248 mask 14 7743 z141 z142 step141 (PivotSteps.append 9248 mask 14 7729 z142 z143 step142 (PivotSteps.append 9248 mask 14 7715 z143 z144 step143 (PivotSteps.append 9248 mask 14 7701 z144 z145 step144 (PivotSteps.append 9248 mask 14 7687 z145 z146 step145 (PivotSteps.append 9248 mask 14 7673 z146 z147 step146 (PivotSteps.append 9248 mask 14 7659 z147 z148 step147 (PivotSteps.append 9248 mask 14 7645 z148 z149 step148 (PivotSteps.append 9248 mask 14 7631 z149 z150 step149 (PivotSteps.append 9248 mask 14 7617 z150 z151 step150 (PivotSteps.append 9248 mask 14 7603 z151 z152 step151 (PivotSteps.append 9248 mask 14 7589 z152 z153 step152 (PivotSteps.append 9248 mask 14 7575 z153 z154 step153 (PivotSteps.append 9248 mask 14 7561 z154 z155 step154 (PivotSteps.append 9248 mask 14 7547 z155 z156 step155 (PivotSteps.append 9248 mask 14 7533 z156 z157 step156 (PivotSteps.append 9248 mask 14 7519 z157 z158 step157 (PivotSteps.append 9248 mask 14 7505 z158 z159 step158 (PivotSteps.append 9248 mask 14 7491 z159 z160 step159 (PivotSteps.append 9248 mask 14 7477 z160 z161 step160 (PivotSteps.append 9248 mask 14 7463 z161 z162 step161 (PivotSteps.append 9248 mask 14 7449 z162 z163 step162 (PivotSteps.append 9248 mask 14 7435 z163 z164 step163 (PivotSteps.append 9248 mask 14 7421 z164 z165 step164 (PivotSteps.append 9248 mask 14 7407 z165 z166 step165 (PivotSteps.append 9248 mask 14 7393 z166 z167 step166 (PivotSteps.append 9248 mask 15 7378 z167 z168 step167 (PivotSteps.append 9248 mask 15 7363 z168 z169 step168 (PivotSteps.append 9248 mask 15 7348 z169 z170 step169 (PivotSteps.append 9248 mask 15 7333 z170 z171 step170 (PivotSteps.append 9248 mask 15 7318 z171 z172 step171 (PivotSteps.append 9248 mask 15 7303 z172 z173 step172 (PivotSteps.append 9248 mask 15 7288 z173 z174 step173 (PivotSteps.append 9248 mask 15 7273 z174 z175 step174 (PivotSteps.append 9248 mask 15 7258 z175 z176 step175 (PivotSteps.append 9248 mask 15 7243 z176 z177 step176 (PivotSteps.append 9248 mask 15 7228 z177 z178 step177 (PivotSteps.append 9248 mask 15 7213 z178 z179 step178 (PivotSteps.append 9248 mask 15 7198 z179 z180 step179 (PivotSteps.append 9248 mask 15 7183 z180 z181 step180 (PivotSteps.append 9248 mask 15 7168 z181 z182 step181 (PivotSteps.append 9248 mask 15 7153 z182 z183 step182 (PivotSteps.append 9248 mask 15 7138 z183 z184 step183 (PivotSteps.append 9248 mask 15 7123 z184 z185 step184 (PivotSteps.append 9248 mask 15 7108 z185 z186 step185 (PivotSteps.append 9248 mask 15 7093 z186 z187 step186 (PivotSteps.append 9248 mask 15 7078 z187 z188 step187 (PivotSteps.append 9248 mask 15 7063 z188 z189 step188 (PivotSteps.append 9248 mask 15 7048 z189 z190 step189 (PivotSteps.append 9248 mask 15 7033 z190 z191 step190 (PivotSteps.append 9248 mask 15 7018 z191 z192 step191 (PivotSteps.append 9248 mask 15 7003 z192 z193 step192 (PivotSteps.append 9248 mask 15 6988 z193 z194 step193 (PivotSteps.append 9248 mask 15 6973 z194 z195 step194 (PivotSteps.append 9248 mask 15 6958 z195 z196 step195 (PivotSteps.append 9248 mask 15 6943 z196 z197 step196 (PivotSteps.append 9248 mask 15 6928 z197 z198 step197 (PivotSteps.append 9248 mask 16 6912 z198 z199 step198 (PivotSteps.append 9248 mask 16 6896 z199 z200 step199 (PivotSteps.append 9248 mask 16 6880 z200 z201 step200 (PivotSteps.append 9248 mask 16 6864 z201 z202 step201 (PivotSteps.append 9248 mask 16 6848 z202 z203 step202 (PivotSteps.append 9248 mask 16 6832 z203 z204 step203 (PivotSteps.append 9248 mask 16 6816 z204 z205 step204 (PivotSteps.append 9248 mask 16 6800 z205 z206 step205 (PivotSteps.append 9248 mask 16 6784 z206 z207 step206 (PivotSteps.append 9248 mask 16 6768 z207 z208 step207 (PivotSteps.append 9248 mask 16 6752 z208 z209 step208 (PivotSteps.append 9248 mask 16 6736 z209 z210 step209 (PivotSteps.append 9248 mask 16 6720 z210 z211 step210 (PivotSteps.append 9248 mask 16 6704 z211 z212 step211 (PivotSteps.append 9248 mask 16 6688 z212 z213 step212 (PivotSteps.append 9248 mask 16 6672 z213 z214 step213 (PivotSteps.append 9248 mask 16 6656 z214 z215 step214 (PivotSteps.append 9248 mask 16 6640 z215 z216 step215 (PivotSteps.append 9248 mask 16 6624 z216 z217 step216 (PivotSteps.append 9248 mask 16 6608 z217 z218 step217 (PivotSteps.append 9248 mask 16 6592 z218 z219 step218 (PivotSteps.append 9248 mask 16 6576 z219 z220 step219 (PivotSteps.append 9248 mask 16 6560 z220 z221 step220 (PivotSteps.append 9248 mask 16 6544 z221 z222 step221 (PivotSteps.append 9248 mask 16 6528 z222 z223 step222 (PivotSteps.append 9248 mask 17 6511 z223 z224 step223 (PivotSteps.append 9248 mask 17 6494 z224 z225 step224 (PivotSteps.append 9248 mask 17 6477 z225 z226 step225 (PivotSteps.append 9248 mask 17 6460 z226 z227 step226 (PivotSteps.append 9248 mask 17 6443 z227 z228 step227 (PivotSteps.append 9248 mask 17 6426 z228 z229 step228 (PivotSteps.append 9248 mask 17 6409 z229 z230 step229 (PivotSteps.append 9248 mask 17 6392 z230 z231 step230 (PivotSteps.append 9248 mask 17 6375 z231 z232 step231 (PivotSteps.append 9248 mask 17 6358 z232 z233 step232 (PivotSteps.append 9248 mask 17 6341 z233 z234 step233 (PivotSteps.append 9248 mask 17 6324 z234 z235 step234 (PivotSteps.append 9248 mask 17 6307 z235 z236 step235 (PivotSteps.append 9248 mask 17 6290 z236 z237 step236 (PivotSteps.append 9248 mask 17 6273 z237 z238 step237 (PivotSteps.append 9248 mask 17 6256 z238 z239 step238 (PivotSteps.append 9248 mask 17 6239 z239 z240 step239 (PivotSteps.append 9248 mask 17 6222 z240 z241 step240 (PivotSteps.append 9248 mask 17 6205 z241 z242 step241 (PivotSteps.append 9248 mask 17 6188 z242 z243 step242 (PivotSteps.append 9248 mask 17 6171 z243 z244 step243 (PivotSteps.append 9248 mask 17 6154 z244 z245 step244 (PivotSteps.append 9248 mask 18 6136 z245 z246 step245 (PivotSteps.append 9248 mask 18 6118 z246 z247 step246 (PivotSteps.append 9248 mask 18 6100 z247 z248 step247 (PivotSteps.append 9248 mask 18 6082 z248 z249 step248 (PivotSteps.append 9248 mask 18 6064 z249 z250 step249 (PivotSteps.append 9248 mask 18 6046 z250 z251 step250 (PivotSteps.append 9248 mask 18 6028 z251 z252 step251 (PivotSteps.append 9248 mask 18 6010 z252 z253 step252 (PivotSteps.append 9248 mask 18 5992 z253 z254 step253 (PivotSteps.append 9248 mask 18 5974 z254 z255 step254 (PivotSteps.append 9248 mask 18 5956 z255 z256 step255 (PivotSteps.append 9248 mask 18 5938 z256 z257 step256 (PivotSteps.append 9248 mask 18 5920 z257 z258 step257 (PivotSteps.append 9248 mask 18 5902 z258 z259 step258 (PivotSteps.append 9248 mask 18 5884 z259 z260 step259 (PivotSteps.append 9248 mask 18 5866 z260 z261 step260 (PivotSteps.append 9248 mask 18 5848 z261 z262 step261 (PivotSteps.append 9248 mask 18 5830 z262 z263 step262 (PivotSteps.append 9248 mask 19 5811 z263 z264 step263 (PivotSteps.append 9248 mask 19 5792 z264 z265 step264 (PivotSteps.append 9248 mask 19 5773 z265 z266 step265 (PivotSteps.append 9248 mask 19 5754 z266 z267 step266 (PivotSteps.append 9248 mask 19 5735 z267 z268 step267 (PivotSteps.append 9248 mask 19 5716 z268 z269 step268 (PivotSteps.append 9248 mask 19 5697 z269 z270 step269 (PivotSteps.append 9248 mask 19 5678 z270 z271 step270 (PivotSteps.append 9248 mask 19 5659 z271 z272 step271 (PivotSteps.append 9248 mask 19 5640 z272 z273 step272 (PivotSteps.append 9248 mask 19 5621 z273 z274 step273 (PivotSteps.append 9248 mask 19 5602 z274 z275 step274 (PivotSteps.append 9248 mask 19 5583 z275 z276 step275 (PivotSteps.append 9248 mask 19 5564 z276 z277 step276 (PivotSteps.append 9248 mask 19 5545 z277 z278 step277 (PivotSteps.append 9248 mask 20 5525 z278 z279 step278 (PivotSteps.append 9248 mask 20 5505 z279 z280 step279 (PivotSteps.append 9248 mask 20 5485 z280 z281 step280 (PivotSteps.append 9248 mask 20 5465 z281 z282 step281 (PivotSteps.append 9248 mask 20 5445 z282 z283 step282 (PivotSteps.append 9248 mask 20 5425 z283 z284 step283 (PivotSteps.append 9248 mask 20 5405 z284 z285 step284 (PivotSteps.append 9248 mask 20 5385 z285 z286 step285 (PivotSteps.append 9248 mask 20 5365 z286 z287 step286 (PivotSteps.append 9248 mask 20 5345 z287 z288 step287 (PivotSteps.append 9248 mask 20 5325 z288 z289 step288 (PivotSteps.append 9248 mask 20 5305 z289 z290 step289 (PivotSteps.append 9248 mask 20 5285 z290 z291 step290 (PivotSteps.append 9248 mask 20 5265 z291 z292 step291 (PivotSteps.append 9248 mask 21 5244 z292 z293 step292 (PivotSteps.append 9248 mask 21 5223 z293 z294 step293 (PivotSteps.append 9248 mask 21 5202 z294 z295 step294 (PivotSteps.append 9248 mask 21 5181 z295 z296 step295 (PivotSteps.append 9248 mask 21 5160 z296 z297 step296 (PivotSteps.append 9248 mask 21 5139 z297 z298 step297 (PivotSteps.append 9248 mask 21 5118 z298 z299 step298 (PivotSteps.append 9248 mask 21 5097 z299 z300 step299 (PivotSteps.append 9248 mask 21 5076 z300 z301 step300 (PivotSteps.append 9248 mask 21 5055 z301 z302 step301 (PivotSteps.append 9248 mask 21 5034 z302 z303 step302 (PivotSteps.append 9248 mask 22 5012 z303 z304 step303 (PivotSteps.append 9248 mask 22 4990 z304 z305 step304 (PivotSteps.append 9248 mask 22 4968 z305 z306 step305 (PivotSteps.append 9248 mask 22 4946 z306 z307 step306 (PivotSteps.append 9248 mask 22 4924 z307 z308 step307 (PivotSteps.append 9248 mask 22 4902 z308 z309 step308 (PivotSteps.append 9248 mask 22 4880 z309 z310 step309 (PivotSteps.append 9248 mask 22 4858 z310 z311 step310 (PivotSteps.append 9248 mask 22 4836 z311 z312 step311 (PivotSteps.append 9248 mask 22 4814 z312 z313 step312 (PivotSteps.append 9248 mask 23 4791 z313 z314 step313 (PivotSteps.append 9248 mask 23 4768 z314 z315 step314 (PivotSteps.append 9248 mask 23 4745 z315 z316 step315 (PivotSteps.append 9248 mask 23 4722 z316 z317 step316 (PivotSteps.append 9248 mask 23 4699 z317 z318 step317 (PivotSteps.append 9248 mask 23 4676 z318 z319 step318 (PivotSteps.append 9248 mask 23 4653 z319 z320 step319 (PivotSteps.append 9248 mask 23 4630 z320 z321 step320 (PivotSteps.append 9248 mask 23 4607 z321 z322 step321 (PivotSteps.append 9248 mask 24 4583 z322 z323 step322 (PivotSteps.append 9248 mask 24 4559 z323 z324 step323 (PivotSteps.append 9248 mask 24 4535 z324 z325 step324 (PivotSteps.append 9248 mask 24 4511 z325 z326 step325 (PivotSteps.append 9248 mask 24 4487 z326 z327 step326 (PivotSteps.append 9248 mask 24 4463 z327 z328 step327 (PivotSteps.append 9248 mask 24 4439 z328 z329 step328 (PivotSteps.append 9248 mask 25 4414 z329 z330 step329 (PivotSteps.append 9248 mask 25 4389 z330 z331 step330 (PivotSteps.append 9248 mask 25 4364 z331 z332 step331 (PivotSteps.append 9248 mask 25 4339 z332 z333 step332 (PivotSteps.append 9248 mask 25 4314 z333 z334 step333 (PivotSteps.append 9248 mask 25 4289 z334 z335 step334 (PivotSteps.append 9248 mask 25 4264 z335 z336 step335 (PivotSteps.append 9248 mask 26 4238 z336 z337 step336 (PivotSteps.append 9248 mask 26 4212 z337 z338 step337 (PivotSteps.append 9248 mask 26 4186 z338 z339 step338 (PivotSteps.append 9248 mask 26 4160 z339 z340 step339 (PivotSteps.append 9248 mask 26 4134 z340 z341 step340 (PivotSteps.append 9248 mask 26 4108 z341 z342 step341 (PivotSteps.append 9248 mask 27 4081 z342 z343 step342 (PivotSteps.append 9248 mask 27 4054 z343 z344 step343 (PivotSteps.append 9248 mask 27 4027 z344 z345 step344 (PivotSteps.append 9248 mask 27 4000 z345 z346 step345 (PivotSteps.append 9248 mask 27 3973 z346 z347 step346 (PivotSteps.append 9248 mask 27 3946 z347 z348 step347 (PivotSteps.append 9248 mask 28 3918 z348 z349 step348 (PivotSteps.append 9248 mask 28 3890 z349 z350 step349 (PivotSteps.append 9248 mask 28 3862 z350 z351 step350 (PivotSteps.append 9248 mask 28 3834 z351 z352 step351 (PivotSteps.append 9248 mask 28 3806 z352 z353 step352 (PivotSteps.append 9248 mask 29 3777 z353 z354 step353 (PivotSteps.append 9248 mask 29 3748 z354 z355 step354 (PivotSteps.append 9248 mask 29 3719 z355 z356 step355 (PivotSteps.append 9248 mask 29 3690 z356 z357 step356 (PivotSteps.append 9248 mask 30 3660 z357 z358 step357 (PivotSteps.append 9248 mask 30 3630 z358 z359 step358 (PivotSteps.append 9248 mask 30 3600 z359 z360 step359 (PivotSteps.append 9248 mask 30 3570 z360 z361 step360 (PivotSteps.append 9248 mask 31 3539 z361 z362 step361 (PivotSteps.append 9248 mask 31 3508 z362 z363 step362 (PivotSteps.append 9248 mask 31 3477 z363 z364 step363 (PivotSteps.append 9248 mask 31 3446 z364 z365 step364 (PivotSteps.append 9248 mask 32 3414 z365 z366 step365 (PivotSteps.append 9248 mask 32 3382 z366 z367 step366 (PivotSteps.append 9248 mask 32 3350 z367 z368 step367 (PivotSteps.append 9248 mask 33 3317 z368 z369 step368 (PivotSteps.append 9248 mask 33 3284 z369 z370 step369 (PivotSteps.append 9248 mask 33 3251 z370 z371 step370 (PivotSteps.append 9248 mask 34 3217 z371 z372 step371 (PivotSteps.append 9248 mask 34 3183 z372 z373 step372 (PivotSteps.append 9248 mask 34 3149 z373 z374 step373 (PivotSteps.append 9248 mask 35 3114 z374 z375 step374 (PivotSteps.append 9248 mask 35 3079 z375 z376 step375 (PivotSteps.append 9248 mask 36 3043 z376 z377 step376 (PivotSteps.append 9248 mask 36 3007 z377 z378 step377 (PivotSteps.append 9248 mask 36 2971 z378 z379 step378 (PivotSteps.append 9248 mask 37 2934 z379 z380 step379 (PivotSteps.append 9248 mask 37 2897 z380 z381 step380 (PivotSteps.append 9248 mask 38 2859 z381 z382 step381 (PivotSteps.append 9248 mask 38 2821 z382 z383 step382 (PivotSteps.append 9248 mask 39 2782 z383 z384 step383 (PivotSteps.append 9248 mask 39 2743 z384 z385 step384 (PivotSteps.append 9248 mask 40 2703 z385 z386 step385 (PivotSteps.append 9248 mask 41 2662 z386 z387 step386 (PivotSteps.append 9248 mask 41 2621 z387 z388 step387 (PivotSteps.append 9248 mask 42 2579 z388 z389 step388 (PivotSteps.append 9248 mask 43 2536 z389 z390 step389 (PivotSteps.append 9248 mask 43 2493 z390 z391 step390 (PivotSteps.append 9248 mask 44 2449 z391 z392 step391 (PivotSteps.append 9248 mask 45 2404 z392 z393 step392 (PivotSteps.append 9248 mask 46 2358 z393 z394 step393 (PivotSteps.append 9248 mask 47 2311 z394 z395 step394 (PivotSteps.append 9248 mask 48 2263 z395 z396 step395 (PivotSteps.append 9248 mask 49 2214 z396 z397 step396 (PivotSteps.append 9248 mask 50 2164 z397 z398 step397 (PivotSteps.append 9248 mask 51 2113 z398 z399 step398 (PivotSteps.append 9248 mask 52 2061 z399 z400 step399 (PivotSteps.append 9248 mask 53 2008 z400 z401 step400 (PivotSteps.append 9248 mask 55 1953 z401 z402 step401 (PivotSteps.append 9248 mask 56 1897 z402 z403 step402 (PivotSteps.append 9248 mask 58 1839 z403 z404 step403 (PivotSteps.append 9248 mask 60 1779 z404 z405 step404 (PivotSteps.append 9248 mask 62 1717 z405 z406 step405 (PivotSteps.append 9248 mask 64 1653 z406 z407 step406 (PivotSteps.append 9248 mask 67 1586 z407 z408 step407 (PivotSteps.append 9248 mask 69 1517 z408 z409 step408 (PivotSteps.append 9248 mask 73 1444 z409 z410 step409 (PivotSteps.append 9248 mask 76 1368 z410 z411 step410 (PivotSteps.append 9248 mask 81 1287 z411 z412 step411 (PivotSteps.append 9248 mask 86 1201 z412 z413 step412 (PivotSteps.append 9248 mask 92 1109 z413 z414 step413 (PivotSteps.append 9248 mask 100 1009 z414 z415 step414 (PivotSteps.append 9248 mask 109 900 z415 z416 step415 (PivotSteps.append 9248 mask 123 777 z416 z417 step416 (PivotSteps.append 9248 mask 142 635 z417 z418 step417 (PivotSteps.append 9248 mask 174 461 z418 z419 step418 (PivotSteps.append 9248 mask 240 221 z419 z420 step419 (PivotSteps.append 9248 mask 220 1 z420 z421 step420 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex9248

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness9248 : BoundedSquare 8 34 :=
  LiftTwo.bounded 8 34 Ex9248.P 9497 Ex9248.ops (by decide) (by decide) Ex9248.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness9248
