import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1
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
namespace Friedland.Binary.Ex11700
def P : Array Point := #[(6918,420150929,417301432),(3156,899650944,899431835),(6210,757292285,706110020),(7293,563256981,269436897),(3446,295959888,164725705),(332,560267850,601939902),(2122,871479690,741765291),(7910,252868060,13353395),(4189,912128613,491724583),(3981,231070626,796259431),(3318,961040770,84904834),(7523,729580034,360687652),(6421,633294197,793512519),(6799,886119717,49066237),(2485,1019802270,584458611),(7929,450352273,301596005),(3905,622442781,144780778),(2934,295505361,257838057),(4780,483788449,818370214),(7305,528984690,1023414838),(7440,708933077,517357895),(1790,688479847,378199319),(4135,1069723709,655128173),(1141,751861428,309106556),(2309,984558133,723061460),(1145,1054908804,385689346),(6192,851826327,633805836),(777,383720487,1016732395),(5066,88447325,957717088),(6549,348241150,680481576),(2053,657970850,916733262),(8088,123855848,666876186),(7453,522315486,142103590),(4363,630366660,768390428),(8051,676615554,333179490),(5777,359993934,416630334),(6638,907395137,803680594),(4931,204417732,444977928),(7391,260957516,890027575),(1204,17404312,698826466),(2541,785430573,86675784),(810,291024800,1636620),(5979,125771989,638422115),(605,757345667,206490798),(7364,236717702,750097452),(6968,399496591,359061086),(5604,853176975,171884354),(2705,183053409,257070933),(3868,357057976,239549458),(4586,457554823,684402396),(825,876080017,481181647),(2899,66778642,406570269),(3557,108026500,762732478),(2591,840867097,939978709),(5005,157151231,723460609),(5247,918395672,610047939),(7480,749118146,939027650),(1676,234906322,444965484),(7919,48569709,33871703),(4527,877376242,431930979),(3908,616183963,935968070),(3627,680973952,753583820),(7089,977122253,609318786),(4271,1005580392,449067343),(2134,573590700,829128097),(511,646575639,711027417),(6595,730777020,761289438),(7525,79453568,50229308),(4495,28665467,177892146),(7504,133620429,478193273),(116,681825965,68597403),(765,202422474,278342785),(5896,651050913,753247254),(6883,891298200,169314670),(3268,618424776,479280462),(5819,128522038,566477332),(6758,420057910,950203008),(6432,98281581,523197450),(5474,397434736,975000373),(5123,895333638,602803947),(10,1052821737,648515781),(5013,124603598,811195600),(4044,39075653,74260),(6784,650155154,949053721),(7108,23232030,41779492),(2730,208940442,531054100),(1999,1031899473,349979606),(5983,1042272512,335069991),(2665,198612107,899513086),(5765,771068319,501321722),(7131,133031423,53533540),(516,514573219,868706373),(1566,226104807,883388792),(7513,780776981,939541626),(4650,859795111,1046014460),(1817,65589402,872323896),(1955,1006062975,445750407),(6582,729443502,201864856),(7927,24462605,589014030),(1168,584368328,1073119438),(6580,457004742,1034053930),(4449,666364151,679773874),(3670,108985032,1050733418),(748,897543643,89622061),(660,279086857,899203368),(8137,75166547,779058060),(2622,237113631,140146657),(7169,77279012,1059591502),(4162,694631207,15815453),(8176,323262368,431447526),(7642,376125287,1019568900),(4009,468225147,728549939),(894,193614874,448271189),(2470,65543824,339492619),(4516,540775580,3643006),(2385,501578338,229270366),(5789,42282563,15345183),(1023,640470812,770220931),(4485,108363357,810410746),(2726,750892481,2531415),(6673,1061109409,1052529671),(7556,420129619,883401125),(4427,214056652,725593811),(1665,279315954,567307173),(7896,384995824,657196529),(4942,971090638,104995142),(4483,785547699,204504795),(4814,504890753,127672085),(2357,900146289,653221188),(3646,968841787,697143448),(751,986212606,213155335),(4885,611784316,938078652),(6537,181918285,324716756),(3154,749146528,300629182),(2598,722242309,739314195),(4716,218414853,1050672688),(1984,1037823983,195658471),(2379,823934010,107568199),(1507,62331723,510677490),(1552,846804653,916909062),(6730,726066137,990816454),(1530,169875224,425949280),(271,907767749,673922355),(5020,173896863,87343984),(8039,367555293,23456430),(5380,568518619,294971737),(2131,269173484,981272369),(3904,125856334,486381623),(566,640799874,858805077),(736,989365467,850770246),(5561,474931074,124317177),(6207,714688811,924878154),(1067,187710999,275402725),(7183,14177428,143259228),(1226,506403934,701762209),(7565,731519555,559275099),(317,440132568,877540437),(6902,966472924,698773177),(658,611080152,692499773),(7358,939314387,372645342),(5729,546105225,123597713),(7562,985170072,936156672),(6795,334412593,165828835),(4429,696787025,298940264),(5600,383488698,914011722)]
def ops : ℕ := 0x3fff0008001000c00400140080018007002400a002c00c003400efffc0100044012005000f0058017004c01a00600190070015007801b007401f0088021008002300a002a009002500a402600ac02700b002d00b802f00c003100cc03200dc03b00d003600e3fff00e403a00d403e00f003d00fc04001040430108044011804a0120045011c04c012c04d012404e01400510150057015404ffffc05201640530168058015805c017405e016c060017c0620184063019806401a0065019c06c01a407301ac06d01a806e01c007101c807401e006f01d407a01d807b01f0077020007901f407e0213fff01fc0850208081020c0880224086022c08a021c08d023c08e0230091024009202500950258093025c099026009a026c09cfffc09d027809f02800a102880a5028c0a602a40a702b40a402a00ae02b00b002a80ab02bc0b102c80b502cc0b602d00b702e40b802f40ba02ec0be02fc0bc03040c0030c0c203100c6fffc0c503280c703200cb03440c9034c0ce03340d503300d003480cf03500d603600d9036c0d703680dd03700de03880df03940e0fffc0e303840e6039c0e403a00ea03b00e903ac0ed03b80ef03c00f203c40f403cc0f503e00fb03dc0f603fc0fc03e40fa03f40fe040010504041030408106041c109042010a042c104044010d043010ffffc111043811404541160448117046011b0468119044c11f047411c04781210488123049012004a0125049812d049ffff04a812904bc12b04b013104c013404d413604b813304dc13204e013904e813e04ec13c04f414404fc1410508140050c145052014a0524147051814b0534152053c150053815305441540533fff05541570558159056015a056c15c057815f0574164058416005881630594166059c16905a016a05b816f05ac17005b0172fffc17105cc17405e017605b417505e417705ec17a05f817c05f4180060417f0608184060c1850618188061c189062818c062c18d06381900644194063c195064c19706581980648199066bfff067819c067c1a0066c19d06981a206841a306941a406a81a806bc1a706ac1a906b01ad06b81b006c41b306c81b406d81b506dffff06e41b806e81bc06ec1be07001bd07041bf07081c4072c1c6070c1ca07141c707201c907301cd073c1ce07401d107481d307501d5075c1d807581dc077c1da07641db07801dd078c1defffc1e107881e6079c1e807ac1e407941e907a81ee07b41ef07b01f107c01f207cc1f607d41f407dc1f907e01fb07f81fa07f41fffffc20408041fc080020308082050818209082020a081c20e083420b083c20c08442100850212085c2130854218085821a0870219086c21e0874224088021f08882210894223089822708b7fff08a022908b822b08a822f08c823108cc23008b023608d023508dc23808ec23908f023a08f823d090423f090824009182440914248fffc243091c249093024a092c24d093824f094425009482530950255095825a095c25d0960259097c25e096c26009702620984264099426609a8263099c26809a426c09ac26f09b8271fffc27209d026d09d427009e427309dc27809d827b09e827d09f027e0a0028109fc2870a082830a202860a102890a1428c0a2828dfffc28b0a3828f0a402920a442930a5029b0a582990a542970a702980a6829d0a782a00a7c2a10a882a40a942a30a982a70aa02a90aa82ac0ab42ae0aac2b00abc2b10ad82b30ac82b40adffff0ae42b50ae82bc0af42b80aec2be0b0c2bf0b082c00b042c50b182c40b1c2c90b202cb0b282cc0b402ce0b4c2cf0b582d50b502d1fffc2d80b482de0b742d70b702df0b642da0b6c2e00b902e60b842e30b9c3840ba82ec0e1438a0e1c3860e343880e2438b0e3038f0e383900e483910e4c3950e583940e6439b0e5c2e20e6839efffc3980e743a30e7c3a20e703a60e803a40e843a50e9c3a80ea43ab0eb43af0eb03aa0ec03ae0ec43b20ed43b30ed03b80ed83b70ee43ba0ef43bcfffc3bb0f043c30ef83bf0f103c20f003c50f183c70f2c3c80f283c90f303ce0f403cf0f343d20f443d60f4c3d80f503db0f543d90f7c3d70f743dc0f683e00b343e1fffc3e20f8c3de0f903e50fa03e60f9c3e90fb43eb0fb03f00fa83ef0fcc3ee0fc43f60fdc3f20fd43f40fe03f90fe84030fec3fc0ff7fff10043ff10004040ff84021020405101c406102840b103040f102440e10344101044413105041210544181058417106441c107841b107441a108041f1084424108c422109c2e8fffc42510a442810a842610b042b10b442f10c042e10c843310c443510d843810d043a10dc43910f043b10f444010f843f1108441fffc444110c44811144461128447113844b112444d113044f11444501158452114c4551150457117045b116045a117445f11784591180461118c465119046611a446211a046a119c46b0bbc46c11b446efffc47311bc47011d447111d847211d047711e047911e847b11f047d11fc483120448011f84821214484121c486122048afffc48c123448e122448f1240491124848b124c49412584951264497126049b127449e126849c127c4a012844a212984a412944ae128c4aa129c4b112c84ac12b44a812a44af12cc2eefffc4ab12c04b412d84b812dc4b912f44ba12d44bb12f84bc13044bf13084c0130c4c513204c4131c4c613244cb13284ce13404ccfffc4d2133c4cd13584d1134c4da135c4d413544d813784db13644dd137c4dc13844e013984e313884e813a44e413b84e5139c4ea13ac4ed13b04ef13c04f113d04f213cc4f513f44fa0bc7fff13d84f813e44fb13dc50113fc50013f04fe1408503141c508141050614285051434509142c50c143c511143851014485131453fff146051514745161464517146c51e147c51a1484520148851c148c5241498525149c52814a452d14ac53014b052f14d452a14b853214c453314d053c14dc53614e053914e853f14f42f214effff0bd0541150053e151c548150c5421518544151454a152454b153855515305531544550153454f15605521564554155855a0bc05571577fff158055c156c55f15845651578562158c56415a4568159c56b159856d15a856f15b856c15c457315c057215d057515dc57615e857815ec57c15f857f15e4580160857d0bd7fff160c584160458616145881624587162858c1638592162c58d165058f1640591165c593166c5951658598166859c16645a1167459efffc5a0167c5a216945a4168c5a916a05a616b05a716b45ab16b85aa16bc5b116c85b016cc5b816d05b616d45ba16dc5b916f05bd16ec5c316fc5be17045c217005c617145c417202f3171ffff17245cc172c5ca17545cd17385cf174c5d117405d217585d717745d817805d417645da176c5e117785dc178c5df17885e4fffc5e5179c5e817985e917a85ec17b85eb17bc5f017c45f217b45f417d45f317d85f717e45f817e85fb17f85fc17f460017fc603180460418186021814609181c60a182060d183860b0bd860c184060f184c611fffc61418486151860619186c61f1878617185861a187461c1880622189c621189062318a062518ac62d189862cfffc62a18a462f18b863018d063118dc63318d463618c863b18e063a18f063918f464118f864018fc64319146461908648191c6441928649192c64d193064f19406551938651194c2f719486571953fff196065a198065c195865f1964666199c65e19846621974664196c665198c66a19a066b19d067019b866c19c867519cc676fffc67a1c2c70e1c2470c1c2070d1c4070a1c507111c3c7131c487161c607151c5c71a1c807191c7071e1c6c71f1c747231c887211c9c7291c907251ca072a1c9872b1cb46780be3fff1cb872c1cbc7311cc87301ccc7341cd473a1ce07391cdc73b1cd873c1cf473e1cfc7421d007411d0c7471d207441d187491d17fff1d3074a1d3474b1d387501d487511d3c7531d507571d547561d607591d7075b1d687621d7875f1d807631d847651d747641da47671db076a1da07661db876f1dac76d1dc877119dc2fb1dc3fff1dcc7751ddc7741de47761de87781dec77e1e0c77f1df07861e007811df47821e1c7841e147881e287891e2c78d1e387901e3078ffffc7911e507931e487951e5c7961e607991e6879c1e7479e1e6c79f1e847a31e807a71e887a41e987aa1e947a81eac7a91eb07ad1eb87af1ec07b11ec87b41ecc7b61ee067c0bebfff1ee87b91edc7bb1efc7bc1ed47be1f107c11f087bd1f007c61f247c31f1c7ca1f147cc1f2c7cd1f407c81f447cf1f387d21f53fff1f4c7d51f587d71f607df1f687d91f6c7e01f707dd1f847e21f787e41f987e31f9c7e51fa47ea1fa07ec1fb87eb1fc87f01fb47ef1fc47f51fcc7f41fdc7f61fe47fd1fe87f819e42f9fffc7fc1ff87fb2000802200c7ff2004804201c8062024805202080c202c80a203480e2048810203c813206081120508162064815fffc81b205c81a2070821207481e20988222080827207c823209082820b082a209482920ac82d20c482e20d483320c082f20c883720e883420e083620e483b20f083d20f883f210067b0bf0841fffc842210c84421248462120845211c84a212c84c21348502144856214884e214c854213c855215c859216085f217085b217885d21688612183fff2188864218c86621a4867219486a21a086e21b086d21ac87121bc87021d487a21c887421ec87321e087621fc87721e487d21f887c2208880220c887220488519f42fd22208842227fff221888c222c88a223488e224888f2244893224089422548962274898225c89c226489b226889e22888a022908a1fffc89f22988a322948a9229c8a822a88ab22b88ad22c08af22b08b122cc8b422d48b622dc8b222e08b922ec8bc22e88bd23088bf22f88c023108c323048c823188c5231c8ce232467e0bfc8ca2333fff232c8d0233c8d1234c8cd23488d5235c8d623508dc23648dd23788db23608e0237c8e123688e323908ea23988ec238bfff23948e723b88eb23a08e923bc8ed23c08f123c88f323d08f523e88f623dc8f823f08f923f48fb23fc901240c90023f89062408908241c905242490b241090d243890a243c90c19fc300fffc9112440912244c91c24589142454917246491a246091f246c92024749252484922249c91e248c92424a092624a492a24ac92e24b492cfffc93024c892f24d093124cc93624d493824e493c24ec93a24dc93d24f894024fc9442508947250c9412524946251494a252094b253c953253094e254094d254495425486800c07fff2554956255c9592568958257095d258095f258495b2578962258c964259496725a096a25a496e259897025b096b25c496d25bffff25d097225d497325d897825dc97a25e497c25ec97d25fc97e2600981261498926089832610986262c988261c98a263098d26389902650991263c998265c9932648995266499d1a103042673fff2678996266899f26809a126889a3266c9a426a09a526989aa269c9ab26b09ae26b49af26c09b226a49b126dc9b326d09b6fffc9b926e09ba26d49bb26f49bc26fc9be27009c127109c327249c527089c6271c9ca27209cd273c9cb27409cc27389d127549d2274c9d427589d8276c9d727709e127749de27646830c0c9dafffc9df27809e2278c9e527909e827989e727a89e927b09eb27bc9f027d89f227e49f727e09fb27e89fd27f8a0027fca8d28089fc2807fff2a30a042814a8f2a40a8e2a44a952a5ca922a4ca942a58a982a70a992a68a9b2a74aa02a78aa12a7caa22a90aa32a9caa52aa8aac2a98aae2aa0aad2aacaaf2ac0a031a04306fffcab32ac4ab42ac8ab62ad4ab72aecab82ae4aba2af0abe2af4abf2b00ac52b04ac62b08ac32b24ac42b28acb2b34ac82b38acffffcad12b30ad22b54ad32b5cad02b50ad92b60ad62b6cadc2b68add2b84ade2b80ae42b88adf2b8cae62b9cae82ba4aea2bb0aeb2bb8aed2bccaf02bd0aef2bc4af22bd4af7281c6850c08af62be3fff1a18af92becafa2bf4b002bf8afc2c04b052bfcb022c18b042c1cb082c24b0b2c28b0d2c3cb0e2c40b0c2c44b152c4ffff2c4868a2c58b142c64b172c68b182c80b1b2c70b1f2c88b1e2c98b1d2c8cb242c9cb282c94b2a2ca4b2b2cc4b2d2cbcb2e2cc0b352cc8b2c2ce0b342cdcb362cecb392ce8a091a2030cfffcb3c2cccb3d2d1cb422d00b442cf8b412d0cb452d28b462d2cb492d30b482d34b532d3cb552d40b4e2d44b582d50b572d70b52fffcb632d58b592d68b5b2d78b5f2d90b602d84b652da0b662da8b622d9cb6c2da4b6d2dacb6f2dc0b712dc8b6e2dd4b762dd0b732ddcb782de4b7d2de8b7e2df0b7f2e04b8428206870c37fff2e00b822e24b852e0cb862e1cb882e2cb8c2e38b902e28b922e50b8d2e3cb932e58b952e44b9b2e68b982e74b972e70b9e2e8bfff2e80ba12e90b9f2e8cba52e98ba72ea4baa2ea0bae2eb0bad2ec8bb02eacbaf2ed8bb12ed0bb92eccbb52ee8bb82eecbbd2ef0bbe2efcbc02f08bc42f0cbc52f18bc72f04a0e1a303082f20bc92f2bfff2f30bcb2f34bce2f40bd62f48bd72f4cbcf2f44bd42f60bdb2f64bda2f70bdf2f74be12f80bde2f88be72f8cbe82fa7fff2f90be52facbec2fc0bea2fb4bee2fbcbe62fc4bf62fd4bf72fc8bf42fe4bf82fecbfa2ff0bfd3004c002ff8c073008c032ffcc0b3018c053020c093028c0c3034c0428306900c3ca14303bfff3040c0f3048c14304cc153058c18306cc173064c1e3068c21307cc203088c1c3074c2330a4c243094c26309cc2a30a3fff30c0c2b2854c2e30c4c2c30c8c2d30ccc3530d0c3730d8c3930f0c3830ecc3a30fcc3d30f8c423100c41310cc443118c453124c473128c4b3140c483174c4e3130c4f3144a0b1a4430e3154c53314bfff3150c573160c563164c5a3180c5e316cc5c317cc64318cc613194c683188c66319cc6931a8c6c31b8c6f31b4c70fffcc7231c4c7431dcc7331d4c7631f4c7931e0c7b31f8c7f31e8c7c3200c813208c833214c84321cc863228c883230c8d322cc8e3240c8f3244c923250c95324cc973260c9628586930c43fff3268c993278c9b3270c9d327cca1328ccaa3280ca43288ca53298ca932acca832b0cad32b8cb332bccb032c4cb432d4cb232e0cbbfffccb632e8cb732e4cbe32f4cbc3304cbf3300cc33310cc6331ccc23328cc83334cc93338ccb3330cd0333ccd13348cd33350cd6335ccd53360cd93370cda336ccdf3384a101a48311fffcce23374ce03390ce533a8ced3378ce73398ce833a4cee33accef33b0cf133c0cf333c8cf433f4cf633eccf533dccf933e0cfc33fbfff33e8d003408cff3410d05341cd033418d0e3420d0b3424d0a3440d163430d0f3444d0d345cd14344cd123460d153468d193480d21346cd1d348cd253488d273498d2428606940c4bfff34a4d2834bcd2d34acd2a34b0d2e34c0d3234c4d3334d4d3734d0d3634e4d3c34e0d3a34ecd3e3500d4234fcd433510d463504d473517fff3520d49352cd4e3558d4f3540d4c3528d52354cd4d3550d55355cd513570d583574d593578d5f3850d603848d643840e11384ce153858e18385ce19387ce1b3584a0a1a54313fffce1a3888e1e3874e1c388ce253884e273890e263880e2938a0e2b38b0e3138a8e2d38bce2e38c0e3238d4e3338d8e3438dce3838e7fff38e8e3c38f4e3f38ece403904e4238f8e433914e443918e483924e473928e4b3934e4e3944e4f3930e50394ce543954e5b3958e52395ce583968e5c3964e5e3974d63285c6960c63fff397ce60398ce623984e643994e683998e69399ce6d39ace6e39a8e6f39c0e6c39c8e7139cce7439d4e7639e8e7839e4e7739effff3a00e7c39f4e7f39f8e823a04e843a0ce863a14e8b3a1ce883a30e893a48e8e3a28e8d3a44e903a50e963a3ce933a54e973a60e993a78e9c3a6ce9a3a74e9f3a80ea23594a1c1a603143a8cd683aa4ea43a94ea63a84ea7fffceac3ab4ea83aa8eaf3ac4eb63aaceae3ac8eb33ac0eb53ad0eba3adceb93aecebc3af4ebefffcebf3598eb83b0cec03b04ec53b10ecb3b08ec73b18ec83b28ecd3b30ec93b3cece3b40ed13b4ced23b50ed63b54ed83b5ceda3b64edb3b70edf3b74ede3b8cee03b90d6a28646990c57fff3b98d623b84ee53b88eea3ba4eec3b9cee83bacef03bb4ef13bb8eef3bc8ef33bd8ef43bd4ef83be4efb3bdcefa3bf0efd3bfcefe3c00f02fffcf0335a4f013c20f043c28f053c18f073c34f0b3c30f093c44f0e3c3cf103c48f133c54f163c50f183c5cf1b3c70f1a3c7cf193c80f1d3c78f213c88f23359ca1f1a6c317fffcf263c94f2c3c90f283cacf273ca8f293cb4f333cb8f303cbcf313cd8f323cdcf343ce0f3c3cd4f393cf8f3a3cecf3f3d08f3dfffcf403d04f433d10f463d14f493d20f4a3d2cf4c3d34f4f3d44f473d38f533d40f543d58f553d48f573d64f5b3d68f5d3d60f643d70f603d7cf5e3d84f633d94f673d98d6b286869a0c58f6235b4f693db0f6a3da3fff3dacf6d3dbcf6e3dc0f713dc8f733dd8f7a3dd0f753ddcf793de0f7c3df4f803decf7e3dfcf813e08f8435b0f833e1bfff3e14f873e20f8a3e2cf8c3e38f893e34f903e4cf8f3e50f913e58f973e48f953e68f983e70f993e6cf9e3e80f9f3e74fa13e8cfa23e90fa53e9cfa635cca0d1a243053ea0facfffcfad3ea4fab3eb8faf3ec0faa3ec4fb33ec8fb63ed0fb53edcfb83ee4fbb3ef4fba3ef8fbc3f04fbf3f00fc23f0cfc43f17fff3f1cfc83f18fca3f2cfc93f34fcc3f38fcf3f48fd53f44fd43f40fd33f5cfd63f60fd93f74fda3f7cfdb3f70fe03f8cfe43f78fe53f9cfe23fa4fe13fa0fea3fb4d7a286c69d0c64feb35bcfee3fbcfe63fb0ff13fc3fff3fccff23fd0ff53fd8ff73fe0ff93fe8ffd3fecffc3ff8fff400100240190014011008402bfff35c9003401d005402500b403100d4041011403900f404d0144049015405d0164065018406d01c407901a407501f4081021408d022409d02440a9029409502640b502835c0a1d1a7031a40affff40c103140d102f40b102e40c903740cd03540d903940e103a40ed03c40f503e40fd0414101042410d044411904b411d049411504d4141048fffd04a4131051413d04e4155052415905341510574165058416d05a418105c41790624175065417d066418d06441a106b419d06141b106941a906f41ccd6e284468d0c2506dfffd06e41c107441d507641c507241dd07941e107a41ed07d41f107e420508041fd082420d0894219085422108f4211087423508c422ffff422908e42410924245094424d095425d0964261099426909b427109f42810a142750a342790a4429d0a642890a542a90a942a10ab42b10b242c10ad42b90af35eca1e1a7831bfffd0b542c50b442d90b342e90b742e10c142e50bb42fd0bc42f50c043150c642f90c2430d0c743110c843310c943290cb43390cf4337fff43410d343510d143490d543590d743690d843710de43650dd436d0e043850df438d0e243990e4439d0e543a10eb43a50ee43a90ec43bd0f143c10f343c90fe43b4d7d28886af0caffff43fd10443d110044091014419105440d109441d10a442d10c443510f44211104449113444511e445111c4651196465519a465d19bfffd198467119e466519f468119d46891a346851a546911aa469d1a646a11ab46a51ad46c11ae46bd1b146b11b246cd1b446d51b846d91b746e91b946ed1bc46f91153600a231a5c31c46fffff47051c0470d1c247151c747111bd47251c847191ca47311cb473d1d047391d247351d1475d1d447591d347611d947551db4773fff47691dd47791df47811e1478d1e447951e647891e747a51ec47a91e847ad1ed47bd1ee47d51f047cd1f247c51f847d11f747d91f947ed1fc47e920048111fd4460d7c28806b00cb11fe447520348051ff480bfff482920648152074821210482d209483d20c4835211483921248512134855216485d218486921f4873fff448121d4879219488121b4889221488d225489922448a122748a522a48ad22c48b922d48bd23148c923048cd23448dd23548d923a48f923948e123d48ed24048f11253604a321a7c32afffd241490d242491523f4911246491d248493524a492d249493924f49312504949251495525349592544961259495d25b496925d4971260497bfff497d26149892674991266499526349a926949a126c49b927049ad27149b526f49c927349dd27449d527649e127a49e527c49ed27e4a0127f4a1527d447cd7e289c6a30c7d2824a13fff4a192814a2128c4a1d28a4a252834a3528e4a4528f4a4928b4a412944a552964a4d2974a6129d4a6529f4a7929a4a9129c4a6ffff4a812a14a8d2a24a952a74aa12a64aad2a94aa92af4ab12ad4ab92b14add2b04acd2b64ac92b94ad12b54ae12c04aed2ba4af52bf4b092bc4af92c14b0d122360ca331ab8330fffd2c54b1d2c64b252c44b2d2ca4b352cc4b212ce4b452cf4b412d24b4d2d54b512e04b592d74b612da4b652db4b712dd4b792e14b7d2e54b8bfff4b8d2e64b912e94ba92e74ba12ed4bb92eb4bc92ec4bc12ef4bc52f34bdd2f44be12f54be52f64be92fb4bf52fe4c112fc4c0d2ff4c013014c09306448cd7f28846a10c77fff4c153074c2130c4c293094c353114c4930b4c393104c4d30f4c513164c6d3154c613174c7131d4c793194c693214c8131f4c8d326fffd3244c953274c893284ca532d4ca932b4cb932c4cc132f4cc53334cd93324ce53374ce13354cd133b4ce933e4cf133f4cf53424d013464d113414d0d3484d291243608a351ac432d4d151264d1ffff4d2534b4d3534c4d3d3554d393514d513524d4135a4d5d3584d4d3594d6d35c4d5935d4d9d3604d793614d7d364fffd36544853634d993624da13694db136b4db936a4db536f4dc53704dc937a4dd13734dd53764ddd3794e0137b4df53784df13824dfd3834e053864df93844e1538a449cd8528d06a00ccbfff4e213874e3138e4e2538b4e3538f4e553904e453934e693944e493974e5939e4e753994e6d39f4e613a04e853a24e713a34e913a54ea53a6fffd3ab4ea13a74eb53aa4eb93ac4ebd3b44ec13b24ecd3b74ed53b14ed93b84ee93be4eed3b94ef13bf4f013bd4f0d3c24f113c14f1d3c54f2d3c84f191283610a241a8831efffd3cc4f293cd4f393d14f3d3c94f4d3d04f553d44f5d3d24f593d94f6d3d84f953dc4f793da4f7d3e04f853e24f9d3dd4f913e8fffd3e34fad3e64fa93ed4fa53ec4fbd3f14fc13f24fb93f34fd13ff4fd53f94fd93fb50093f84fdd4044ff13fa50014074ff54014ff940350194055025408502940b44a4d8628d86b20cbbfff50306b4503540e503d411505d4105049416504d4145055418506541a507141e5075420507d422509141b50994285085425509c6b6fffd42b50a542350a942e50b542f50c143150c942c50cd43550d143750e143650e543b50f543c50e943e50fd44051094415115443511144751254485131446512d12a361ca371acc32ffffd4505129452515544e5135454513d4515159453515d45a5161459516d45c517945d518145f51894635185464519946551a1469fffd46b519d46a51b547051b146e51e146f51c947551cd47151dd47451d947c51e9482521547e5219483521d4845229489522148e522d495523148f5235493524149144acd8d28e06b80cd3fff35e149452690f6525d0f7546151a546d519547151e547551f54815215489524548d52554a152654a552754a952b54b952d54c552f362112d54b1116fffd53554cd53d54c153654d153754e553854e953b54f153e54fd54155015425511545550d5475519548552954c552d5495535551553955251e50f535c49ed19a42e5526154ffffd55355595545555558556955b5571557556555d5581563558555e557d564558956555a956b5599568559d56955b156dfffd4a055d556f55c157155c957355d957755f557455e957855e558155f957b560957c560d58055fd584561d5895615586562d58f56295905639591564d58d56214a144b8d8928e46b50cc5594fffd592565d5955665596566159a566d59c567959d568159f568d5a456995a256855a756955ae56bd5ac56a15a956b55b056affff56cd5b256c55b456d55b856d95b756e55bb56e95bc56fd5bd57015c156f95c657095c3571d5c4572d5ca57155c9573d5cd57395d057455d357315d257515d8528913a3630a3b1adc333fffd5d557595d7576d5da57655dc57755de577d5e357815e557895e757915e857855ec57a55eb57a95ee57b55ef57c95f057d15f157d55f357d95f7fffd5f957e15fb57e95ff57f160157f95fd580d6025801606581d6055825608582960c583560e583d610584560b584d6125851615585d618585949f446cd8e284c68f0c2ffff586961b5875619587161e587d6205885626588d627589162558a162958a962d58b162e58bd62b58c163358c563258d563458ebfff58e563858d963758ed63d58f963c5919648590564258fd6435911649591d64a592d64c593564f591564e59556505949653595965759456545965658596965c529913c362ca3a1ae4335fffcd8f525965f529565b598165d598966159ad6635995666599166859a566c59b566759a966e59c967059c566f59cd67659d5674fffd67759ecd92529147b59e167959e967d5a0d6815a0967e5a016855a196845a2567f5a1d6915a296885a2d68c5a356935a396965a3d6945a416925a656975a554a34500d9828f46bb0cdffff5a716a05a6d6985a7969d5a7d6a15a956a35a916aa5aa56a25a996af5a9d6a85ab16ad5aad6b15ab96b05ac96b35ad96b55ad16b75afbfff5ae56ba5af16bd5afd6bb5b056c05b0d6c25b156c65b256c85b316c45b1d6cd5b396ca5b3d6cb5b416d45b496d15b5d6d55b4d6dd5b696d85b656de52ad13b3640a3e1ae8336fffd6df5b6d6e25b716e15b8d6e05b996e45b956ed5ba56e75bad6ea5ba16ee5bb16ef5bc56f35bc16f65bd56f25bdd6f85be56fa5c03fff5bed6fc5bf56fe5c057035bfd7075c097045c1570d5c257065c2970b5c2170e5c317105c4570f5c4d7145c597155c5d7185c6571d5c6d71e5c6971f5c814a844f4d9929086be0ce971c5c857225c93fff44b17285c957265c8d72b5cb172a5ca57345cb572e5c9d7315cbd7375cc97335cd57365ce97385ce573e5cf173b5cf573ffffd74043e17445d217415d1d7455d197435d0974c5d297495d3574f5d4574b5d417525d557545d617565d4d75a5d5d7595d6d75c5d8575d5d7975f529d1323668a251a9832252fffff5d9913e5d817635d917625d957675da97705da17695dad76d5db97725dbd7715dcd7755dd17775dd97795ded77c5de177afffd13f5df94ac5dfd7825e0577d5e0d7805e117855e217865e357875e2d7895e3978c5e3d7915e517905e497955e697965e5d7935e6179d5e717995e6d79e5e854aa450cd9d29046bd0ce7fff5e897a65e7d7a45e817a35e957ac5e9d7a95ebd7ad5eb97b25ec17b35ee57b65ed57b85ed17bb5ef17ba5ec57bf5ef57b75f097be5f03fff5f1d7c35f057c45f157c95f217ca5f2d7cd5f417ce5f317d55f597d45f3d7d75f497d95f4d7d85f6d7d15f717dd5fa17da5f797df5f8189c62757e15319141366ca3c1afc33b28fffff5fa589e628189f62958a162898a3629d8a462a18a962998aa62ad8ac62b58b862b98b062bd8b262e58b162e98b562cd8bbfffd7eb62d8a2662d18b762f18bd62f98c162fd8c063198c2630d8c563118c8631d8c963298cb63358cc63398cf63458d063558d363518d763658d263698db5fb94c04508d5a29106c00cf18d6fffd8dc63618de63858e0637d8dd63898e5638d8e4639d8e663a58e863b18ea63ad8ee63bd8ed63c58f063c98f363dd8f563dbfff63d18f863e98f963ed8fd63f98ff63f1900640d9016415902641d9046421906642990b642590c643590e644190f64459136451916646191b646591264557ea53151443654a511b343496477fff52a591a64719206479917647d9236485922649192d649d925649992964a192b64a992e64b192f64c993064e193164d993964cd934fffd4af64d593764ed93a64f194164f594064f993f6509947650d9446521946652594b651594a653594c653d94e65419546545952654d956655d9585fb54c24524d9e290c6c10cf57f06555959656ffff657d95a657195d6585960658996365799666595967659196865ad96965a996c65b997165bd97465b597065c97ec65e197365d5977fffd97665f197d65fd97a65e597e660d97b660598566099846601986661d988662998d662d989663998f66319916641992664d99466557ef51f50f935d49ee19b42e9fffd9965fc599d36719976665998666999b667199e66859a066959a2667d9a6668d9a966a19a766919aa66b19ab66b99b266bd9b5fffcda266b59b066d17f666c59b366d99b866e59ba66dd9bb66fd9be66f19c367019bd67099c567059c467219c767199c967319ca672d9cd67399cf67459d05fc94c44518da129186c20cf97f8674d9d467619d567599dc675d9d267659da67799dbfffd9dd67819e2678d9df67919e567859e6679d9e867a99e967ad9ec67b59ee67c17f467bffff67c59f267d19f367dd9f667d59f867e59fc67e99fb67f99fd67fda006805a036819a076809a046825a056821a0b6829a0c6835a1368397f3524910e3628a061a082fefffd12f6021a0f6841a156845a12685da186851a166879a1c6865a1a686da1d6885a1f6889a20688da246899a2568a1a2768a9a2c68a5a2b451ffff601da2f68c1a3168b9a2d68c9a3368d1a3568d9a3868dda3a68f1a3968f5a3f68eda4268f9a406911a45690da416931a4b6921a496929a4e5fd54ad44c0da328a06a40c83fff3478da03470da535d0d9436a0dab3690da6367cda736b0daa36d8db736a4db836e8dbb36fcdbd36f8db93700dc136f0dc2371bfff370cdc536b8d9735d8d5b34f4d1f3404ce33314ca73224c6b3134c2f3044bf32f54bb72e64b7b2d74b3f2c84b032b94ac72aa5a466935a47693da5069457f7530514a371ca481b10340fffda52694d8096955a54695da586965a566969a5b6971a5d6979a606985a62697da636991a6569ada6a69a5a676999a6869b5a6cfffda6e69bda706019a7269cda7569c5a7b69d9a7469e1a7769f1a7969e9a7d69f9a836a09a7f6a01a886a11a866a15a816a29a896a35a876a31a8b6a49a8e60294be4514dcc29146d00d33fff6a3da936a41a916a59a956a51a986a5da996a79a9a6a75a9b6a7daa16a71aa06a89aa36a95aa76aa5aa46aa1aac6aa9aab6a99ab2fffdab06ab5aaf6ac5aae6ad1ab66acdab56addab86af9abb6ae5aba6af5abf6af1ac36b01ac16b1dac96b11ac66b09ac86b15acb6b39ad36b29acc6b35810530d14c3720a501b3034852bbfff6b41ad16b49acf6b51ad56b59ad96b5dad86b71adb6b69adf6b75ade6b85ae06b91ae36b89ae76b95ae86ba9ae66bb1aee531daed6bc7fff6bbdae96bc9aeb6bd5af46bcdaf06bddaf66be1afc6be9af96bf9afb6c01afd6bfdb036c19b026c1db086c31b016c25b056c29b046c39b0b602d4b544c4dad28a46a50c87fff6c41b0d6c45b126c3db136c55b166c51b186c5db196c75b1a6c6db1e6c7db206c71b236c95b266ca5b216c89b246c9db286cb1b2bfffdb2a6cbdb346cb5b336cc5b366cc9b306cd5b376ce1b396ce9b3d6d01b3b6cf1b3f6cf9b416d09b436d11b496d15b476d2db466d31b4a6d21b4e6d3d80c532114e3750a521b3834afffd4b16d49b506d35b536d45b546d59b556d61b576d65b5b6d69b5c6d75b5e6d7db606d85b656d8db646d89b666d9db696db9b686db14c96daffff6da9b6f6db5b706dc5b726dcdb746dddb766de5b756de1b7c6de9b806dedb7d6e11b7f6df9b826e29b906e2db8d6e31b8f6e49b936e39b9160394b344d8db228b86aa0c99b94fffdb955329b966e61b996e5db9e6e6db9a6e7db9c6e75ba76e81c207085ba27089c246e91c237095c277099c2970a1c2b70bbfff533dba170bdc2a70c1c2c70c5c2d70cdc3270d1c3570ddc3870f1c3a70d9c3970f9c40710dc3f7105c42711dc447115c46712dc497121c4a7135c4c6ea580f53451583724a531b3c34b7149c4ffffdc4e5fedc517151c56714dc50715dc587169c5d7155c627171c5f7179c607185c68718dc6571a9c647199c6d71adc6efffdc6771a5c6f71c17f971b1c7671e1c7471e9c7171cdc7271edc7571f1c7f71f9c7d7201c81720dc857209c847219c89721dc887229c90722dc8c7239ba560514cb452cdd529506d10d37fff724580d7235c93723dc947259c997269c9b7249c987271c9e728dc9d7281c9f7289ca47285ca57299ca872a9ca772b1ca972b7fff72adcae6045caf72c9cb172d1cb672e9cb972c1cb772e1cbc7309cbe72fdcbb72f5cc1731dcc8730dcc57301cc47319cca7325ccb7331cce7335ccf6ea1812533515a3758a551b4c34f7343fff6ea9cd27369cd77351cd67361cdd7355cd9736dcde7371ce1737dce07389ce37391ce87399ce773a5ce573adcea73b5cec6eb1ceefffdcf573c1cf373e5cf273d1cf673e1cf773e9cfb73f5cff73f1d0173f9d027401d037411d057421d06741dd097429d0b7431d117449d107439baf604d4ce4534dca29286c60d097aa5f997e5fffd7e35f897e75ff17fa6055816605d819607181b60798246069825609d82a609982860a584460b182b60b982d60bffff60c183160d18185ff57e45f197a85e2976c5d397305c496f45b596b85a6967c5979640588960457995c856a958c55b955054c9d137451d15745dd166ec18335341159375ca561b4834e5eaffff52c9d1952658216081d187469d1b7479d1d7471d1f7481d21748dd227499d277495d2474a1d2974a9d2c74c5d3274b9d2f534983574c3fff527180174d1d336115d3674ddd3874d5d3a74e5d3b74f1d3e74f5d427501d4174fdd437515d447521d4c751dd4a7519d4e7535d51754dbad60c94b744ccdaf28a86a70c8d7fe5203fff6e0dd527541d557559d4f7551d577565d58756dd5d7569d5c7579d5f7581d6175a1d647589d637599d6575add6d75b14dc6119bae75c5d6afffdd6e75c1d6f75c9d7875cdd7675d1d7575ddd7b75e5d8175e9d7c75f9d7d7601d8875fdd837611d867625d827631d8e7635d8a6e1d7ff51fd0fb35dc9f119bc2eb608ca2b60d9d8ffffd8397645d8b7641d957649d987665d947669d9d7659d937679d97766dda97685da07689d9f7691da77699da8295d8477673fff607584276a9dad76bddab76b9dac76c1db176c9db476d5db676cddb876dddb976e9dbd7709dbb76f1dbe7701dbf7711dc57719dcb771dbb460dd4b944d4db128b46a90c97fff7721dca61254dd7725bb17741dcc773ddd37735dce7745dd27755dd77751dd67761dd97769ddc7775ddb7779de07789de37793fff537d8486eadde57799de977a9de777a1deb77b1ded77bddf277b9df077d1df577c5dfa77cddf677e1df977dddfb77f9e037801dfc7809e047819e016ec984a53811523760a581b50350fffde0a6ecde0b7815e077825e087831e0d7839e0f7841e127845e137851e157859e197869e1e785de18787de1c7881e257885e22fffde24788dbb97899e2778a1e2978a9e2b78b9e2d78b1e1b77f5ddf7705da37615d677525d2b7435cef7345cb37255c777165c3b78c1e2f78c5e3278d1bbb610d4e1456cdd9296c6d70d4ffff457de3360e1e3678d5e3778f5e3978e1e3c78f9e3f7909e4078e9e437911e417915e48791de4a7919e497931e4b793de4e7947fff4571e5060e9e537959e527935e547955e577969e5d7961e5b7979e60797de617971e637989e64799de6579a5e6879a9e6679b1e6d79c1e6b79bde6e6edd84c538d15d3774a591b543516edbfff79c5bb579c9e7679cde7979e1e7a79d5e8279ede7c79f5e7f79f9e807a05e837a21e847a25e867a2de857a1de8e7a31e8ffffde8d6f19bbd7a45e8a7a41e927a4de947a59e977a65e9a7a61e9b7a75e9c7a7de9e7a89ea17a81ea37a95ea67a9dea47aa1ea97ab1ead7ab9eaa7ad1bc861354de4578ddb29686d60d4bfff6f1dbcb7aadeaf7ac5eb77ad9eb57ae9eb87aedebe7ae5ebd7af1ebf7b05ec47b01ec27b15fa57b29fa47b0dfaa7ea1fa67e9ffff6f25bca7ebdfac7ea5fab7eb9ec67eb5fb07ec5fb37ec9fb57ee5fb47ee9fbb7ef1fb77ed9fbe7f09fbd7f0dfc97f11fc67f1dfca7f21fcc7f35ed66f3584b53911613770a5d1b64355fffdec77b25ec87b35fc57f2dfd07f39fcf7f45fd27f51fd37f81fd57f61fda7f5dfd97f85fdb7fa5fdc7f8dfe27fadfe57f99fe4fffdecb7b31fe77fa9ed27fb9ece7fb5fe87fc1fef7fb1ff17fc9ff37fd9ff57fe60007ff9ff77ffdffa7fe2001801a002800e0048016007802a0097b55bd2613d4e24594dda29bc6eb0d9ffff6e049f3600a008802e00e803e00d80320148046010804e015805e016806201c807601e8082022807e025808602780aa0238093fff6151bcc809a02927d202880ae02c80b602e80be03280c603380ee03680d603a80d203d80fa03c810203f81060428112046811e048810e04a8125ed06f3984e53991603778a5c1b603546183fff7b51bd0812ded7811604d814204f814a0518132053816e054816205a8172059817e05d8182064818e0618196067817a062fffd8616f3e06a7b4ded881a206681ba06981be06b81c207181ca07681e206d81de07981ea07c81f607e81ee07f8202081820a083821208582220877b65bd161694e945e0df429c06ec0da1eda44660868227fff822cd918239ede823208d823e09082620978252095825a09b827a099826a09f82760a082720a182920a68289edb4588dce7b77fff82960a9828e0a782ae0aa82b20ad82ca0b682ce0ae82d20b782d60b882ea0bb82f60b982fe0bc83020be83060c4830a0c78315edc6e8d81f526d117364ca0f1a2c307830ffff61460c8832e0c983420cc832a0d3834a0d583460d683520d783620d9836e0da83720dd837a0e3837e0e183820e5839e0e6618a0e2fffe0e883a60ef83c20ea83c60ee83ce0f283d60f483e20f783da0f983ea0fb83f20fe84020ff83f6101840e104841a1058442107843e10c7b7dbd361414cc4520dc429006bc0ce3fff52d94fb7b8183b7b95ee37b8a10d843a1138446108844a116845e114846a115847a11b8466118848611c847611f849212b848bfff5395ee152c1ee960f5ee4848e12684a9ee684b613284b212e849612f84c613084ce13484da13884de13584e613c84ea140850a13d84fe1438525ef06f5185253e917637c8a6e1ba8366fffe1447ba213b8506148853214b8536151852a14e854214f854a153855a155855e158855215a856615e856e15d858215f8ca6162fffe1668585ef1859e16885a616a85ae16c85be16e85c616d85c217285ce17485da17785d617885f217d85e617e8ca232b85ee32a85fe1848cb21807bcdbe462054fd45e4df529c46ed0da7fff614db2e861e1857ac2186862218c862a189862e18d864218e864a18f8666191865a19386521958cb632f8cc632e8cca3308cda1977bcbfff60fa19a866e19c8689bba8cde3338cd23398cea3388cf233b8cd633f8cf63408d1e3468d063488d2e3438d2634a8d3a34d8d3e34c8691ef56f5585553611503740a4c1b20344fffdef76f6619d86961a3869a1a78d463507bd23568d4a3558d5e3588d663538d5235a8d7a35d8d8635b8d7e3668d923658d9e368fffdef66f5a1a87be21a986aa1ac86ba36a8db63728da636f8db236b8dc636e8dd63708dce3768dde3748de237c8e0a3798dee37d8e0e37f8e121ab7be5be6618d4e7458cde0297c6db0d5ffff7be9bb87bee1b186be1ad8e163878e1a3888e2a3898e3238e8e3e3908e4638b8e4a3938e5a39a8e566b18e5238d9b2a6cc9ba1efc6fb5efefffe1b086ca3978e661b48e6e39d8e823a38e9e3a18e923a58e9a3a98eaa3a28ea23ac8eb66ad9b3e3ab9b2e6ce9aba3af9ba63ae86d5f006f0583f52ed13736cca2f1aac32786cffff52761b886de1ba86e63b28ec63b37bfe3b08ed23b58ee23b78eee3c28efe3c48ee63c58f023c18f0e6b08f1a6ec9aca6ac87014e87bf61c1fffe3ca86f21c387123c78efa3c88f263cb8f323d08f463ce8f3e3d28f5a3cd9baa3d39bb66ee8f5e6f69b626ba8f667298f561c77c3dba6608949e4468d96284868e0c294fcfffdf03867a1bb871a1c287161cb45de1c887261cf872a1ce87321cd87421e7874a1df877a1d1878a1e0878e1e1879a1e58793fff4591f0e53ae1e887a61eb87b21ea87b61ef87561be8682182859214684a210a83b20ce82c209281d205680e201a7ff1fde7f023dc9c923dd87c1f016f9d88053f917a37d8a721bb836afffdf117c09be587ba1f38f8a1f48f7e3e38f823e48f7a3e18f9e7258f9a3e88fa63e58fb23eb8fb67269caa7288faa7329d127436fa7fff7c561ff87f5f1087f23ee8fd23ef8fce3f18fea3f58fc23fb8ff63fc8ffa3f78ffe7469e164009d2272b900a6ef9b426b39006742901a1fe7c59bea61914ed459cddf29846dd0d65be88803fff619a201880a405900e4079026408901240a902e40e9d4240c903e41a904a41b90466d19d1e7809e0a4139d2677e9e0d882fffdbd7882240d880e41590662049072418907641e907e421908a42490964239e124209e32786909a74a9cb24279bc26d29ad24289dfe4298815f136fad86753a91663788a5e1b68356881a20dfffe20a882e20790c642d90de42b7c4a42c90aa43390be76e90c243690e643b90ea7689d9e7669d9676490f27629d8676087c5f14fffe209883e43e883243f883a43d90e24429102441910e44691124549e7279d911679f9e064579d1672791266eb9b366af915676391662167c5dbda61594d44550dd129346c90d16212886bfff915a45a917e458916e45d917245e918246191924639c52465919a46292424699c3a70d9c3270b9c2a7099c227079c1bfff884646b886e46791b246891d246d91ce47691be4729b5671191d66b79bce7f69e7a7a09e867899dae74d9cbea8aa1427aa9eea7a29f6247888e1f1c6fb986553b11683784a601b703588873fff535a2147c62477888221f887647991f647a91ee47c920e47f920248191fa4829212485922a486921e489922e48d9246a4e7c67fff5366222888e23b874e22192524929256497926649a925a49b92724989276493912a4a0927e4a1928a4a8928e49ea94a4a992927da929e2397c69bec61b14ee45a4de629886de0d6bfff43f18007c11f056e161f57c1a1f687e244887ea44e911e44b91364a5913e4af92ae4ae92c245192c64b292d683292d24b6a9b1bf161a3fff7c6e21e43e9f0892ce1d688a5f1f92de4ba92e24be92f64b992ee4c2930223a92f24bf93064cc9316a8b931e6d4a8c6a4f9f664cd89d5f1d6f6185b535d153373ca4b1b1c3437d2a1dcfffe1da87661d8875e218884df1e889a21587de22788f222488aa228889623d88fe23088fa241892a240890a243891a245fffdf208961f21891e244896624888be21787e61db86f619f8606163851612784260eb83360af824607381560378065ffb7f75fbfa32288c933a2747c95bf061f94ff45ecdf729cc6ef0daffff7c8a4c393424cf93264d293524d193564d393624d693667a39f224d79e9e7bb9e927bd9efa7bf9f02a51a8d2a339ef2a6fa8c24db7c8e4dcfffe4da93824e1937a4dd93aa4eb937e4ec93ba6d39e1e6b59bc67f79f7270f9e96b029da674b9cb6a8ca9baa50a8caa709f064ef895df276ef183c52e113436c0a2c1aa032452ea22b894e24988b224e892e2508937fff893e251895a25a895225b898e2628986260897e25e897625c899226689a626c89da27789e3fff89ad4b489f627a899624c88ba21087ca1d486da19885ea15c84fa120840a0e4831a0a8822a06c813a0308049ff47f59fb8a9c67df93c627b7c91bef61a54f045b0de529906e00d7186a7c99bf2fffdeea89aa4ed9426508942a50f943250b93c250d9fe6510943a7c29b5a7c39fe27fb9fea7fca0da835a0d2833a503fff61adf2e6fce279944df2c94465159452512946e6d9958a580949a5449bca7fd9f6e7c49e9a7889daa74c9cba7109bd26da9adaa6da0de59e8a09f2d700987f540117c37cca741bc036cfffdb889391b8693ce4f7938e22d93d24f593f64f293da52793e64f8945a528946252b947252994ba52a94b252d94be532951659f700dbf4951a292985bfff976a5bc968a584959a54894c251a93ea4e9931a4ad923e471914e435905e3f98f6e3bd8e7e3818d8e345ab9a90497f227e7c25b89601548143f4d7927d46710bb7fff6f7d8587cc1f2f88ce2317cca232932e4fc8a524e593ee4fe93fe54a940a53194da54b9be26f79c4aa35a94ea8dab22a8fab19c0461bbfff7cd627c7c29f2a945e26789fe298951e53394d2549940e505953e54e95325529536a8eab9e554954ea91a9cea55a8deac79f765638a4df4b6f6d857534d14f372ca471b0c33f6f7bfff7d3229a8a56551955e281959e55695427e29f7a7c59f828049f8e7ffa0027fea0e2851aabe852aab6aacaaaeaaaaaa6aa88a65f31fffdbbe89ba5558a5e55895a26d79ae27139bd674e9c5a78aa0ee76ca00a7e49f1a7a8ab26acaab2e730aa42a72a952a36aaba83997022967d39bdc61714da4554dd229386ca0d1bfff88d5e74620df2994d5bbf89a2537940653994e253b94ea53e94fe6db9b727159b7e7529d3eae4ab32b04aba2ae9ac1ab03ac1ffff61bdf4d6fd5f338a722b1947e56a956656495be5a09572565a056582a152853a2368aba416b05ab96acdaacaa94a9daa58a8eab0ca5065a18b3df4f7015886540917e37e8a761bc836e95a7fff968e56b969256d95b2588986a7e19f9a801a102855a0ea83ca1668aca16aaeba162857abbaaeaad02b3eae6eb9aae66b4395bbfff96a257596166bc9dc273496067ac9e3a7e89f2a806a052856a10a8ada32685ead06906ac2eaedab3eab1aa4ea75a95ea39ae6288e96a629b7d41bf661c14ef45a8de7298c6df0d6dc06fffe28088d1f518a15f07939e29f941e5198b425209bf651d94866f99bea751acfeb9c9db6b08ae76b9eaeeabb9aee2bb7aedbfff7da1f366f022368a1a26f96f629d96fa29e969e5a5961a5c1976e617ae867179d4eb429cceb0dabbead1aacea95a9dea59a8eebbda2ba5f98b51f53701d884540517d37e0a751bc436dfffdf347cde818894a754a05e2a19d5e816a06e81aa06681da07e822a07a820ad16ad0ad1e81cae06b80ad22b7eadf6b7cadeeb7afffdf697d562b28a8a5bf9aee76f9cda7189dc67c9a2c278da0f685baeeeb9fa0167e7ad127abac26aecab3aab0aa4aa74a95aa38ae0a823994a2ce7ce5c08621550345fcdf929dc6f30dbdee7378ffff7db187289c226d95c227195c657395ca7319c6e576956e7909e3eb2bacaab29aca2b27ac9ab25ac92b23ac8ab21ac80dfbfffdecf8ac2287621deeb969a58396aa2a0970a5c3977678b97eebbcae9ab839dd6b499cd6b10abcaad4aadaa98a9eaa5ca8fab2ea2be5c58b45f6b6fe187353c516b37a4a651b8435dfffdf388a0e2b3948e2b47cea5898ad652595065619e4e619961eb7f9faa739ae8eb84aefaba0af12ba2b0cec32b0c6c30b0bec2e8c29f6a7d4bfff8b4a2888a8e577962e5c699565de97e289aa50a8d6af16ba7ae228aaad32b2fac46af3ab56ab7aa66a7ba976a3fb0d291298722bb7cfdbc261014bc44e0db428c06ac0ca3fff61d5f3b7d025ae8a9a55f97827cf977e5c49dca7cba18283ea2e27c7a172897a17e895a252893a24a891a24288fa32a94ea57bfff61c5f6d7aca2b697265dca50e5ada2ce5e1a32e8b1a25a61ea196841a0a680b9fb67d09ec67949dda7589cea71c9bfa6e09b06c35a41e65a8b71f427025888541118037f0a781bd0370fffe2a57ca1bf97dba57995d22a4963a58a963258d9ae66bdad36b6a9afa6c2ad9eb66ad96b0aad1ab62ad86b60ad7eb5ead76b5c702bfff7d5a2d37d0e5c78c3a58f96b25fd995a5e5b0de8cca5128b2af02ba4ae1a908ad2ab2cac3aaf0ab4aab4aa5aa78a96aa3cad8e962986e2a77dbdbf761b54f245b8de429986e20d7bfff8ae5f3ca2862baa11e8b4a33a8b6a2d68cda3428cfa346c01b0028d2ada2b85aefebfbafeabf9afe2bf7afdabf5afd2bf3afca30d7dca2d5fffe7e9a01e8249eb6843a1868baa426c36a262945a366bc3ae96b87ad92b4bacb6b0fabc6ad3aad6a97a9e6a5ba8f6bfca5865e28addf3d6f1184152f513936d4a311ab4329fffe2848a3a2ac8a2628c8aa628a8aaa2a88aba2ab8ab62b88afa2fa8af62bc8b022bf8b0a2c38b5a2d78b062f08b622d98bb62ec8c43fff8b6e2c58abe28d89ca25588de21987ee1dd86fe1a1860e165851e129842e0ed833e0b1824e075815e039806dffd7f7dfc1adae82597fa2ef7dd1bfa61e14f445c0de829a06e40d83fff8b118767dce2c696425cb97225ca9736826973a8219f96b89b07ab69af06bfdaffec19affac17b05ac15b052c13b04ac11b043fff61d1f3e8b225ab950e2ee978e5fa9742618a2e6c39a52ac05a582bc9aeaeb8dadbeb51acceb15abdead9aaeea9da9fea61a90ec18a43a6548c31f70702d88a541918237f8a7a1bd837295ebfff9644dea966659894f62f19656594964e592967659796c65cc97565cf974e620987e6009876653995e67499ce67299c6670fffcdec99622f6988660297925d196d259695e255a94f251e94024e293124a6922246a913242e90423f28f523b68e6237a8d7233eb06a95f99ea30b7dd9c0d62255054604dfd29e46f50dc7fff95fdbc37d165e98b2e5e69fba883988e622a18a87fa1fa87da1f282aa1ea879a1e2877a1da875a1d2873a1ca871a1c286fa1bbfff8bc9f546f165e797fe963a51a5b0a42a624a3528bca26e659a192844a0a28089fb27cc9eba7929dd27569ce271a9bf26de9b02c3ca2026758c3df77703188b541d18337fca7b1bdc37396cbfff966e2ca95ee5af975e5d2981260c982e60a9806608981e6069816625980e63e98f663c98ee63a98e663898de63698d6634fffe67e99722c9989e60997a25d496ce59a95f255d950252294124e693224aa923246e914243290523f68f623ba8e7237e8d82342b0e2968990a3147d61c0e62315084610e0029f06f80dd3fff617a2dda27689ea2ee8d3a2728d7a52ebe7a51e948a53ebe3af8abe1af0abdfaf7abddaf72bdbaf6abd9af62bd7af5abd5af53fff8bd185d9ec27cea02a8a0a2fa846a20a94ca372c3bb06ec06a432bcaaeb2b8eadc2b52acd2b16abe2adaaaf2a9eaa02a62a912be0a59a6788c49f79704188e54291863808a7e1be8376975bfff96d655e983a5ea97ae628989a5ee98a662a98ae62e98b2660990662d98fe698990269699da6949a4e6929a466909a3e68efffe677996e64398be60f97b65d896ea59c95fa560950a524941a4e8932a4ac923a470914a434905a3f88f6a3bc8e7a3808d8a344b07e9649a5e3117d5dc0f62355094614e0129f46f90dd5f0bfffd8037c325d98a4228b9836612b072c9b985283fa122c97b25ac1db252c93b24ac91b242c8fb23ac8db232c8bb22ac89b223fff7dc5eed8b6a64460122f397b26799976965a42ec3ab08ac04af9abc8aeaab8cadbab50accab14abdaad8aaeaa9ca9faa60a90ac9aa5266958c4df59704589154351893814a811bf4379fffdbfc97d5f7896de2cc8bd65f097bec23b106c409ea67b2b1e6c78b1dec76b1d6c74b1cec72b1c6c70b1bec6eb1b6c6cb1aec6a704bfff7d6a2cd991a65f8b7a5f79a66c9ea59e90db112c24b022be8af32baeae42b72ad52b36ac62afaab72abeaa82a82a992a46b1f28d899f62f77de9bfd61e54f545c4ded29a46e50d87fff8be6950a5468dda5a696aafaa96cb0f6cb9b27296fa5bac80b2d2cb3b2cacb1b2c2cafb2bacadb2b2cabb2aaca9b2a2ca7b29a315fffe803a1ee85da356899a5368b7b256c7ba43ec3fb086c03af96bc7aea6b8badb6b4facc6b13abd6ad7aae6a9ba9f6a5fa906cb5a5ae67b8be1f75700587d53e517537c4a6d1ba43658bf667cfffe5b899fe2fb991e80ca3ee8fa9a0e8f8a3de8f6a3d68f4a3ce8f2a3c68f0a3be8eea3b68eca3ae8eaa3a68e8a39e8e68c5bfff8b7e69a997a610a5b695496da91095f68daa2fe8a2a212866a12682ba0367ef9f467b39e567779d6673b9c766ff9b866c3b1f68fc9a062fc7df1bfe61e94f645c8dee29a86e60d89c158bfbfff8bfe5b98c62867a46a919a4625bba45a915a452913a4c2911a4ba92da4b292ba4aa929a4a2927a49a925a492923a48bfff8c09be19a026618a3e970a54a2e1a45e8f9a36e8bda27e881a18e845a09e8099fae7cd9ebe7919dce7559cde7199bee6dd9afecb7a4be69b8c5df447059892543918a3818a821bf837a9a0bfff98c630097ce30445b6cbc9a12c42b35ecd6b266885b2e2cd2b346cd0b33ecceb336cccb32eccab326cc8b31ecc6b316cc48c77fff455a2e098ca66497ca69cb2eaca0b1fa934b11ac28b02abecaf3abb0ae4ab74ad5ab38ac6aafcab7aac0aa8aa84a99aa48b36a9729a163037df5bfb61dd4f345bcdeb299c6e30d7ffff9989f5c992a630999691ba4e2937a4da935a5d2933a4ca931a6a29a7a69a9a5a6929a3a68a9a1a68299fa67a99da67299ba66bfff9a19f5b9922663984e971a55e939a4728fda37a8c1a28e886a1a284aa0b280e9fc27d29ed27969de275a9cf271e9c026e29b12cd3a6a669d8c65f7e7065895544518d3824a851c0437d89cdf6297da2e3fffec8297c6cf897d2cd8b3d6cf4b3ce8feb3c6cf0b3beceeb3b6cecb3aeceab3a6ce8b39ece6b396ce4b38ece2fffdf638b8a64599aa6898c16cd5b2feca1b20e9abb11ec29b02ebedaf3ebb1ae4eb75ad5eb39ac6eafdab7eac1aa8ea85a99ea49b3ee9559a7e31b7dedc13623d50b461ce0329fc6fb0ddffff8b9a6497d06c65b19264bb09a666b182c5fb17ac5da292c5bb16ac59b162c57b15ac55b152c53b14ac51b142c4fb13ac4db133fff8c05f5d99366679846cf2b352cb6b262c7aa6aac3eb082c02af92bc6aea2b8aadb2b4eacc2b12abd2ad6aae2a9aa9f2a5ea902c5ca5ce69e8c69f46705189054311883810a801bf0378993bfff9931f5eb372cbe8b1ed52a4ead50b53ed4eb536d4cb52ed4ab526d48b51ed46b516d44b50ed42b506d40b4fed3eb4f6d3cfffe68a7bb22e4993e953b3dacd9b2eec9db1fec61b10ec25b01ebe9af2ebadae3eb71ad4eb35ac5eaf9ab6eabdaa7ea81a98ea45b5469ad9a8631e7d99c17624d50f462ce072a0c6ff0dedbe28a45f5ffffe615a3828dfa55a991a64298fa63a98da63298ba62a989a622987a61a985a612983a60a981a60297fa5fa97da5f3fff7d81be099a29ac8ba2975a56293ca47a900a38a8c2a29a888a1aa84ca0ba8109fca7d49eda7989dea75c9cfa7209c0a6e49b1ac62a64a6a08c71f7f7069896544918e3828a861c0837efffe2e78ba697899ae976a64e9eca6529eaa7a69e8a79e9e6a7969e4a78e9e2a7869e0a77e9dea7769dca76e9daa7669d8a75e9d68c7e306fffe6a2a6ba995a5de959a4ee91da3fe8e1a30e8a5a21e869a12e82da03e7f19f4e7b59e5e7799d6e73d9c7e7019b8e6c5b3de9eb99b22eb7d91be3617d4db455cdd3293c6cb0d1e9affffe8c0a6cacddb4629b1b45ad15b452d13b44ad11b442d0fb43ad0db432d0bb42ad09b422d07b41ad05b412d03b40ad01b403fffa3129efb55695aa65acfcb37acc0b28ac84b19ac48b0aac0cafbabd0aecab94addab58aceab1cabfaae0ab0aaa4aa1aa68a92ad19a6ce6a78c8df81706d897544d18f382ca871c0c37f98ce2ea99b6d38b4ded36fffed34b4ced32b4c6d30b4bed2eb4b6d2cb4aed2ab4a6d28b49ed26b496d24b48ed22b486d20b47ed1e8c86687fffed539a96d17b3e6cdbb2f6c9fb206c63b116c27b026bebaf36bafae46b73ad56b37ac66afbab76abfaa86a83a996a47b4d69ed99a62e57d85bdd61654d54544dcd29246c50d07fff99426a3a6d29d1a7429cfa6c29cda7329cba72a9c9a7229c7a71a9c5a7129c3a70a9c1a7029bfa6fa9bda6f29bba6ea9b9a6e3fff9a369ee99469b6a66297aa57293ea482902a3928c6a2a288aa1b284ea0c28129fd27d69ee279a9df275e9d027229c126e69b22d56a73a6a48c81f807061894544118c3820a841c0037cfffdeee7d1df487e7df9e7e75f9c7d95f9a7e65f987e5df967e55f947e4df927e45f907e3df8e7e35f8c7e2df8a7e25f887e1df86fffdf827d9df497cadf0d7bbded17acde9579dde5978ede1d77fdde1770dda5761dd69752dd2d743dcf1734dcb5725dc79716dc3db3ea9d29a9a3227e6dc1c62615144640e0c2a207040e01f85a753fffa7c2a0da7caa0ba82aa09a822a07a81aa05a812a03a80aa01a8029ffa7fa9fda7f29fba7ea9f9a7e29f7a7da9f5a7d1fa0fffe9f1a74e9b5a65e979a56e93da47e901a38e8c5a29e889a1ae84da0be8119fce7d59ede7999dee75d9cfe7219c0e6e59b1ed54a8326888c1df836ffd87b53dd17337bca6b1b9c36399bffff9aa2d74b5ced72b5c6d70b5bed6eb5b6d6cb5aed6ab5a6d68b59ed66b596d64b58ed62b586d60b57ed5eb576d5cb56ed5afffe68b99bad57b4e6d1bb3f6cdfb306ca3b216c67b126c2bb036befaf46bb3ae56b77ad66b3bac76affab86ac3aa96a87a9a6a4bb5d6a0f9aa63257e85c1d62655154644e0d2a247050e07fff8c92db1b46adafb6badadb6b2dabb6aada9b6a2da7b69ada5b692da3b68ada1b682d9fb67ad9db672d9bb66ad99b662d97b65bfff8c26d77b566d3bb476cffb386cc3b296c87b1a6c4bb0b6c0fafc6bd3aed6b97ade6b5bacf6b1fac06ae3ab16aa7aa26a6ba936db0a83a6aa8c99fa2707989a54591923838a8a1c18382fffea2ea8b6a2ca8aea2aa8a6a28a89ea26a896a24a88ea22a886a20a87ea1ea876a1ca86ea1aa866a18a85ea16a856a14a84ea12fffea11a7ce9d5a6de999a5ee95da4fe921a40e8e5a31e8a9a22e86da13e831a04e7f59f5e7b99e6e77d9d7e7419c8e7059b9e6c9b6cea2f9aae3277e8dc1f626d517464ce0f2a2c7070e0ed95fffed93b64ad91b642d8fb63ad8db632d8bb62ad89b622d87b61ad85b612d83b60ad81b602d7fb5fad7db5f2d7bb5ead79b5e2db2fffed76b562d3ab472cfeb382cc2b292c86b1a2c4ab0b2c0eafc2bd2aed2b96ade2b5aacf2b1eac02ae2ab12aa6aa22a6aa932d94a84268c8c21f84700187c53e117437c0a6c1ba0364
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 11700 12045)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 11700 12045 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n94 := eval% (catRows 11700 (row 13 30 30 P) 94 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n94eq : catRows 11700 (row 13 30 30 P) 94 0 = block0n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block94n94 := eval% (catRows 11700 (row 13 30 30 P) 94 94)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block94n94eq : catRows 11700 (row 13 30 30 P) 94 94 = block94n94 := by decide +kernel
def block0n188 := block0n94 + (block94n94 <<< 1099800)
theorem block0n188eq : catRows 11700 (row 13 30 30 P) 188 0 = block0n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 0 block0n94 block94n94 block0n94eq block94n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block188n94 := eval% (catRows 11700 (row 13 30 30 P) 94 188)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188n94eq : catRows 11700 (row 13 30 30 P) 94 188 = block188n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block282n94 := eval% (catRows 11700 (row 13 30 30 P) 94 282)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block282n94eq : catRows 11700 (row 13 30 30 P) 94 282 = block282n94 := by decide +kernel
def block188n188 := block188n94 + (block282n94 <<< 1099800)
theorem block188n188eq : catRows 11700 (row 13 30 30 P) 188 188 = block188n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 188 block188n94 block282n94 block188n94eq block282n94eq
def block0n376 := block0n188 + (block188n188 <<< 2199600)
theorem block0n376eq : catRows 11700 (row 13 30 30 P) 376 0 = block0n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 0 block0n188 block188n188 block0n188eq block188n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block376n94 := eval% (catRows 11700 (row 13 30 30 P) 94 376)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block376n94eq : catRows 11700 (row 13 30 30 P) 94 376 = block376n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block470n94 := eval% (catRows 11700 (row 13 30 30 P) 94 470)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block470n94eq : catRows 11700 (row 13 30 30 P) 94 470 = block470n94 := by decide +kernel
def block376n188 := block376n94 + (block470n94 <<< 1099800)
theorem block376n188eq : catRows 11700 (row 13 30 30 P) 188 376 = block376n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 376 block376n94 block470n94 block376n94eq block470n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block564n94 := eval% (catRows 11700 (row 13 30 30 P) 94 564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block564n94eq : catRows 11700 (row 13 30 30 P) 94 564 = block564n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block658n94 := eval% (catRows 11700 (row 13 30 30 P) 94 658)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block658n94eq : catRows 11700 (row 13 30 30 P) 94 658 = block658n94 := by decide +kernel
def block564n188 := block564n94 + (block658n94 <<< 1099800)
theorem block564n188eq : catRows 11700 (row 13 30 30 P) 188 564 = block564n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 564 block564n94 block658n94 block564n94eq block658n94eq
def block376n376 := block376n188 + (block564n188 <<< 2199600)
theorem block376n376eq : catRows 11700 (row 13 30 30 P) 376 376 = block376n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 376 block376n188 block564n188 block376n188eq block564n188eq
def block0n752 := block0n376 + (block376n376 <<< 4399200)
theorem block0n752eq : catRows 11700 (row 13 30 30 P) 752 0 = block0n752 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 376 0 block0n376 block376n376 block0n376eq block376n376eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block752n94 := eval% (catRows 11700 (row 13 30 30 P) 94 752)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block752n94eq : catRows 11700 (row 13 30 30 P) 94 752 = block752n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block846n94 := eval% (catRows 11700 (row 13 30 30 P) 94 846)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block846n94eq : catRows 11700 (row 13 30 30 P) 94 846 = block846n94 := by decide +kernel
def block752n188 := block752n94 + (block846n94 <<< 1099800)
theorem block752n188eq : catRows 11700 (row 13 30 30 P) 188 752 = block752n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 752 block752n94 block846n94 block752n94eq block846n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block940n94 := eval% (catRows 11700 (row 13 30 30 P) 94 940)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block940n94eq : catRows 11700 (row 13 30 30 P) 94 940 = block940n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1034n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1034)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1034n94eq : catRows 11700 (row 13 30 30 P) 94 1034 = block1034n94 := by decide +kernel
def block940n188 := block940n94 + (block1034n94 <<< 1099800)
theorem block940n188eq : catRows 11700 (row 13 30 30 P) 188 940 = block940n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 940 block940n94 block1034n94 block940n94eq block1034n94eq
def block752n376 := block752n188 + (block940n188 <<< 2199600)
theorem block752n376eq : catRows 11700 (row 13 30 30 P) 376 752 = block752n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 752 block752n188 block940n188 block752n188eq block940n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1128n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1128)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1128n94eq : catRows 11700 (row 13 30 30 P) 94 1128 = block1128n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1222n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1222n94eq : catRows 11700 (row 13 30 30 P) 94 1222 = block1222n94 := by decide +kernel
def block1128n188 := block1128n94 + (block1222n94 <<< 1099800)
theorem block1128n188eq : catRows 11700 (row 13 30 30 P) 188 1128 = block1128n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 1128 block1128n94 block1222n94 block1128n94eq block1222n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1316n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1316)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1316n94eq : catRows 11700 (row 13 30 30 P) 94 1316 = block1316n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1410n95 := eval% (catRows 11700 (row 13 30 30 P) 95 1410)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1410n95eq : catRows 11700 (row 13 30 30 P) 95 1410 = block1410n95 := by decide +kernel
def block1316n189 := block1316n94 + (block1410n95 <<< 1099800)
theorem block1316n189eq : catRows 11700 (row 13 30 30 P) 189 1316 = block1316n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 1316 block1316n94 block1410n95 block1316n94eq block1410n95eq
def block1128n377 := block1128n188 + (block1316n189 <<< 2199600)
theorem block1128n377eq : catRows 11700 (row 13 30 30 P) 377 1128 = block1128n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 1128 block1128n188 block1316n189 block1128n188eq block1316n189eq
def block752n753 := block752n376 + (block1128n377 <<< 4399200)
theorem block752n753eq : catRows 11700 (row 13 30 30 P) 753 752 = block752n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 752 block752n376 block1128n377 block752n376eq block1128n377eq
def block0n1505 := block0n752 + (block752n753 <<< 8798400)
theorem block0n1505eq : catRows 11700 (row 13 30 30 P) 1505 0 = block0n1505 :=
  PivotSteps.join 11700 (row 13 30 30 P) 752 753 0 block0n752 block752n753 block0n752eq block752n753eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1505n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1505)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1505n94eq : catRows 11700 (row 13 30 30 P) 94 1505 = block1505n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1599n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1599)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1599n94eq : catRows 11700 (row 13 30 30 P) 94 1599 = block1599n94 := by decide +kernel
def block1505n188 := block1505n94 + (block1599n94 <<< 1099800)
theorem block1505n188eq : catRows 11700 (row 13 30 30 P) 188 1505 = block1505n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 1505 block1505n94 block1599n94 block1505n94eq block1599n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1693n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1693)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1693n94eq : catRows 11700 (row 13 30 30 P) 94 1693 = block1693n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1787n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1787)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1787n94eq : catRows 11700 (row 13 30 30 P) 94 1787 = block1787n94 := by decide +kernel
def block1693n188 := block1693n94 + (block1787n94 <<< 1099800)
theorem block1693n188eq : catRows 11700 (row 13 30 30 P) 188 1693 = block1693n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 1693 block1693n94 block1787n94 block1693n94eq block1787n94eq
def block1505n376 := block1505n188 + (block1693n188 <<< 2199600)
theorem block1505n376eq : catRows 11700 (row 13 30 30 P) 376 1505 = block1505n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 1505 block1505n188 block1693n188 block1505n188eq block1693n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1881n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1881)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1881n94eq : catRows 11700 (row 13 30 30 P) 94 1881 = block1881n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1975n94 := eval% (catRows 11700 (row 13 30 30 P) 94 1975)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1975n94eq : catRows 11700 (row 13 30 30 P) 94 1975 = block1975n94 := by decide +kernel
def block1881n188 := block1881n94 + (block1975n94 <<< 1099800)
theorem block1881n188eq : catRows 11700 (row 13 30 30 P) 188 1881 = block1881n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 1881 block1881n94 block1975n94 block1881n94eq block1975n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2069n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2069)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2069n94eq : catRows 11700 (row 13 30 30 P) 94 2069 = block2069n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2163n95 := eval% (catRows 11700 (row 13 30 30 P) 95 2163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2163n95eq : catRows 11700 (row 13 30 30 P) 95 2163 = block2163n95 := by decide +kernel
def block2069n189 := block2069n94 + (block2163n95 <<< 1099800)
theorem block2069n189eq : catRows 11700 (row 13 30 30 P) 189 2069 = block2069n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 2069 block2069n94 block2163n95 block2069n94eq block2163n95eq
def block1881n377 := block1881n188 + (block2069n189 <<< 2199600)
theorem block1881n377eq : catRows 11700 (row 13 30 30 P) 377 1881 = block1881n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 1881 block1881n188 block2069n189 block1881n188eq block2069n189eq
def block1505n753 := block1505n376 + (block1881n377 <<< 4399200)
theorem block1505n753eq : catRows 11700 (row 13 30 30 P) 753 1505 = block1505n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 1505 block1505n376 block1881n377 block1505n376eq block1881n377eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2258n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2258)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2258n94eq : catRows 11700 (row 13 30 30 P) 94 2258 = block2258n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2352n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2352)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2352n94eq : catRows 11700 (row 13 30 30 P) 94 2352 = block2352n94 := by decide +kernel
def block2258n188 := block2258n94 + (block2352n94 <<< 1099800)
theorem block2258n188eq : catRows 11700 (row 13 30 30 P) 188 2258 = block2258n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 2258 block2258n94 block2352n94 block2258n94eq block2352n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2446n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2446)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2446n94eq : catRows 11700 (row 13 30 30 P) 94 2446 = block2446n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2540n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2540)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2540n94eq : catRows 11700 (row 13 30 30 P) 94 2540 = block2540n94 := by decide +kernel
def block2446n188 := block2446n94 + (block2540n94 <<< 1099800)
theorem block2446n188eq : catRows 11700 (row 13 30 30 P) 188 2446 = block2446n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 2446 block2446n94 block2540n94 block2446n94eq block2540n94eq
def block2258n376 := block2258n188 + (block2446n188 <<< 2199600)
theorem block2258n376eq : catRows 11700 (row 13 30 30 P) 376 2258 = block2258n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 2258 block2258n188 block2446n188 block2258n188eq block2446n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2634n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2634n94eq : catRows 11700 (row 13 30 30 P) 94 2634 = block2634n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2728n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2728)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2728n94eq : catRows 11700 (row 13 30 30 P) 94 2728 = block2728n94 := by decide +kernel
def block2634n188 := block2634n94 + (block2728n94 <<< 1099800)
theorem block2634n188eq : catRows 11700 (row 13 30 30 P) 188 2634 = block2634n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 2634 block2634n94 block2728n94 block2634n94eq block2728n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2822n94 := eval% (catRows 11700 (row 13 30 30 P) 94 2822)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2822n94eq : catRows 11700 (row 13 30 30 P) 94 2822 = block2822n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2916n95 := eval% (catRows 11700 (row 13 30 30 P) 95 2916)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2916n95eq : catRows 11700 (row 13 30 30 P) 95 2916 = block2916n95 := by decide +kernel
def block2822n189 := block2822n94 + (block2916n95 <<< 1099800)
theorem block2822n189eq : catRows 11700 (row 13 30 30 P) 189 2822 = block2822n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 2822 block2822n94 block2916n95 block2822n94eq block2916n95eq
def block2634n377 := block2634n188 + (block2822n189 <<< 2199600)
theorem block2634n377eq : catRows 11700 (row 13 30 30 P) 377 2634 = block2634n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 2634 block2634n188 block2822n189 block2634n188eq block2822n189eq
def block2258n753 := block2258n376 + (block2634n377 <<< 4399200)
theorem block2258n753eq : catRows 11700 (row 13 30 30 P) 753 2258 = block2258n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 2258 block2258n376 block2634n377 block2258n376eq block2634n377eq
def block1505n1506 := block1505n753 + (block2258n753 <<< 8810100)
theorem block1505n1506eq : catRows 11700 (row 13 30 30 P) 1506 1505 = block1505n1506 :=
  PivotSteps.join 11700 (row 13 30 30 P) 753 753 1505 block1505n753 block2258n753 block1505n753eq block2258n753eq
def block0n3011 := block0n1505 + (block1505n1506 <<< 17608500)
theorem block0n3011eq : catRows 11700 (row 13 30 30 P) 3011 0 = block0n3011 :=
  PivotSteps.join 11700 (row 13 30 30 P) 1505 1506 0 block0n1505 block1505n1506 block0n1505eq block1505n1506eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3011n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3011)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3011n94eq : catRows 11700 (row 13 30 30 P) 94 3011 = block3011n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3105n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3105)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3105n94eq : catRows 11700 (row 13 30 30 P) 94 3105 = block3105n94 := by decide +kernel
def block3011n188 := block3011n94 + (block3105n94 <<< 1099800)
theorem block3011n188eq : catRows 11700 (row 13 30 30 P) 188 3011 = block3011n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 3011 block3011n94 block3105n94 block3011n94eq block3105n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3199n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3199)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3199n94eq : catRows 11700 (row 13 30 30 P) 94 3199 = block3199n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3293n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3293)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3293n94eq : catRows 11700 (row 13 30 30 P) 94 3293 = block3293n94 := by decide +kernel
def block3199n188 := block3199n94 + (block3293n94 <<< 1099800)
theorem block3199n188eq : catRows 11700 (row 13 30 30 P) 188 3199 = block3199n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 3199 block3199n94 block3293n94 block3199n94eq block3293n94eq
def block3011n376 := block3011n188 + (block3199n188 <<< 2199600)
theorem block3011n376eq : catRows 11700 (row 13 30 30 P) 376 3011 = block3011n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 3011 block3011n188 block3199n188 block3011n188eq block3199n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3387n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3387)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3387n94eq : catRows 11700 (row 13 30 30 P) 94 3387 = block3387n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3481n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3481n94eq : catRows 11700 (row 13 30 30 P) 94 3481 = block3481n94 := by decide +kernel
def block3387n188 := block3387n94 + (block3481n94 <<< 1099800)
theorem block3387n188eq : catRows 11700 (row 13 30 30 P) 188 3387 = block3387n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 3387 block3387n94 block3481n94 block3387n94eq block3481n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3575n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3575n94eq : catRows 11700 (row 13 30 30 P) 94 3575 = block3575n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3669n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3669)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3669n94eq : catRows 11700 (row 13 30 30 P) 94 3669 = block3669n94 := by decide +kernel
def block3575n188 := block3575n94 + (block3669n94 <<< 1099800)
theorem block3575n188eq : catRows 11700 (row 13 30 30 P) 188 3575 = block3575n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 3575 block3575n94 block3669n94 block3575n94eq block3669n94eq
def block3387n376 := block3387n188 + (block3575n188 <<< 2199600)
theorem block3387n376eq : catRows 11700 (row 13 30 30 P) 376 3387 = block3387n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 3387 block3387n188 block3575n188 block3387n188eq block3575n188eq
def block3011n752 := block3011n376 + (block3387n376 <<< 4399200)
theorem block3011n752eq : catRows 11700 (row 13 30 30 P) 752 3011 = block3011n752 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 376 3011 block3011n376 block3387n376 block3011n376eq block3387n376eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3763n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3763)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3763n94eq : catRows 11700 (row 13 30 30 P) 94 3763 = block3763n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3857n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3857)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3857n94eq : catRows 11700 (row 13 30 30 P) 94 3857 = block3857n94 := by decide +kernel
def block3763n188 := block3763n94 + (block3857n94 <<< 1099800)
theorem block3763n188eq : catRows 11700 (row 13 30 30 P) 188 3763 = block3763n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 3763 block3763n94 block3857n94 block3763n94eq block3857n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3951n94 := eval% (catRows 11700 (row 13 30 30 P) 94 3951)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3951n94eq : catRows 11700 (row 13 30 30 P) 94 3951 = block3951n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4045n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4045)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4045n94eq : catRows 11700 (row 13 30 30 P) 94 4045 = block4045n94 := by decide +kernel
def block3951n188 := block3951n94 + (block4045n94 <<< 1099800)
theorem block3951n188eq : catRows 11700 (row 13 30 30 P) 188 3951 = block3951n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 3951 block3951n94 block4045n94 block3951n94eq block4045n94eq
def block3763n376 := block3763n188 + (block3951n188 <<< 2199600)
theorem block3763n376eq : catRows 11700 (row 13 30 30 P) 376 3763 = block3763n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 3763 block3763n188 block3951n188 block3763n188eq block3951n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4139n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4139)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4139n94eq : catRows 11700 (row 13 30 30 P) 94 4139 = block4139n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4233n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4233n94eq : catRows 11700 (row 13 30 30 P) 94 4233 = block4233n94 := by decide +kernel
def block4139n188 := block4139n94 + (block4233n94 <<< 1099800)
theorem block4139n188eq : catRows 11700 (row 13 30 30 P) 188 4139 = block4139n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 4139 block4139n94 block4233n94 block4139n94eq block4233n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4327n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4327n94eq : catRows 11700 (row 13 30 30 P) 94 4327 = block4327n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4421n95 := eval% (catRows 11700 (row 13 30 30 P) 95 4421)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4421n95eq : catRows 11700 (row 13 30 30 P) 95 4421 = block4421n95 := by decide +kernel
def block4327n189 := block4327n94 + (block4421n95 <<< 1099800)
theorem block4327n189eq : catRows 11700 (row 13 30 30 P) 189 4327 = block4327n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 4327 block4327n94 block4421n95 block4327n94eq block4421n95eq
def block4139n377 := block4139n188 + (block4327n189 <<< 2199600)
theorem block4139n377eq : catRows 11700 (row 13 30 30 P) 377 4139 = block4139n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 4139 block4139n188 block4327n189 block4139n188eq block4327n189eq
def block3763n753 := block3763n376 + (block4139n377 <<< 4399200)
theorem block3763n753eq : catRows 11700 (row 13 30 30 P) 753 3763 = block3763n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 3763 block3763n376 block4139n377 block3763n376eq block4139n377eq
def block3011n1505 := block3011n752 + (block3763n753 <<< 8798400)
theorem block3011n1505eq : catRows 11700 (row 13 30 30 P) 1505 3011 = block3011n1505 :=
  PivotSteps.join 11700 (row 13 30 30 P) 752 753 3011 block3011n752 block3763n753 block3011n752eq block3763n753eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4516n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4516)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4516n94eq : catRows 11700 (row 13 30 30 P) 94 4516 = block4516n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4610n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4610)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4610n94eq : catRows 11700 (row 13 30 30 P) 94 4610 = block4610n94 := by decide +kernel
def block4516n188 := block4516n94 + (block4610n94 <<< 1099800)
theorem block4516n188eq : catRows 11700 (row 13 30 30 P) 188 4516 = block4516n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 4516 block4516n94 block4610n94 block4516n94eq block4610n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4704n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4704)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4704n94eq : catRows 11700 (row 13 30 30 P) 94 4704 = block4704n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4798n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4798)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4798n94eq : catRows 11700 (row 13 30 30 P) 94 4798 = block4798n94 := by decide +kernel
def block4704n188 := block4704n94 + (block4798n94 <<< 1099800)
theorem block4704n188eq : catRows 11700 (row 13 30 30 P) 188 4704 = block4704n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 4704 block4704n94 block4798n94 block4704n94eq block4798n94eq
def block4516n376 := block4516n188 + (block4704n188 <<< 2199600)
theorem block4516n376eq : catRows 11700 (row 13 30 30 P) 376 4516 = block4516n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 4516 block4516n188 block4704n188 block4516n188eq block4704n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4892n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4892)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4892n94eq : catRows 11700 (row 13 30 30 P) 94 4892 = block4892n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4986n94 := eval% (catRows 11700 (row 13 30 30 P) 94 4986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4986n94eq : catRows 11700 (row 13 30 30 P) 94 4986 = block4986n94 := by decide +kernel
def block4892n188 := block4892n94 + (block4986n94 <<< 1099800)
theorem block4892n188eq : catRows 11700 (row 13 30 30 P) 188 4892 = block4892n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 4892 block4892n94 block4986n94 block4892n94eq block4986n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5080n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5080)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5080n94eq : catRows 11700 (row 13 30 30 P) 94 5080 = block5080n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5174n95 := eval% (catRows 11700 (row 13 30 30 P) 95 5174)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5174n95eq : catRows 11700 (row 13 30 30 P) 95 5174 = block5174n95 := by decide +kernel
def block5080n189 := block5080n94 + (block5174n95 <<< 1099800)
theorem block5080n189eq : catRows 11700 (row 13 30 30 P) 189 5080 = block5080n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 5080 block5080n94 block5174n95 block5080n94eq block5174n95eq
def block4892n377 := block4892n188 + (block5080n189 <<< 2199600)
theorem block4892n377eq : catRows 11700 (row 13 30 30 P) 377 4892 = block4892n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 4892 block4892n188 block5080n189 block4892n188eq block5080n189eq
def block4516n753 := block4516n376 + (block4892n377 <<< 4399200)
theorem block4516n753eq : catRows 11700 (row 13 30 30 P) 753 4516 = block4516n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 4516 block4516n376 block4892n377 block4516n376eq block4892n377eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5269n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5269)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5269n94eq : catRows 11700 (row 13 30 30 P) 94 5269 = block5269n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5363n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5363)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5363n94eq : catRows 11700 (row 13 30 30 P) 94 5363 = block5363n94 := by decide +kernel
def block5269n188 := block5269n94 + (block5363n94 <<< 1099800)
theorem block5269n188eq : catRows 11700 (row 13 30 30 P) 188 5269 = block5269n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 5269 block5269n94 block5363n94 block5269n94eq block5363n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5457n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5457)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5457n94eq : catRows 11700 (row 13 30 30 P) 94 5457 = block5457n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5551n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5551)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5551n94eq : catRows 11700 (row 13 30 30 P) 94 5551 = block5551n94 := by decide +kernel
def block5457n188 := block5457n94 + (block5551n94 <<< 1099800)
theorem block5457n188eq : catRows 11700 (row 13 30 30 P) 188 5457 = block5457n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 5457 block5457n94 block5551n94 block5457n94eq block5551n94eq
def block5269n376 := block5269n188 + (block5457n188 <<< 2199600)
theorem block5269n376eq : catRows 11700 (row 13 30 30 P) 376 5269 = block5269n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 5269 block5269n188 block5457n188 block5269n188eq block5457n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5645n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5645)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5645n94eq : catRows 11700 (row 13 30 30 P) 94 5645 = block5645n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5739n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5739n94eq : catRows 11700 (row 13 30 30 P) 94 5739 = block5739n94 := by decide +kernel
def block5645n188 := block5645n94 + (block5739n94 <<< 1099800)
theorem block5645n188eq : catRows 11700 (row 13 30 30 P) 188 5645 = block5645n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 5645 block5645n94 block5739n94 block5645n94eq block5739n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5833n94 := eval% (catRows 11700 (row 13 30 30 P) 94 5833)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5833n94eq : catRows 11700 (row 13 30 30 P) 94 5833 = block5833n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5927n95 := eval% (catRows 11700 (row 13 30 30 P) 95 5927)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5927n95eq : catRows 11700 (row 13 30 30 P) 95 5927 = block5927n95 := by decide +kernel
def block5833n189 := block5833n94 + (block5927n95 <<< 1099800)
theorem block5833n189eq : catRows 11700 (row 13 30 30 P) 189 5833 = block5833n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 5833 block5833n94 block5927n95 block5833n94eq block5927n95eq
def block5645n377 := block5645n188 + (block5833n189 <<< 2199600)
theorem block5645n377eq : catRows 11700 (row 13 30 30 P) 377 5645 = block5645n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 5645 block5645n188 block5833n189 block5645n188eq block5833n189eq
def block5269n753 := block5269n376 + (block5645n377 <<< 4399200)
theorem block5269n753eq : catRows 11700 (row 13 30 30 P) 753 5269 = block5269n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 5269 block5269n376 block5645n377 block5269n376eq block5645n377eq
def block4516n1506 := block4516n753 + (block5269n753 <<< 8810100)
theorem block4516n1506eq : catRows 11700 (row 13 30 30 P) 1506 4516 = block4516n1506 :=
  PivotSteps.join 11700 (row 13 30 30 P) 753 753 4516 block4516n753 block5269n753 block4516n753eq block5269n753eq
def block3011n3011 := block3011n1505 + (block4516n1506 <<< 17608500)
theorem block3011n3011eq : catRows 11700 (row 13 30 30 P) 3011 3011 = block3011n3011 :=
  PivotSteps.join 11700 (row 13 30 30 P) 1505 1506 3011 block3011n1505 block4516n1506 block3011n1505eq block4516n1506eq
def block0n6022 := block0n3011 + (block3011n3011 <<< 35228700)
theorem block0n6022eq : catRows 11700 (row 13 30 30 P) 6022 0 = block0n6022 :=
  PivotSteps.join 11700 (row 13 30 30 P) 3011 3011 0 block0n3011 block3011n3011 block0n3011eq block3011n3011eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6022n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6022)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6022n94eq : catRows 11700 (row 13 30 30 P) 94 6022 = block6022n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6116n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6116)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6116n94eq : catRows 11700 (row 13 30 30 P) 94 6116 = block6116n94 := by decide +kernel
def block6022n188 := block6022n94 + (block6116n94 <<< 1099800)
theorem block6022n188eq : catRows 11700 (row 13 30 30 P) 188 6022 = block6022n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 6022 block6022n94 block6116n94 block6022n94eq block6116n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6210n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6210)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6210n94eq : catRows 11700 (row 13 30 30 P) 94 6210 = block6210n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6304n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6304)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6304n94eq : catRows 11700 (row 13 30 30 P) 94 6304 = block6304n94 := by decide +kernel
def block6210n188 := block6210n94 + (block6304n94 <<< 1099800)
theorem block6210n188eq : catRows 11700 (row 13 30 30 P) 188 6210 = block6210n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 6210 block6210n94 block6304n94 block6210n94eq block6304n94eq
def block6022n376 := block6022n188 + (block6210n188 <<< 2199600)
theorem block6022n376eq : catRows 11700 (row 13 30 30 P) 376 6022 = block6022n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 6022 block6022n188 block6210n188 block6022n188eq block6210n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6398n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6398n94eq : catRows 11700 (row 13 30 30 P) 94 6398 = block6398n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6492n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6492n94eq : catRows 11700 (row 13 30 30 P) 94 6492 = block6492n94 := by decide +kernel
def block6398n188 := block6398n94 + (block6492n94 <<< 1099800)
theorem block6398n188eq : catRows 11700 (row 13 30 30 P) 188 6398 = block6398n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 6398 block6398n94 block6492n94 block6398n94eq block6492n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6586n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6586)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6586n94eq : catRows 11700 (row 13 30 30 P) 94 6586 = block6586n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6680n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6680)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6680n94eq : catRows 11700 (row 13 30 30 P) 94 6680 = block6680n94 := by decide +kernel
def block6586n188 := block6586n94 + (block6680n94 <<< 1099800)
theorem block6586n188eq : catRows 11700 (row 13 30 30 P) 188 6586 = block6586n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 6586 block6586n94 block6680n94 block6586n94eq block6680n94eq
def block6398n376 := block6398n188 + (block6586n188 <<< 2199600)
theorem block6398n376eq : catRows 11700 (row 13 30 30 P) 376 6398 = block6398n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 6398 block6398n188 block6586n188 block6398n188eq block6586n188eq
def block6022n752 := block6022n376 + (block6398n376 <<< 4399200)
theorem block6022n752eq : catRows 11700 (row 13 30 30 P) 752 6022 = block6022n752 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 376 6022 block6022n376 block6398n376 block6022n376eq block6398n376eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6774n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6774)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6774n94eq : catRows 11700 (row 13 30 30 P) 94 6774 = block6774n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6868n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6868)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6868n94eq : catRows 11700 (row 13 30 30 P) 94 6868 = block6868n94 := by decide +kernel
def block6774n188 := block6774n94 + (block6868n94 <<< 1099800)
theorem block6774n188eq : catRows 11700 (row 13 30 30 P) 188 6774 = block6774n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 6774 block6774n94 block6868n94 block6774n94eq block6868n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6962n94 := eval% (catRows 11700 (row 13 30 30 P) 94 6962)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6962n94eq : catRows 11700 (row 13 30 30 P) 94 6962 = block6962n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7056n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7056)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7056n94eq : catRows 11700 (row 13 30 30 P) 94 7056 = block7056n94 := by decide +kernel
def block6962n188 := block6962n94 + (block7056n94 <<< 1099800)
theorem block6962n188eq : catRows 11700 (row 13 30 30 P) 188 6962 = block6962n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 6962 block6962n94 block7056n94 block6962n94eq block7056n94eq
def block6774n376 := block6774n188 + (block6962n188 <<< 2199600)
theorem block6774n376eq : catRows 11700 (row 13 30 30 P) 376 6774 = block6774n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 6774 block6774n188 block6962n188 block6774n188eq block6962n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7150n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7150n94eq : catRows 11700 (row 13 30 30 P) 94 7150 = block7150n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7244n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7244n94eq : catRows 11700 (row 13 30 30 P) 94 7244 = block7244n94 := by decide +kernel
def block7150n188 := block7150n94 + (block7244n94 <<< 1099800)
theorem block7150n188eq : catRows 11700 (row 13 30 30 P) 188 7150 = block7150n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 7150 block7150n94 block7244n94 block7150n94eq block7244n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7338n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7338)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7338n94eq : catRows 11700 (row 13 30 30 P) 94 7338 = block7338n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7432n95 := eval% (catRows 11700 (row 13 30 30 P) 95 7432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7432n95eq : catRows 11700 (row 13 30 30 P) 95 7432 = block7432n95 := by decide +kernel
def block7338n189 := block7338n94 + (block7432n95 <<< 1099800)
theorem block7338n189eq : catRows 11700 (row 13 30 30 P) 189 7338 = block7338n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 7338 block7338n94 block7432n95 block7338n94eq block7432n95eq
def block7150n377 := block7150n188 + (block7338n189 <<< 2199600)
theorem block7150n377eq : catRows 11700 (row 13 30 30 P) 377 7150 = block7150n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 7150 block7150n188 block7338n189 block7150n188eq block7338n189eq
def block6774n753 := block6774n376 + (block7150n377 <<< 4399200)
theorem block6774n753eq : catRows 11700 (row 13 30 30 P) 753 6774 = block6774n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 6774 block6774n376 block7150n377 block6774n376eq block7150n377eq
def block6022n1505 := block6022n752 + (block6774n753 <<< 8798400)
theorem block6022n1505eq : catRows 11700 (row 13 30 30 P) 1505 6022 = block6022n1505 :=
  PivotSteps.join 11700 (row 13 30 30 P) 752 753 6022 block6022n752 block6774n753 block6022n752eq block6774n753eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7527n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7527)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7527n94eq : catRows 11700 (row 13 30 30 P) 94 7527 = block7527n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7621n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7621)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7621n94eq : catRows 11700 (row 13 30 30 P) 94 7621 = block7621n94 := by decide +kernel
def block7527n188 := block7527n94 + (block7621n94 <<< 1099800)
theorem block7527n188eq : catRows 11700 (row 13 30 30 P) 188 7527 = block7527n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 7527 block7527n94 block7621n94 block7527n94eq block7621n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7715n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7715)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7715n94eq : catRows 11700 (row 13 30 30 P) 94 7715 = block7715n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7809n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7809)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7809n94eq : catRows 11700 (row 13 30 30 P) 94 7809 = block7809n94 := by decide +kernel
def block7715n188 := block7715n94 + (block7809n94 <<< 1099800)
theorem block7715n188eq : catRows 11700 (row 13 30 30 P) 188 7715 = block7715n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 7715 block7715n94 block7809n94 block7715n94eq block7809n94eq
def block7527n376 := block7527n188 + (block7715n188 <<< 2199600)
theorem block7527n376eq : catRows 11700 (row 13 30 30 P) 376 7527 = block7527n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 7527 block7527n188 block7715n188 block7527n188eq block7715n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7903n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7903)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7903n94eq : catRows 11700 (row 13 30 30 P) 94 7903 = block7903n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7997n94 := eval% (catRows 11700 (row 13 30 30 P) 94 7997)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7997n94eq : catRows 11700 (row 13 30 30 P) 94 7997 = block7997n94 := by decide +kernel
def block7903n188 := block7903n94 + (block7997n94 <<< 1099800)
theorem block7903n188eq : catRows 11700 (row 13 30 30 P) 188 7903 = block7903n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 7903 block7903n94 block7997n94 block7903n94eq block7997n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8091n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8091)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8091n94eq : catRows 11700 (row 13 30 30 P) 94 8091 = block8091n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8185n95 := eval% (catRows 11700 (row 13 30 30 P) 95 8185)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8185n95eq : catRows 11700 (row 13 30 30 P) 95 8185 = block8185n95 := by decide +kernel
def block8091n189 := block8091n94 + (block8185n95 <<< 1099800)
theorem block8091n189eq : catRows 11700 (row 13 30 30 P) 189 8091 = block8091n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 8091 block8091n94 block8185n95 block8091n94eq block8185n95eq
def block7903n377 := block7903n188 + (block8091n189 <<< 2199600)
theorem block7903n377eq : catRows 11700 (row 13 30 30 P) 377 7903 = block7903n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 7903 block7903n188 block8091n189 block7903n188eq block8091n189eq
def block7527n753 := block7527n376 + (block7903n377 <<< 4399200)
theorem block7527n753eq : catRows 11700 (row 13 30 30 P) 753 7527 = block7527n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 7527 block7527n376 block7903n377 block7527n376eq block7903n377eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8280n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8280)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8280n94eq : catRows 11700 (row 13 30 30 P) 94 8280 = block8280n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8374n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8374)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8374n94eq : catRows 11700 (row 13 30 30 P) 94 8374 = block8374n94 := by decide +kernel
def block8280n188 := block8280n94 + (block8374n94 <<< 1099800)
theorem block8280n188eq : catRows 11700 (row 13 30 30 P) 188 8280 = block8280n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 8280 block8280n94 block8374n94 block8280n94eq block8374n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8468n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8468)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8468n94eq : catRows 11700 (row 13 30 30 P) 94 8468 = block8468n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8562n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8562)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8562n94eq : catRows 11700 (row 13 30 30 P) 94 8562 = block8562n94 := by decide +kernel
def block8468n188 := block8468n94 + (block8562n94 <<< 1099800)
theorem block8468n188eq : catRows 11700 (row 13 30 30 P) 188 8468 = block8468n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 8468 block8468n94 block8562n94 block8468n94eq block8562n94eq
def block8280n376 := block8280n188 + (block8468n188 <<< 2199600)
theorem block8280n376eq : catRows 11700 (row 13 30 30 P) 376 8280 = block8280n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 8280 block8280n188 block8468n188 block8280n188eq block8468n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8656n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8656)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8656n94eq : catRows 11700 (row 13 30 30 P) 94 8656 = block8656n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8750n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8750)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8750n94eq : catRows 11700 (row 13 30 30 P) 94 8750 = block8750n94 := by decide +kernel
def block8656n188 := block8656n94 + (block8750n94 <<< 1099800)
theorem block8656n188eq : catRows 11700 (row 13 30 30 P) 188 8656 = block8656n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 8656 block8656n94 block8750n94 block8656n94eq block8750n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8844n94 := eval% (catRows 11700 (row 13 30 30 P) 94 8844)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8844n94eq : catRows 11700 (row 13 30 30 P) 94 8844 = block8844n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8938n95 := eval% (catRows 11700 (row 13 30 30 P) 95 8938)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8938n95eq : catRows 11700 (row 13 30 30 P) 95 8938 = block8938n95 := by decide +kernel
def block8844n189 := block8844n94 + (block8938n95 <<< 1099800)
theorem block8844n189eq : catRows 11700 (row 13 30 30 P) 189 8844 = block8844n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 8844 block8844n94 block8938n95 block8844n94eq block8938n95eq
def block8656n377 := block8656n188 + (block8844n189 <<< 2199600)
theorem block8656n377eq : catRows 11700 (row 13 30 30 P) 377 8656 = block8656n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 8656 block8656n188 block8844n189 block8656n188eq block8844n189eq
def block8280n753 := block8280n376 + (block8656n377 <<< 4399200)
theorem block8280n753eq : catRows 11700 (row 13 30 30 P) 753 8280 = block8280n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 8280 block8280n376 block8656n377 block8280n376eq block8656n377eq
def block7527n1506 := block7527n753 + (block8280n753 <<< 8810100)
theorem block7527n1506eq : catRows 11700 (row 13 30 30 P) 1506 7527 = block7527n1506 :=
  PivotSteps.join 11700 (row 13 30 30 P) 753 753 7527 block7527n753 block8280n753 block7527n753eq block8280n753eq
def block6022n3011 := block6022n1505 + (block7527n1506 <<< 17608500)
theorem block6022n3011eq : catRows 11700 (row 13 30 30 P) 3011 6022 = block6022n3011 :=
  PivotSteps.join 11700 (row 13 30 30 P) 1505 1506 6022 block6022n1505 block7527n1506 block6022n1505eq block7527n1506eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9033n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9033)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9033n94eq : catRows 11700 (row 13 30 30 P) 94 9033 = block9033n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9127n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9127)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9127n94eq : catRows 11700 (row 13 30 30 P) 94 9127 = block9127n94 := by decide +kernel
def block9033n188 := block9033n94 + (block9127n94 <<< 1099800)
theorem block9033n188eq : catRows 11700 (row 13 30 30 P) 188 9033 = block9033n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 9033 block9033n94 block9127n94 block9033n94eq block9127n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9221n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9221)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9221n94eq : catRows 11700 (row 13 30 30 P) 94 9221 = block9221n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9315n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9315)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9315n94eq : catRows 11700 (row 13 30 30 P) 94 9315 = block9315n94 := by decide +kernel
def block9221n188 := block9221n94 + (block9315n94 <<< 1099800)
theorem block9221n188eq : catRows 11700 (row 13 30 30 P) 188 9221 = block9221n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 9221 block9221n94 block9315n94 block9221n94eq block9315n94eq
def block9033n376 := block9033n188 + (block9221n188 <<< 2199600)
theorem block9033n376eq : catRows 11700 (row 13 30 30 P) 376 9033 = block9033n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 9033 block9033n188 block9221n188 block9033n188eq block9221n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9409n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9409)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9409n94eq : catRows 11700 (row 13 30 30 P) 94 9409 = block9409n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9503n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9503)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9503n94eq : catRows 11700 (row 13 30 30 P) 94 9503 = block9503n94 := by decide +kernel
def block9409n188 := block9409n94 + (block9503n94 <<< 1099800)
theorem block9409n188eq : catRows 11700 (row 13 30 30 P) 188 9409 = block9409n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 9409 block9409n94 block9503n94 block9409n94eq block9503n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9597n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9597n94eq : catRows 11700 (row 13 30 30 P) 94 9597 = block9597n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9691n95 := eval% (catRows 11700 (row 13 30 30 P) 95 9691)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9691n95eq : catRows 11700 (row 13 30 30 P) 95 9691 = block9691n95 := by decide +kernel
def block9597n189 := block9597n94 + (block9691n95 <<< 1099800)
theorem block9597n189eq : catRows 11700 (row 13 30 30 P) 189 9597 = block9597n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 9597 block9597n94 block9691n95 block9597n94eq block9691n95eq
def block9409n377 := block9409n188 + (block9597n189 <<< 2199600)
theorem block9409n377eq : catRows 11700 (row 13 30 30 P) 377 9409 = block9409n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 9409 block9409n188 block9597n189 block9409n188eq block9597n189eq
def block9033n753 := block9033n376 + (block9409n377 <<< 4399200)
theorem block9033n753eq : catRows 11700 (row 13 30 30 P) 753 9033 = block9033n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 9033 block9033n376 block9409n377 block9033n376eq block9409n377eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9786n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9786)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9786n94eq : catRows 11700 (row 13 30 30 P) 94 9786 = block9786n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9880n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9880)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9880n94eq : catRows 11700 (row 13 30 30 P) 94 9880 = block9880n94 := by decide +kernel
def block9786n188 := block9786n94 + (block9880n94 <<< 1099800)
theorem block9786n188eq : catRows 11700 (row 13 30 30 P) 188 9786 = block9786n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 9786 block9786n94 block9880n94 block9786n94eq block9880n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9974n94 := eval% (catRows 11700 (row 13 30 30 P) 94 9974)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9974n94eq : catRows 11700 (row 13 30 30 P) 94 9974 = block9974n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10068n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10068n94eq : catRows 11700 (row 13 30 30 P) 94 10068 = block10068n94 := by decide +kernel
def block9974n188 := block9974n94 + (block10068n94 <<< 1099800)
theorem block9974n188eq : catRows 11700 (row 13 30 30 P) 188 9974 = block9974n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 9974 block9974n94 block10068n94 block9974n94eq block10068n94eq
def block9786n376 := block9786n188 + (block9974n188 <<< 2199600)
theorem block9786n376eq : catRows 11700 (row 13 30 30 P) 376 9786 = block9786n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 9786 block9786n188 block9974n188 block9786n188eq block9974n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10162n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10162n94eq : catRows 11700 (row 13 30 30 P) 94 10162 = block10162n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10256n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10256n94eq : catRows 11700 (row 13 30 30 P) 94 10256 = block10256n94 := by decide +kernel
def block10162n188 := block10162n94 + (block10256n94 <<< 1099800)
theorem block10162n188eq : catRows 11700 (row 13 30 30 P) 188 10162 = block10162n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 10162 block10162n94 block10256n94 block10162n94eq block10256n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10350n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10350)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10350n94eq : catRows 11700 (row 13 30 30 P) 94 10350 = block10350n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10444n95 := eval% (catRows 11700 (row 13 30 30 P) 95 10444)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10444n95eq : catRows 11700 (row 13 30 30 P) 95 10444 = block10444n95 := by decide +kernel
def block10350n189 := block10350n94 + (block10444n95 <<< 1099800)
theorem block10350n189eq : catRows 11700 (row 13 30 30 P) 189 10350 = block10350n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 10350 block10350n94 block10444n95 block10350n94eq block10444n95eq
def block10162n377 := block10162n188 + (block10350n189 <<< 2199600)
theorem block10162n377eq : catRows 11700 (row 13 30 30 P) 377 10162 = block10162n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 10162 block10162n188 block10350n189 block10162n188eq block10350n189eq
def block9786n753 := block9786n376 + (block10162n377 <<< 4399200)
theorem block9786n753eq : catRows 11700 (row 13 30 30 P) 753 9786 = block9786n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 9786 block9786n376 block10162n377 block9786n376eq block10162n377eq
def block9033n1506 := block9033n753 + (block9786n753 <<< 8810100)
theorem block9033n1506eq : catRows 11700 (row 13 30 30 P) 1506 9033 = block9033n1506 :=
  PivotSteps.join 11700 (row 13 30 30 P) 753 753 9033 block9033n753 block9786n753 block9033n753eq block9786n753eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10539n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10539)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10539n94eq : catRows 11700 (row 13 30 30 P) 94 10539 = block10539n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10633n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10633)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10633n94eq : catRows 11700 (row 13 30 30 P) 94 10633 = block10633n94 := by decide +kernel
def block10539n188 := block10539n94 + (block10633n94 <<< 1099800)
theorem block10539n188eq : catRows 11700 (row 13 30 30 P) 188 10539 = block10539n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 10539 block10539n94 block10633n94 block10539n94eq block10633n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10727n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10727)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10727n94eq : catRows 11700 (row 13 30 30 P) 94 10727 = block10727n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10821n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10821n94eq : catRows 11700 (row 13 30 30 P) 94 10821 = block10821n94 := by decide +kernel
def block10727n188 := block10727n94 + (block10821n94 <<< 1099800)
theorem block10727n188eq : catRows 11700 (row 13 30 30 P) 188 10727 = block10727n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 10727 block10727n94 block10821n94 block10727n94eq block10821n94eq
def block10539n376 := block10539n188 + (block10727n188 <<< 2199600)
theorem block10539n376eq : catRows 11700 (row 13 30 30 P) 376 10539 = block10539n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 10539 block10539n188 block10727n188 block10539n188eq block10727n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10915n94 := eval% (catRows 11700 (row 13 30 30 P) 94 10915)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10915n94eq : catRows 11700 (row 13 30 30 P) 94 10915 = block10915n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11009n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11009)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11009n94eq : catRows 11700 (row 13 30 30 P) 94 11009 = block11009n94 := by decide +kernel
def block10915n188 := block10915n94 + (block11009n94 <<< 1099800)
theorem block10915n188eq : catRows 11700 (row 13 30 30 P) 188 10915 = block10915n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 10915 block10915n94 block11009n94 block10915n94eq block11009n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11103n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11103n94eq : catRows 11700 (row 13 30 30 P) 94 11103 = block11103n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11197n95 := eval% (catRows 11700 (row 13 30 30 P) 95 11197)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11197n95eq : catRows 11700 (row 13 30 30 P) 95 11197 = block11197n95 := by decide +kernel
def block11103n189 := block11103n94 + (block11197n95 <<< 1099800)
theorem block11103n189eq : catRows 11700 (row 13 30 30 P) 189 11103 = block11103n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 11103 block11103n94 block11197n95 block11103n94eq block11197n95eq
def block10915n377 := block10915n188 + (block11103n189 <<< 2199600)
theorem block10915n377eq : catRows 11700 (row 13 30 30 P) 377 10915 = block10915n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 10915 block10915n188 block11103n189 block10915n188eq block11103n189eq
def block10539n753 := block10539n376 + (block10915n377 <<< 4399200)
theorem block10539n753eq : catRows 11700 (row 13 30 30 P) 753 10539 = block10539n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 10539 block10539n376 block10915n377 block10539n376eq block10915n377eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11292n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11292n94eq : catRows 11700 (row 13 30 30 P) 94 11292 = block11292n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11386n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11386)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11386n94eq : catRows 11700 (row 13 30 30 P) 94 11386 = block11386n94 := by decide +kernel
def block11292n188 := block11292n94 + (block11386n94 <<< 1099800)
theorem block11292n188eq : catRows 11700 (row 13 30 30 P) 188 11292 = block11292n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 11292 block11292n94 block11386n94 block11292n94eq block11386n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11480n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11480)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11480n94eq : catRows 11700 (row 13 30 30 P) 94 11480 = block11480n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11574n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11574)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11574n94eq : catRows 11700 (row 13 30 30 P) 94 11574 = block11574n94 := by decide +kernel
def block11480n188 := block11480n94 + (block11574n94 <<< 1099800)
theorem block11480n188eq : catRows 11700 (row 13 30 30 P) 188 11480 = block11480n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 11480 block11480n94 block11574n94 block11480n94eq block11574n94eq
def block11292n376 := block11292n188 + (block11480n188 <<< 2199600)
theorem block11292n376eq : catRows 11700 (row 13 30 30 P) 376 11292 = block11292n376 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 188 11292 block11292n188 block11480n188 block11292n188eq block11480n188eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11668n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11668n94eq : catRows 11700 (row 13 30 30 P) 94 11668 = block11668n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11762n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11762)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11762n94eq : catRows 11700 (row 13 30 30 P) 94 11762 = block11762n94 := by decide +kernel
def block11668n188 := block11668n94 + (block11762n94 <<< 1099800)
theorem block11668n188eq : catRows 11700 (row 13 30 30 P) 188 11668 = block11668n188 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 94 11668 block11668n94 block11762n94 block11668n94eq block11762n94eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11856n94 := eval% (catRows 11700 (row 13 30 30 P) 94 11856)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11856n94eq : catRows 11700 (row 13 30 30 P) 94 11856 = block11856n94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11950n95 := eval% (catRows 11700 (row 13 30 30 P) 95 11950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11950n95eq : catRows 11700 (row 13 30 30 P) 95 11950 = block11950n95 := by decide +kernel
def block11856n189 := block11856n94 + (block11950n95 <<< 1099800)
theorem block11856n189eq : catRows 11700 (row 13 30 30 P) 189 11856 = block11856n189 :=
  PivotSteps.join 11700 (row 13 30 30 P) 94 95 11856 block11856n94 block11950n95 block11856n94eq block11950n95eq
def block11668n377 := block11668n188 + (block11856n189 <<< 2199600)
theorem block11668n377eq : catRows 11700 (row 13 30 30 P) 377 11668 = block11668n377 :=
  PivotSteps.join 11700 (row 13 30 30 P) 188 189 11668 block11668n188 block11856n189 block11668n188eq block11856n189eq
def block11292n753 := block11292n376 + (block11668n377 <<< 4399200)
theorem block11292n753eq : catRows 11700 (row 13 30 30 P) 753 11292 = block11292n753 :=
  PivotSteps.join 11700 (row 13 30 30 P) 376 377 11292 block11292n376 block11668n377 block11292n376eq block11668n377eq
def block10539n1506 := block10539n753 + (block11292n753 <<< 8810100)
theorem block10539n1506eq : catRows 11700 (row 13 30 30 P) 1506 10539 = block10539n1506 :=
  PivotSteps.join 11700 (row 13 30 30 P) 753 753 10539 block10539n753 block11292n753 block10539n753eq block11292n753eq
def block9033n3012 := block9033n1506 + (block10539n1506 <<< 17620200)
theorem block9033n3012eq : catRows 11700 (row 13 30 30 P) 3012 9033 = block9033n3012 :=
  PivotSteps.join 11700 (row 13 30 30 P) 1506 1506 9033 block9033n1506 block10539n1506 block9033n1506eq block10539n1506eq
def block6022n6023 := block6022n3011 + (block9033n3012 <<< 35228700)
theorem block6022n6023eq : catRows 11700 (row 13 30 30 P) 6023 6022 = block6022n6023 :=
  PivotSteps.join 11700 (row 13 30 30 P) 3011 3012 6022 block6022n3011 block9033n3012 block6022n3011eq block9033n3012eq
def block0n12045 := block0n6022 + (block6022n6023 <<< 70457400)
theorem block0n12045eq : catRows 11700 (row 13 30 30 P) 12045 0 = block0n12045 :=
  PivotSteps.join 11700 (row 13 30 30 P) 6022 6023 0 block0n6022 block6022n6023 block0n6022eq block6022n6023eq
def initialWord := block0n12045
theorem initialEq : catRows 11700 (row 13 30 30 P) 12045 0 = initialWord := block0n12045eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 11700 mask 16 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 11700 mask 16 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 11700 mask 16 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 11700 mask 16 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 11700 mask 16 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 11700 mask 16 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 11700 mask 16 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 11700 mask 16 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 11700 mask 16 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 11700 mask 16 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 11700 mask 16 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 11700 mask 16 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 11700 mask 16 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 11700 mask 16 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 11700 mask 16 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 11700 mask 16 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 11700 mask 16 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 11700 mask 16 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 11700 mask 16 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 11700 mask 16 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 11700 mask 16 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 11700 mask 16 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 11700 mask 16 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 11700 mask 16 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 11700 mask 16 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 11700 mask 16 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 11700 mask 16 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 11700 mask 16 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 11700 mask 16 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 11700 mask 16 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 11700 mask 16 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 11700 mask 16 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 11700 mask 16 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 11700 mask 16 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 11700 mask 16 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 11700 mask 16 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 11700 mask 16 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 11700 mask 16 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 11700 mask 16 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 11700 mask 16 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 11700 mask 16 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 11700 mask 16 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 11700 mask 17 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 11700 mask 17 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 11700 mask 17 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 11700 mask 17 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 11700 mask 17 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 11700 mask 17 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 11700 mask 17 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 11700 mask 17 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 11700 mask 17 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 11700 mask 17 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 11700 mask 17 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 11700 mask 17 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 11700 mask 17 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 11700 mask 17 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 11700 mask 17 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 11700 mask 17 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 11700 mask 17 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 11700 mask 17 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 11700 mask 17 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 11700 mask 17 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 11700 mask 17 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 11700 mask 17 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 11700 mask 17 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 11700 mask 17 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 11700 mask 17 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 11700 mask 17 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 11700 mask 17 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 11700 mask 17 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 11700 mask 17 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 11700 mask 17 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 11700 mask 17 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 11700 mask 17 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 11700 mask 17 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 11700 mask 17 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 11700 mask 17 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 11700 mask 17 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 11700 mask 17 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 11700 mask 17 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 11700 mask 17 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 11700 mask 17 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 11700 mask 17 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 11700 mask 17 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 11700 mask 17 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 11700 mask 17 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 11700 mask 17 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 11700 mask 17 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 11700 mask 17 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 11700 mask 17 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 11700 mask 17 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 11700 mask 17 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 11700 mask 17 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 11700 mask 17 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 11700 mask 17 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 11700 mask 17 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 11700 mask 17 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 11700 mask 17 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 11700 mask 17 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 11700 mask 17 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 11700 mask 17 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 11700 mask 17 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 11700 mask 17 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 11700 mask 17 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 11700 mask 17 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 11700 mask 17 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 11700 mask 17 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 11700 mask 17 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 11700 mask 17 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 11700 mask 17 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 11700 mask 17 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 11700 mask 17 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 11700 mask 17 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 11700 mask 17 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 11700 mask 17 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 11700 mask 17 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 11700 mask 17 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 11700 mask 17 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 11700 mask 18 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 11700 mask 18 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 11700 mask 18 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 11700 mask 18 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 11700 mask 18 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 11700 mask 18 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 11700 mask 18 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 11700 mask 18 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 11700 mask 18 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 11700 mask 18 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 11700 mask 18 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 11700 mask 18 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 11700 mask 18 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 11700 mask 18 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 11700 mask 18 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 11700 mask 18 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 11700 mask 18 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 11700 mask 18 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 11700 mask 18 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 11700 mask 18 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 11700 mask 18 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 11700 mask 18 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 11700 mask 18 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 11700 mask 18 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 11700 mask 18 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 11700 mask 18 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 11700 mask 18 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 11700 mask 18 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 11700 mask 18 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 11700 mask 18 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 11700 mask 18 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 11700 mask 18 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 11700 mask 18 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 11700 mask 18 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 11700 mask 18 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 11700 mask 18 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 11700 mask 18 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 11700 mask 18 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 11700 mask 18 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 11700 mask 18 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 11700 mask 18 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 11700 mask 18 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 11700 mask 18 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 11700 mask 18 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 11700 mask 18 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 11700 mask 18 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 11700 mask 18 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 11700 mask 18 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 11700 mask 18 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 11700 mask 18 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 11700 mask 18 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 11700 mask 18 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 11700 mask 18 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 11700 mask 18 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 11700 mask 18 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 11700 mask 18 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 11700 mask 18 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 11700 mask 18 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 11700 mask 18 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 11700 mask 18 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 11700 mask 18 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 11700 mask 18 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 11700 mask 18 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 11700 mask 18 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 11700 mask 18 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 11700 mask 18 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 11700 mask 19 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 11700 mask 19 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 11700 mask 19 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 11700 mask 19 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 11700 mask 19 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 11700 mask 19 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 11700 mask 19 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 11700 mask 19 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 11700 mask 19 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 11700 mask 19 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 11700 mask 19 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 11700 mask 19 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 11700 mask 19 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 11700 mask 19 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 11700 mask 19 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 11700 mask 19 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 11700 mask 19 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 11700 mask 19 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 11700 mask 19 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 11700 mask 19 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 11700 mask 19 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 11700 mask 19 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 11700 mask 19 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 11700 mask 19 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 11700 mask 19 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 11700 mask 19 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 11700 mask 19 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 11700 mask 19 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 11700 mask 19 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 11700 mask 19 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 11700 mask 19 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 11700 mask 19 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 11700 mask 19 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 11700 mask 19 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 11700 mask 19 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 11700 mask 19 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 11700 mask 19 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 11700 mask 19 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 11700 mask 19 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 11700 mask 19 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 11700 mask 19 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 11700 mask 19 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 11700 mask 19 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 11700 mask 19 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 11700 mask 19 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 11700 mask 19 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 11700 mask 19 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 11700 mask 19 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 11700 mask 19 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 11700 mask 19 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 11700 mask 19 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 11700 mask 19 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 11700 mask 19 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 11700 mask 19 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 11700 mask 20 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 11700 mask 20 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 11700 mask 20 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 11700 mask 20 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 11700 mask 20 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 11700 mask 20 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 11700 mask 20 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 11700 mask 20 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 11700 mask 20 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 11700 mask 20 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 11700 mask 20 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 11700 mask 20 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 11700 mask 20 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 11700 mask 20 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 11700 mask 20 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 11700 mask 20 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 11700 mask 20 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 11700 mask 20 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 11700 mask 20 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 11700 mask 20 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 11700 mask 20 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 11700 mask 20 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 11700 mask 20 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 11700 mask 20 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 11700 mask 20 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 11700 mask 20 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 11700 mask 20 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 11700 mask 20 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 11700 mask 20 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 11700 mask 20 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 11700 mask 20 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 11700 mask 20 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 11700 mask 20 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 11700 mask 20 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 11700 mask 20 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 11700 mask 20 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 11700 mask 20 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 11700 mask 20 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 11700 mask 20 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 11700 mask 20 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 11700 mask 20 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 11700 mask 20 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 11700 mask 20 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 11700 mask 20 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 11700 mask 20 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 11700 mask 20 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 11700 mask 20 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 11700 mask 20 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 11700 mask 21 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 11700 mask 21 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 11700 mask 21 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 11700 mask 21 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 11700 mask 21 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 11700 mask 21 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 11700 mask 21 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 11700 mask 21 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 11700 mask 21 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 11700 mask 21 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 11700 mask 21 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 11700 mask 21 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 11700 mask 21 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 11700 mask 21 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 11700 mask 21 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 11700 mask 21 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 11700 mask 21 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 11700 mask 21 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 11700 mask 21 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 11700 mask 21 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 11700 mask 21 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 11700 mask 21 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 11700 mask 21 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 11700 mask 21 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 11700 mask 21 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 11700 mask 21 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 11700 mask 21 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 11700 mask 21 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 11700 mask 21 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 11700 mask 21 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 11700 mask 21 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 11700 mask 21 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 11700 mask 21 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 11700 mask 21 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 11700 mask 21 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 11700 mask 21 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 11700 mask 21 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 11700 mask 21 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 11700 mask 21 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 11700 mask 21 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 11700 mask 21 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 11700 mask 21 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 11700 mask 22 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 11700 mask 22 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 11700 mask 22 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 11700 mask 22 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 11700 mask 22 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 11700 mask 22 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 11700 mask 22 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 11700 mask 22 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 11700 mask 22 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 11700 mask 22 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 11700 mask 22 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 11700 mask 22 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 11700 mask 22 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 11700 mask 22 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 11700 mask 22 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 11700 mask 22 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 11700 mask 22 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 11700 mask 22 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 11700 mask 22 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 11700 mask 22 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 11700 mask 22 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 11700 mask 22 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 11700 mask 22 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 11700 mask 22 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 11700 mask 22 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 11700 mask 22 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 11700 mask 22 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 11700 mask 22 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 11700 mask 22 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 11700 mask 22 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 11700 mask 22 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 11700 mask 22 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 11700 mask 22 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 11700 mask 22 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 11700 mask 23 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 11700 mask 23 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 11700 mask 23 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 11700 mask 23 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 11700 mask 23 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 11700 mask 23 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 11700 mask 23 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 11700 mask 23 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 11700 mask 23 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 11700 mask 23 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 11700 mask 23 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 11700 mask 23 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 11700 mask 23 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 11700 mask 23 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 11700 mask 23 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 11700 mask 23 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 11700 mask 23 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 11700 mask 23 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 11700 mask 23 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 11700 mask 23 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 11700 mask 23 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 11700 mask 23 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 11700 mask 23 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 11700 mask 23 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 11700 mask 23 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 11700 mask 23 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 11700 mask 23 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 11700 mask 23 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 11700 mask 23 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 11700 mask 23 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 11700 mask 23 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 11700 mask 23 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 11700 mask 24 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 11700 mask 24 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 11700 mask 24 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 11700 mask 24 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 11700 mask 24 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 11700 mask 24 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 11700 mask 24 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 11700 mask 24 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 11700 mask 24 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 11700 mask 24 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 11700 mask 24 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 11700 mask 24 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 11700 mask 24 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 11700 mask 24 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 11700 mask 24 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 11700 mask 24 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 11700 mask 24 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 11700 mask 24 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 11700 mask 24 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 11700 mask 24 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 11700 mask 24 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 11700 mask 24 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 11700 mask 24 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 11700 mask 24 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 11700 mask 24 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 11700 mask 24 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 11700 mask 24 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 11700 mask 24 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 11700 mask 25 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 11700 mask 25 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 11700 mask 25 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 11700 mask 25 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 11700 mask 25 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 11700 mask 25 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 11700 mask 25 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 11700 mask 25 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 11700 mask 25 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 11700 mask 25 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 11700 mask 25 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 11700 mask 25 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 11700 mask 25 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 11700 mask 25 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 11700 mask 25 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 11700 mask 25 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 11700 mask 25 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 11700 mask 25 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 11700 mask 25 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 11700 mask 25 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 11700 mask 25 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 11700 mask 25 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 11700 mask 25 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 11700 mask 25 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 11700 mask 26 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 11700 mask 26 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 11700 mask 26 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 11700 mask 26 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 11700 mask 26 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 11700 mask 26 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 11700 mask 26 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 11700 mask 26 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 11700 mask 26 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 11700 mask 26 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 11700 mask 26 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 11700 mask 26 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 11700 mask 26 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 11700 mask 26 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 11700 mask 26 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 11700 mask 26 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 11700 mask 26 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 11700 mask 26 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 11700 mask 26 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 11700 mask 26 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 11700 mask 26 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 11700 mask 26 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 11700 mask 27 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 11700 mask 27 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 11700 mask 27 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 11700 mask 27 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 11700 mask 27 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 11700 mask 27 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 11700 mask 27 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 11700 mask 27 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 11700 mask 27 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 11700 mask 27 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 11700 mask 27 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 11700 mask 27 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 11700 mask 27 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 11700 mask 27 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 11700 mask 27 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 11700 mask 27 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 11700 mask 27 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 11700 mask 27 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 11700 mask 27 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 11700 mask 27 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 11700 mask 28 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 11700 mask 28 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 11700 mask 28 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 11700 mask 28 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 11700 mask 28 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 11700 mask 28 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 11700 mask 28 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 11700 mask 28 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 11700 mask 28 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 11700 mask 28 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 11700 mask 28 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 11700 mask 28 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 11700 mask 28 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 11700 mask 28 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 11700 mask 28 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 11700 mask 28 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 11700 mask 28 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 11700 mask 28 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 11700 mask 29 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 11700 mask 29 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 11700 mask 29 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 11700 mask 29 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 11700 mask 29 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 11700 mask 29 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 11700 mask 29 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 11700 mask 29 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 11700 mask 29 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 11700 mask 29 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 11700 mask 29 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 11700 mask 29 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 11700 mask 29 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 11700 mask 29 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 11700 mask 29 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 11700 mask 29 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 11700 mask 30 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 11700 mask 30 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 11700 mask 30 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 11700 mask 30 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 11700 mask 30 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 11700 mask 30 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 11700 mask 30 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 11700 mask 30 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 11700 mask 30 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 11700 mask 30 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 11700 mask 30 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 11700 mask 30 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 11700 mask 30 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 11700 mask 30 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 11700 mask 31 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 11700 mask 31 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 11700 mask 31 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 11700 mask 31 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 11700 mask 31 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 11700 mask 31 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 11700 mask 31 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 11700 mask 31 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 11700 mask 31 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 11700 mask 31 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 11700 mask 31 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 11700 mask 31 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 11700 mask 32 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 11700 mask 32 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 11700 mask 32 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 11700 mask 32 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 11700 mask 32 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 11700 mask 32 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 11700 mask 32 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 11700 mask 32 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 11700 mask 32 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 11700 mask 32 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 11700 mask 32 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 11700 mask 32 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 11700 mask 33 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 11700 mask 33 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 11700 mask 33 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 11700 mask 33 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 11700 mask 33 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 11700 mask 33 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 11700 mask 33 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 11700 mask 33 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 11700 mask 33 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 11700 mask 33 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 11700 mask 34 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 11700 mask 34 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 11700 mask 34 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 11700 mask 34 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 11700 mask 34 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 11700 mask 34 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 11700 mask 34 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 11700 mask 34 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 11700 mask 34 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 11700 mask 34 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 11700 mask 35 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 11700 mask 35 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 11700 mask 35 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 11700 mask 35 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 11700 mask 35 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 11700 mask 35 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 11700 mask 35 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 11700 mask 35 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 11700 mask 35 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 11700 mask 35 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 11700 mask 36 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 11700 mask 36 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 11700 mask 36 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 11700 mask 36 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 11700 mask 36 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 11700 mask 36 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 11700 mask 36 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 11700 mask 36 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 11700 mask 37 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 11700 mask 37 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 11700 mask 37 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 11700 mask 37 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 11700 mask 37 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 11700 mask 37 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 11700 mask 37 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 11700 mask 37 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 11700 mask 38 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 11700 mask 38 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 11700 mask 38 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 11700 mask 38 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 11700 mask 38 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 11700 mask 38 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 11700 mask 39 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 11700 mask 39 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 11700 mask 39 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 11700 mask 39 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 11700 mask 39 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 11700 mask 39 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 11700 mask 39 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 11700 mask 39 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 11700 mask 40 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 11700 mask 40 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 11700 mask 40 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 11700 mask 40 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 11700 mask 40 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 11700 mask 40 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 11700 mask 41 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 11700 mask 41 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 11700 mask 41 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 11700 mask 41 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 11700 mask 41 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 11700 mask 41 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 11700 mask 42 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 11700 mask 42 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 11700 mask 42 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 11700 mask 42 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 11700 mask 43 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 11700 mask 43 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 11700 mask 43 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 11700 mask 43 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 11700 mask 43 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 11700 mask 43 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 11700 mask 44 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 11700 mask 44 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 11700 mask 44 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 11700 mask 44 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 11700 mask 45 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 11700 mask 45 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 11700 mask 45 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 11700 mask 45 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 11700 mask 46 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 11700 mask 46 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 11700 mask 46 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 11700 mask 46 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 11700 mask 47 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 11700 mask 47 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 11700 mask 47 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 11700 mask 47 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 11700 mask 48 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 11700 mask 48 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 11700 mask 48 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 11700 mask 48 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 11700 mask 49 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 11700 mask 49 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 11700 mask 50 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 11700 mask 50 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 11700 mask 50 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 11700 mask 50 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 11700 mask 51 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 11700 mask 51 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 11700 mask 51 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 11700 mask 51 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 11700 mask 52 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 11700 mask 52 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 11700 mask 53 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 11700 mask 53 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 11700 mask 54 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 11700 mask 54 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 11700 mask 55 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 11700 mask 55 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 11700 mask 55 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 11700 mask 55 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 11700 mask 56 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 11700 mask 56 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 11700 mask 57 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 11700 mask 57 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 11700 mask 58 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 11700 mask 58 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 11700 mask 59 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 11700 mask 59 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 11700 mask 60 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 11700 mask 60 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 11700 mask 61 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 11700 mask 61 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 11700 mask 63 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 11700 mask 63 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 11700 mask 64 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 11700 mask 64 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 11700 mask 65 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 11700 mask 65 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 11700 mask 67 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 11700 mask 67 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 11700 mask 68 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 11700 mask 68 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 11700 mask 70 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 11700 mask 70 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 11700 mask 72 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 11700 mask 72 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 11700 mask 74 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 11700 mask 74 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 11700 mask 76 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 11700 mask 76 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 11700 mask 78 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 11700 mask 78 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 11700 mask 80 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 11700 mask 80 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 11700 mask 83 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 11700 mask 83 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 11700 mask 86 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 11700 mask 86 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 11700 mask 90 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 11700 mask 90 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 11700 mask 93 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 11700 mask 93 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 11700 mask 98 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 11700 mask 98 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 11700 mask 103 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 11700 mask 103 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 11700 mask 108 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 11700 mask 108 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 11700 mask 115 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 11700 mask 115 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 11700 mask 124 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 11700 mask 124 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 11700 mask 134 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 11700 mask 134 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 11700 mask 147 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 11700 mask 147 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 11700 mask 166 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 11700 mask 166 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 11700 mask 192 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 11700 mask 192 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 11700 mask 237 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 11700 mask 237 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 11700 mask 330 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 11700 mask 330 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 11700 mask 271 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 11700 mask 271 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 11700 mask 1 z374 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 30 30 165 P 12030 ops=true :=
  PivotSteps.verify_of_pass 13 30 30 165 P 12030 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 11700 mask 16 12014 z0 z1 step0 (PivotSteps.append 11700 mask 16 11998 z1 z2 step1 (PivotSteps.append 11700 mask 16 11982 z2 z3 step2 (PivotSteps.append 11700 mask 16 11966 z3 z4 step3 (PivotSteps.append 11700 mask 16 11950 z4 z5 step4 (PivotSteps.append 11700 mask 16 11934 z5 z6 step5 (PivotSteps.append 11700 mask 16 11918 z6 z7 step6 (PivotSteps.append 11700 mask 16 11902 z7 z8 step7 (PivotSteps.append 11700 mask 16 11886 z8 z9 step8 (PivotSteps.append 11700 mask 16 11870 z9 z10 step9 (PivotSteps.append 11700 mask 16 11854 z10 z11 step10 (PivotSteps.append 11700 mask 16 11838 z11 z12 step11 (PivotSteps.append 11700 mask 16 11822 z12 z13 step12 (PivotSteps.append 11700 mask 16 11806 z13 z14 step13 (PivotSteps.append 11700 mask 16 11790 z14 z15 step14 (PivotSteps.append 11700 mask 16 11774 z15 z16 step15 (PivotSteps.append 11700 mask 16 11758 z16 z17 step16 (PivotSteps.append 11700 mask 16 11742 z17 z18 step17 (PivotSteps.append 11700 mask 16 11726 z18 z19 step18 (PivotSteps.append 11700 mask 16 11710 z19 z20 step19 (PivotSteps.append 11700 mask 16 11694 z20 z21 step20 (PivotSteps.append 11700 mask 17 11677 z21 z22 step21 (PivotSteps.append 11700 mask 17 11660 z22 z23 step22 (PivotSteps.append 11700 mask 17 11643 z23 z24 step23 (PivotSteps.append 11700 mask 17 11626 z24 z25 step24 (PivotSteps.append 11700 mask 17 11609 z25 z26 step25 (PivotSteps.append 11700 mask 17 11592 z26 z27 step26 (PivotSteps.append 11700 mask 17 11575 z27 z28 step27 (PivotSteps.append 11700 mask 17 11558 z28 z29 step28 (PivotSteps.append 11700 mask 17 11541 z29 z30 step29 (PivotSteps.append 11700 mask 17 11524 z30 z31 step30 (PivotSteps.append 11700 mask 17 11507 z31 z32 step31 (PivotSteps.append 11700 mask 17 11490 z32 z33 step32 (PivotSteps.append 11700 mask 17 11473 z33 z34 step33 (PivotSteps.append 11700 mask 17 11456 z34 z35 step34 (PivotSteps.append 11700 mask 17 11439 z35 z36 step35 (PivotSteps.append 11700 mask 17 11422 z36 z37 step36 (PivotSteps.append 11700 mask 17 11405 z37 z38 step37 (PivotSteps.append 11700 mask 17 11388 z38 z39 step38 (PivotSteps.append 11700 mask 17 11371 z39 z40 step39 (PivotSteps.append 11700 mask 17 11354 z40 z41 step40 (PivotSteps.append 11700 mask 17 11337 z41 z42 step41 (PivotSteps.append 11700 mask 17 11320 z42 z43 step42 (PivotSteps.append 11700 mask 17 11303 z43 z44 step43 (PivotSteps.append 11700 mask 17 11286 z44 z45 step44 (PivotSteps.append 11700 mask 17 11269 z45 z46 step45 (PivotSteps.append 11700 mask 17 11252 z46 z47 step46 (PivotSteps.append 11700 mask 17 11235 z47 z48 step47 (PivotSteps.append 11700 mask 17 11218 z48 z49 step48 (PivotSteps.append 11700 mask 17 11201 z49 z50 step49 (PivotSteps.append 11700 mask 17 11184 z50 z51 step50 (PivotSteps.append 11700 mask 17 11167 z51 z52 step51 (PivotSteps.append 11700 mask 17 11150 z52 z53 step52 (PivotSteps.append 11700 mask 17 11133 z53 z54 step53 (PivotSteps.append 11700 mask 17 11116 z54 z55 step54 (PivotSteps.append 11700 mask 17 11099 z55 z56 step55 (PivotSteps.append 11700 mask 17 11082 z56 z57 step56 (PivotSteps.append 11700 mask 17 11065 z57 z58 step57 (PivotSteps.append 11700 mask 17 11048 z58 z59 step58 (PivotSteps.append 11700 mask 18 11030 z59 z60 step59 (PivotSteps.append 11700 mask 18 11012 z60 z61 step60 (PivotSteps.append 11700 mask 18 10994 z61 z62 step61 (PivotSteps.append 11700 mask 18 10976 z62 z63 step62 (PivotSteps.append 11700 mask 18 10958 z63 z64 step63 (PivotSteps.append 11700 mask 18 10940 z64 z65 step64 (PivotSteps.append 11700 mask 18 10922 z65 z66 step65 (PivotSteps.append 11700 mask 18 10904 z66 z67 step66 (PivotSteps.append 11700 mask 18 10886 z67 z68 step67 (PivotSteps.append 11700 mask 18 10868 z68 z69 step68 (PivotSteps.append 11700 mask 18 10850 z69 z70 step69 (PivotSteps.append 11700 mask 18 10832 z70 z71 step70 (PivotSteps.append 11700 mask 18 10814 z71 z72 step71 (PivotSteps.append 11700 mask 18 10796 z72 z73 step72 (PivotSteps.append 11700 mask 18 10778 z73 z74 step73 (PivotSteps.append 11700 mask 18 10760 z74 z75 step74 (PivotSteps.append 11700 mask 18 10742 z75 z76 step75 (PivotSteps.append 11700 mask 18 10724 z76 z77 step76 (PivotSteps.append 11700 mask 18 10706 z77 z78 step77 (PivotSteps.append 11700 mask 18 10688 z78 z79 step78 (PivotSteps.append 11700 mask 18 10670 z79 z80 step79 (PivotSteps.append 11700 mask 18 10652 z80 z81 step80 (PivotSteps.append 11700 mask 18 10634 z81 z82 step81 (PivotSteps.append 11700 mask 18 10616 z82 z83 step82 (PivotSteps.append 11700 mask 18 10598 z83 z84 step83 (PivotSteps.append 11700 mask 18 10580 z84 z85 step84 (PivotSteps.append 11700 mask 18 10562 z85 z86 step85 (PivotSteps.append 11700 mask 18 10544 z86 z87 step86 (PivotSteps.append 11700 mask 18 10526 z87 z88 step87 (PivotSteps.append 11700 mask 18 10508 z88 z89 step88 (PivotSteps.append 11700 mask 18 10490 z89 z90 step89 (PivotSteps.append 11700 mask 18 10472 z90 z91 step90 (PivotSteps.append 11700 mask 18 10454 z91 z92 step91 (PivotSteps.append 11700 mask 19 10435 z92 z93 step92 (PivotSteps.append 11700 mask 19 10416 z93 z94 step93 (PivotSteps.append 11700 mask 19 10397 z94 z95 step94 (PivotSteps.append 11700 mask 19 10378 z95 z96 step95 (PivotSteps.append 11700 mask 19 10359 z96 z97 step96 (PivotSteps.append 11700 mask 19 10340 z97 z98 step97 (PivotSteps.append 11700 mask 19 10321 z98 z99 step98 (PivotSteps.append 11700 mask 19 10302 z99 z100 step99 (PivotSteps.append 11700 mask 19 10283 z100 z101 step100 (PivotSteps.append 11700 mask 19 10264 z101 z102 step101 (PivotSteps.append 11700 mask 19 10245 z102 z103 step102 (PivotSteps.append 11700 mask 19 10226 z103 z104 step103 (PivotSteps.append 11700 mask 19 10207 z104 z105 step104 (PivotSteps.append 11700 mask 19 10188 z105 z106 step105 (PivotSteps.append 11700 mask 19 10169 z106 z107 step106 (PivotSteps.append 11700 mask 19 10150 z107 z108 step107 (PivotSteps.append 11700 mask 19 10131 z108 z109 step108 (PivotSteps.append 11700 mask 19 10112 z109 z110 step109 (PivotSteps.append 11700 mask 19 10093 z110 z111 step110 (PivotSteps.append 11700 mask 19 10074 z111 z112 step111 (PivotSteps.append 11700 mask 19 10055 z112 z113 step112 (PivotSteps.append 11700 mask 19 10036 z113 z114 step113 (PivotSteps.append 11700 mask 19 10017 z114 z115 step114 (PivotSteps.append 11700 mask 19 9998 z115 z116 step115 (PivotSteps.append 11700 mask 19 9979 z116 z117 step116 (PivotSteps.append 11700 mask 19 9960 z117 z118 step117 (PivotSteps.append 11700 mask 19 9941 z118 z119 step118 (PivotSteps.append 11700 mask 20 9921 z119 z120 step119 (PivotSteps.append 11700 mask 20 9901 z120 z121 step120 (PivotSteps.append 11700 mask 20 9881 z121 z122 step121 (PivotSteps.append 11700 mask 20 9861 z122 z123 step122 (PivotSteps.append 11700 mask 20 9841 z123 z124 step123 (PivotSteps.append 11700 mask 20 9821 z124 z125 step124 (PivotSteps.append 11700 mask 20 9801 z125 z126 step125 (PivotSteps.append 11700 mask 20 9781 z126 z127 step126 (PivotSteps.append 11700 mask 20 9761 z127 z128 step127 (PivotSteps.append 11700 mask 20 9741 z128 z129 step128 (PivotSteps.append 11700 mask 20 9721 z129 z130 step129 (PivotSteps.append 11700 mask 20 9701 z130 z131 step130 (PivotSteps.append 11700 mask 20 9681 z131 z132 step131 (PivotSteps.append 11700 mask 20 9661 z132 z133 step132 (PivotSteps.append 11700 mask 20 9641 z133 z134 step133 (PivotSteps.append 11700 mask 20 9621 z134 z135 step134 (PivotSteps.append 11700 mask 20 9601 z135 z136 step135 (PivotSteps.append 11700 mask 20 9581 z136 z137 step136 (PivotSteps.append 11700 mask 20 9561 z137 z138 step137 (PivotSteps.append 11700 mask 20 9541 z138 z139 step138 (PivotSteps.append 11700 mask 20 9521 z139 z140 step139 (PivotSteps.append 11700 mask 20 9501 z140 z141 step140 (PivotSteps.append 11700 mask 20 9481 z141 z142 step141 (PivotSteps.append 11700 mask 20 9461 z142 z143 step142 (PivotSteps.append 11700 mask 21 9440 z143 z144 step143 (PivotSteps.append 11700 mask 21 9419 z144 z145 step144 (PivotSteps.append 11700 mask 21 9398 z145 z146 step145 (PivotSteps.append 11700 mask 21 9377 z146 z147 step146 (PivotSteps.append 11700 mask 21 9356 z147 z148 step147 (PivotSteps.append 11700 mask 21 9335 z148 z149 step148 (PivotSteps.append 11700 mask 21 9314 z149 z150 step149 (PivotSteps.append 11700 mask 21 9293 z150 z151 step150 (PivotSteps.append 11700 mask 21 9272 z151 z152 step151 (PivotSteps.append 11700 mask 21 9251 z152 z153 step152 (PivotSteps.append 11700 mask 21 9230 z153 z154 step153 (PivotSteps.append 11700 mask 21 9209 z154 z155 step154 (PivotSteps.append 11700 mask 21 9188 z155 z156 step155 (PivotSteps.append 11700 mask 21 9167 z156 z157 step156 (PivotSteps.append 11700 mask 21 9146 z157 z158 step157 (PivotSteps.append 11700 mask 21 9125 z158 z159 step158 (PivotSteps.append 11700 mask 21 9104 z159 z160 step159 (PivotSteps.append 11700 mask 21 9083 z160 z161 step160 (PivotSteps.append 11700 mask 21 9062 z161 z162 step161 (PivotSteps.append 11700 mask 21 9041 z162 z163 step162 (PivotSteps.append 11700 mask 21 9020 z163 z164 step163 (PivotSteps.append 11700 mask 22 8998 z164 z165 step164 (PivotSteps.append 11700 mask 22 8976 z165 z166 step165 (PivotSteps.append 11700 mask 22 8954 z166 z167 step166 (PivotSteps.append 11700 mask 22 8932 z167 z168 step167 (PivotSteps.append 11700 mask 22 8910 z168 z169 step168 (PivotSteps.append 11700 mask 22 8888 z169 z170 step169 (PivotSteps.append 11700 mask 22 8866 z170 z171 step170 (PivotSteps.append 11700 mask 22 8844 z171 z172 step171 (PivotSteps.append 11700 mask 22 8822 z172 z173 step172 (PivotSteps.append 11700 mask 22 8800 z173 z174 step173 (PivotSteps.append 11700 mask 22 8778 z174 z175 step174 (PivotSteps.append 11700 mask 22 8756 z175 z176 step175 (PivotSteps.append 11700 mask 22 8734 z176 z177 step176 (PivotSteps.append 11700 mask 22 8712 z177 z178 step177 (PivotSteps.append 11700 mask 22 8690 z178 z179 step178 (PivotSteps.append 11700 mask 22 8668 z179 z180 step179 (PivotSteps.append 11700 mask 22 8646 z180 z181 step180 (PivotSteps.append 11700 mask 23 8623 z181 z182 step181 (PivotSteps.append 11700 mask 23 8600 z182 z183 step182 (PivotSteps.append 11700 mask 23 8577 z183 z184 step183 (PivotSteps.append 11700 mask 23 8554 z184 z185 step184 (PivotSteps.append 11700 mask 23 8531 z185 z186 step185 (PivotSteps.append 11700 mask 23 8508 z186 z187 step186 (PivotSteps.append 11700 mask 23 8485 z187 z188 step187 (PivotSteps.append 11700 mask 23 8462 z188 z189 step188 (PivotSteps.append 11700 mask 23 8439 z189 z190 step189 (PivotSteps.append 11700 mask 23 8416 z190 z191 step190 (PivotSteps.append 11700 mask 23 8393 z191 z192 step191 (PivotSteps.append 11700 mask 23 8370 z192 z193 step192 (PivotSteps.append 11700 mask 23 8347 z193 z194 step193 (PivotSteps.append 11700 mask 23 8324 z194 z195 step194 (PivotSteps.append 11700 mask 23 8301 z195 z196 step195 (PivotSteps.append 11700 mask 23 8278 z196 z197 step196 (PivotSteps.append 11700 mask 24 8254 z197 z198 step197 (PivotSteps.append 11700 mask 24 8230 z198 z199 step198 (PivotSteps.append 11700 mask 24 8206 z199 z200 step199 (PivotSteps.append 11700 mask 24 8182 z200 z201 step200 (PivotSteps.append 11700 mask 24 8158 z201 z202 step201 (PivotSteps.append 11700 mask 24 8134 z202 z203 step202 (PivotSteps.append 11700 mask 24 8110 z203 z204 step203 (PivotSteps.append 11700 mask 24 8086 z204 z205 step204 (PivotSteps.append 11700 mask 24 8062 z205 z206 step205 (PivotSteps.append 11700 mask 24 8038 z206 z207 step206 (PivotSteps.append 11700 mask 24 8014 z207 z208 step207 (PivotSteps.append 11700 mask 24 7990 z208 z209 step208 (PivotSteps.append 11700 mask 24 7966 z209 z210 step209 (PivotSteps.append 11700 mask 24 7942 z210 z211 step210 (PivotSteps.append 11700 mask 25 7917 z211 z212 step211 (PivotSteps.append 11700 mask 25 7892 z212 z213 step212 (PivotSteps.append 11700 mask 25 7867 z213 z214 step213 (PivotSteps.append 11700 mask 25 7842 z214 z215 step214 (PivotSteps.append 11700 mask 25 7817 z215 z216 step215 (PivotSteps.append 11700 mask 25 7792 z216 z217 step216 (PivotSteps.append 11700 mask 25 7767 z217 z218 step217 (PivotSteps.append 11700 mask 25 7742 z218 z219 step218 (PivotSteps.append 11700 mask 25 7717 z219 z220 step219 (PivotSteps.append 11700 mask 25 7692 z220 z221 step220 (PivotSteps.append 11700 mask 25 7667 z221 z222 step221 (PivotSteps.append 11700 mask 25 7642 z222 z223 step222 (PivotSteps.append 11700 mask 26 7616 z223 z224 step223 (PivotSteps.append 11700 mask 26 7590 z224 z225 step224 (PivotSteps.append 11700 mask 26 7564 z225 z226 step225 (PivotSteps.append 11700 mask 26 7538 z226 z227 step226 (PivotSteps.append 11700 mask 26 7512 z227 z228 step227 (PivotSteps.append 11700 mask 26 7486 z228 z229 step228 (PivotSteps.append 11700 mask 26 7460 z229 z230 step229 (PivotSteps.append 11700 mask 26 7434 z230 z231 step230 (PivotSteps.append 11700 mask 26 7408 z231 z232 step231 (PivotSteps.append 11700 mask 26 7382 z232 z233 step232 (PivotSteps.append 11700 mask 26 7356 z233 z234 step233 (PivotSteps.append 11700 mask 27 7329 z234 z235 step234 (PivotSteps.append 11700 mask 27 7302 z235 z236 step235 (PivotSteps.append 11700 mask 27 7275 z236 z237 step236 (PivotSteps.append 11700 mask 27 7248 z237 z238 step237 (PivotSteps.append 11700 mask 27 7221 z238 z239 step238 (PivotSteps.append 11700 mask 27 7194 z239 z240 step239 (PivotSteps.append 11700 mask 27 7167 z240 z241 step240 (PivotSteps.append 11700 mask 27 7140 z241 z242 step241 (PivotSteps.append 11700 mask 27 7113 z242 z243 step242 (PivotSteps.append 11700 mask 27 7086 z243 z244 step243 (PivotSteps.append 11700 mask 28 7058 z244 z245 step244 (PivotSteps.append 11700 mask 28 7030 z245 z246 step245 (PivotSteps.append 11700 mask 28 7002 z246 z247 step246 (PivotSteps.append 11700 mask 28 6974 z247 z248 step247 (PivotSteps.append 11700 mask 28 6946 z248 z249 step248 (PivotSteps.append 11700 mask 28 6918 z249 z250 step249 (PivotSteps.append 11700 mask 28 6890 z250 z251 step250 (PivotSteps.append 11700 mask 28 6862 z251 z252 step251 (PivotSteps.append 11700 mask 28 6834 z252 z253 step252 (PivotSteps.append 11700 mask 29 6805 z253 z254 step253 (PivotSteps.append 11700 mask 29 6776 z254 z255 step254 (PivotSteps.append 11700 mask 29 6747 z255 z256 step255 (PivotSteps.append 11700 mask 29 6718 z256 z257 step256 (PivotSteps.append 11700 mask 29 6689 z257 z258 step257 (PivotSteps.append 11700 mask 29 6660 z258 z259 step258 (PivotSteps.append 11700 mask 29 6631 z259 z260 step259 (PivotSteps.append 11700 mask 29 6602 z260 z261 step260 (PivotSteps.append 11700 mask 30 6572 z261 z262 step261 (PivotSteps.append 11700 mask 30 6542 z262 z263 step262 (PivotSteps.append 11700 mask 30 6512 z263 z264 step263 (PivotSteps.append 11700 mask 30 6482 z264 z265 step264 (PivotSteps.append 11700 mask 30 6452 z265 z266 step265 (PivotSteps.append 11700 mask 30 6422 z266 z267 step266 (PivotSteps.append 11700 mask 30 6392 z267 z268 step267 (PivotSteps.append 11700 mask 31 6361 z268 z269 step268 (PivotSteps.append 11700 mask 31 6330 z269 z270 step269 (PivotSteps.append 11700 mask 31 6299 z270 z271 step270 (PivotSteps.append 11700 mask 31 6268 z271 z272 step271 (PivotSteps.append 11700 mask 31 6237 z272 z273 step272 (PivotSteps.append 11700 mask 31 6206 z273 z274 step273 (PivotSteps.append 11700 mask 32 6174 z274 z275 step274 (PivotSteps.append 11700 mask 32 6142 z275 z276 step275 (PivotSteps.append 11700 mask 32 6110 z276 z277 step276 (PivotSteps.append 11700 mask 32 6078 z277 z278 step277 (PivotSteps.append 11700 mask 32 6046 z278 z279 step278 (PivotSteps.append 11700 mask 32 6014 z279 z280 step279 (PivotSteps.append 11700 mask 33 5981 z280 z281 step280 (PivotSteps.append 11700 mask 33 5948 z281 z282 step281 (PivotSteps.append 11700 mask 33 5915 z282 z283 step282 (PivotSteps.append 11700 mask 33 5882 z283 z284 step283 (PivotSteps.append 11700 mask 33 5849 z284 z285 step284 (PivotSteps.append 11700 mask 34 5815 z285 z286 step285 (PivotSteps.append 11700 mask 34 5781 z286 z287 step286 (PivotSteps.append 11700 mask 34 5747 z287 z288 step287 (PivotSteps.append 11700 mask 34 5713 z288 z289 step288 (PivotSteps.append 11700 mask 34 5679 z289 z290 step289 (PivotSteps.append 11700 mask 35 5644 z290 z291 step290 (PivotSteps.append 11700 mask 35 5609 z291 z292 step291 (PivotSteps.append 11700 mask 35 5574 z292 z293 step292 (PivotSteps.append 11700 mask 35 5539 z293 z294 step293 (PivotSteps.append 11700 mask 35 5504 z294 z295 step294 (PivotSteps.append 11700 mask 36 5468 z295 z296 step295 (PivotSteps.append 11700 mask 36 5432 z296 z297 step296 (PivotSteps.append 11700 mask 36 5396 z297 z298 step297 (PivotSteps.append 11700 mask 36 5360 z298 z299 step298 (PivotSteps.append 11700 mask 37 5323 z299 z300 step299 (PivotSteps.append 11700 mask 37 5286 z300 z301 step300 (PivotSteps.append 11700 mask 37 5249 z301 z302 step301 (PivotSteps.append 11700 mask 37 5212 z302 z303 step302 (PivotSteps.append 11700 mask 38 5174 z303 z304 step303 (PivotSteps.append 11700 mask 38 5136 z304 z305 step304 (PivotSteps.append 11700 mask 38 5098 z305 z306 step305 (PivotSteps.append 11700 mask 39 5059 z306 z307 step306 (PivotSteps.append 11700 mask 39 5020 z307 z308 step307 (PivotSteps.append 11700 mask 39 4981 z308 z309 step308 (PivotSteps.append 11700 mask 39 4942 z309 z310 step309 (PivotSteps.append 11700 mask 40 4902 z310 z311 step310 (PivotSteps.append 11700 mask 40 4862 z311 z312 step311 (PivotSteps.append 11700 mask 40 4822 z312 z313 step312 (PivotSteps.append 11700 mask 41 4781 z313 z314 step313 (PivotSteps.append 11700 mask 41 4740 z314 z315 step314 (PivotSteps.append 11700 mask 41 4699 z315 z316 step315 (PivotSteps.append 11700 mask 42 4657 z316 z317 step316 (PivotSteps.append 11700 mask 42 4615 z317 z318 step317 (PivotSteps.append 11700 mask 43 4572 z318 z319 step318 (PivotSteps.append 11700 mask 43 4529 z319 z320 step319 (PivotSteps.append 11700 mask 43 4486 z320 z321 step320 (PivotSteps.append 11700 mask 44 4442 z321 z322 step321 (PivotSteps.append 11700 mask 44 4398 z322 z323 step322 (PivotSteps.append 11700 mask 45 4353 z323 z324 step323 (PivotSteps.append 11700 mask 45 4308 z324 z325 step324 (PivotSteps.append 11700 mask 46 4262 z325 z326 step325 (PivotSteps.append 11700 mask 46 4216 z326 z327 step326 (PivotSteps.append 11700 mask 47 4169 z327 z328 step327 (PivotSteps.append 11700 mask 47 4122 z328 z329 step328 (PivotSteps.append 11700 mask 48 4074 z329 z330 step329 (PivotSteps.append 11700 mask 48 4026 z330 z331 step330 (PivotSteps.append 11700 mask 49 3977 z331 z332 step331 (PivotSteps.append 11700 mask 50 3927 z332 z333 step332 (PivotSteps.append 11700 mask 50 3877 z333 z334 step333 (PivotSteps.append 11700 mask 51 3826 z334 z335 step334 (PivotSteps.append 11700 mask 51 3775 z335 z336 step335 (PivotSteps.append 11700 mask 52 3723 z336 z337 step336 (PivotSteps.append 11700 mask 53 3670 z337 z338 step337 (PivotSteps.append 11700 mask 54 3616 z338 z339 step338 (PivotSteps.append 11700 mask 55 3561 z339 z340 step339 (PivotSteps.append 11700 mask 55 3506 z340 z341 step340 (PivotSteps.append 11700 mask 56 3450 z341 z342 step341 (PivotSteps.append 11700 mask 57 3393 z342 z343 step342 (PivotSteps.append 11700 mask 58 3335 z343 z344 step343 (PivotSteps.append 11700 mask 59 3276 z344 z345 step344 (PivotSteps.append 11700 mask 60 3216 z345 z346 step345 (PivotSteps.append 11700 mask 61 3155 z346 z347 step346 (PivotSteps.append 11700 mask 63 3092 z347 z348 step347 (PivotSteps.append 11700 mask 64 3028 z348 z349 step348 (PivotSteps.append 11700 mask 65 2963 z349 z350 step349 (PivotSteps.append 11700 mask 67 2896 z350 z351 step350 (PivotSteps.append 11700 mask 68 2828 z351 z352 step351 (PivotSteps.append 11700 mask 70 2758 z352 z353 step352 (PivotSteps.append 11700 mask 72 2686 z353 z354 step353 (PivotSteps.append 11700 mask 74 2612 z354 z355 step354 (PivotSteps.append 11700 mask 76 2536 z355 z356 step355 (PivotSteps.append 11700 mask 78 2458 z356 z357 step356 (PivotSteps.append 11700 mask 80 2378 z357 z358 step357 (PivotSteps.append 11700 mask 83 2295 z358 z359 step358 (PivotSteps.append 11700 mask 86 2209 z359 z360 step359 (PivotSteps.append 11700 mask 90 2119 z360 z361 step360 (PivotSteps.append 11700 mask 93 2026 z361 z362 step361 (PivotSteps.append 11700 mask 98 1928 z362 z363 step362 (PivotSteps.append 11700 mask 103 1825 z363 z364 step363 (PivotSteps.append 11700 mask 108 1717 z364 z365 step364 (PivotSteps.append 11700 mask 115 1602 z365 z366 step365 (PivotSteps.append 11700 mask 124 1478 z366 z367 step366 (PivotSteps.append 11700 mask 134 1344 z367 z368 step367 (PivotSteps.append 11700 mask 147 1197 z368 z369 step368 (PivotSteps.append 11700 mask 166 1031 z369 z370 step369 (PivotSteps.append 11700 mask 192 839 z370 z371 step370 (PivotSteps.append 11700 mask 237 602 z371 z372 step371 (PivotSteps.append 11700 mask 330 272 z372 z373 step372 (PivotSteps.append 11700 mask 271 1 z373 z374 step373 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex11700

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness11700 : BoundedSquare 13 30 :=
  LiftTwo.bounded 13 30 Ex11700.P 12030 Ex11700.ops (by decide) (by decide) Ex11700.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness11700
