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
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c))) (startWord : ℕ)
    (he : catRows (a*(b*c)) (row a b c P) (r*(a+(b+c))) 0 = startWord)
    (hp : pass (a*(b*c)) (geometric (a*(b*c)) (r*(a+(b+c)))) m
      (startWord,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  simp only [short,grouped,he]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex9477
def P : Array Point := #[(6918,34904154,63111345),(3156,63958908,112518287),(6210,9272466,121105224),(7293,12056022,123276576),(3446,91096788,76473040),(332,101683878,22739786),(2122,17478430,93643316),(7910,117678128,90280289),(4189,20072306,27301857),(3981,123934103,129727998),(3318,5186384,102991752),(7523,113073098,7791466),(6421,10770747,105850582),(6799,120550756,90758268),(2485,93861518,21234403),(7929,123894028,113470969),(3905,111314931,21737108),(2934,72558094,45944412),(4780,91737601,71064828),(7305,52518867,33646686),(7440,112456368,15732042),(1790,94661536,80099985),(4135,70407123,123670684),(1141,36994986,59366385),(2309,70033482,89336102),(1145,108934962,23463875),(6192,31608508,1772179),(777,114016077,63300492),(5066,28883829,91439945),(6549,120130097,55016571),(2053,91197505,120809116),(8088,79161775,76385019),(7453,110764965,117414299),(4363,127475284,68263154),(8051,56294035,123146259),(5777,77805348,41801575),(6638,36938171,87098379),(4931,60473557,47936088),(7391,66123087,52162679),(1204,88616635,112428980),(2541,86059981,88263753),(810,133715464,33679613),(5979,93982679,20590714),(605,123069767,75242488),(7364,131863601,92720662),(6968,106478291,1669175),(5604,47965061,61465573),(2705,11055916,99532429),(3868,43530144,10613105),(4586,82246357,45085957),(825,15481981,99189065),(2899,65289436,6133280),(3557,78795833,73057327),(2591,84576945,37699501),(5005,44999242,18097598),(5247,113424393,32229758),(7480,25552217,102296277),(1676,32619690,127926855),(7919,2175539,64669737),(4527,98178822,47274915),(3908,36378100,81891022),(3627,15721499,38638320),(7089,94668209,90382683),(4271,29589713,48211169),(2134,49937074,79225730),(511,106647122,127091550),(6595,22881677,119714636),(7525,44632247,85060197),(4495,57194353,114591658),(7504,109510003,83359524),(116,8347331,17762949),(765,13503313,96048804),(5896,105108388,41647437),(6883,19643904,52078792),(3268,114799459,100460075),(5819,93639769,55622241),(6758,29363291,111253447),(6432,6071214,87353309),(5474,109672031,10834473),(5123,77022996,204578),(10,85121744,79802765),(5013,122140282,25811350),(4044,125697549,93762182),(6784,71698838,44882636),(7108,80821955,21485545),(2730,91347128,32133867),(1999,9931696,29943683),(5983,3583184,85550300),(2665,16702554,60147706),(5765,85228246,50821284),(7131,25302810,95341560),(516,81381365,117497339),(1566,111412275,90432577),(7513,77303097,76255993),(4650,16065255,117378457),(1817,52507239,55620686),(1955,12285198,4233963),(6582,49679342,53991373),(7927,111916705,116996009),(1168,131602718,94197978),(6580,15575450,76164849),(4449,4884457,56133418),(3670,81269395,103641013),(748,2904004,88878428),(660,26117556,95161180),(8137,128987435,6278664),(2622,130284064,22236519),(7169,24826514,59774160),(4162,96383540,8574676),(8176,16628928,34792849),(7642,64321653,94155907),(4009,28263101,21164334),(894,97597123,59910058),(2470,107474389,70809667),(4516,8198676,118775376),(2385,125757872,65399682),(5789,91180438,121875047),(1023,3057826,75350494),(4485,73046041,81064473),(2726,57125593,101399450),(6673,83295519,9283),(7556,13623129,118631716),(4427,112192956,5222437),(1665,34885858,66381763),(7896,9395819,43747451),(4942,29639204,41883749),(4483,9659877,112439136),(4814,86828901,62665216),(2357,40407796,6691693),(3646,47015661,108588297),(751,58528144,110423599),(4885,24201860,117442704),(6537,8192978,130751808),(3154,67596948,109040487),(2598,62697293,55718801),(4716,5285321,25233107),(1984,80058852,73626754),(2379,13545420,134139930),(1507,93861561,129256742),(1552,132638677,84971735),(6730,52516203,131341678),(1530,26757082,11202758),(271,34914495,112400421),(5020,48124478,97382258),(8039,121386330,17518333),(5380,98193463,132448938)]
def ops : ℕ := 0xffffffffffffff000bffffffffff000c0010010006001c005002400b002000c0037fff002800e003c0100048015004c01600440170060019005001c006801f006c01d008002100780220090026008c02500a002700ac02900b002a00bc02e00c403000b403300c803500e7fff00d803700e803b00e003400f803d00f003f0100041010c04201100450120046012404e012804b011c04dfffc053014004c0144054015404f0158058014805b015c059016805f0180061017405c018c06401780680188065019c069019806d01b007001ac06a01b806f01c407201d4074fffc07701cc07901e807b01d8078020007d01f008301fc08801f808202140890204086021008b02380870228091024008cfffc08f0234092024c096025c0950260094026409b027009a027c09d02780a0028c0a102880a402940a802980a702a80a902ac0b002b00b202c40ae02b40b302bc0b402dffff02e80b602d40b802ec0b902f00bd03080bf02f80c403000c1031c0c8030c0c503180cb03280c903380cc03340d0034ffff033c0d103500d203540d703640d8036c0dc03780d603740e403680df038c0e103880e503980e903800ef03a00ea039c0ec03ac0ed03b80f503c00f103c80f403dc0f603cc0fa03effff03f40f803fc0fc03f8100040c10103e4105041010704181020420109044410c043410b043c10a043811a0453fff0440112044c11c045c115046c116047c1180474119048011e049012104941260488129049c128048c12b04b812a04b012f04c012d04c413204d013304e413504e3fff04d813c04dc13a051013b04f413e04fc1420504146050c140051c1480528145052c149053414c054014f05381520547fff054c154055415605601570568159057015b057415e0584162058c15f0580167059416405b016905a816605a016b05c416f05b417005d417305b817605d017805dc172fffc17905e817b05f017e05f4180060817f0610181060c186061c18b0614188062418c063c19106501920628190063bfff06341930658197065419a0660199066c19d06701a206781a1067c1a306801a506981ad06901a806a81a706a41ac06ac1ae06c01af06cc1b106c81b406e01b506e41b606dffff06f01bd06e81bb06f81bf07001c2070c1c107141c4071c1c607201c907281cb07301ce073c1d207341d307401d1fffc1d407541d907741d607601d7076c1df07681de07801dc07841e407881e5078c1e6079c1e807a41eb07c41ec07a81ee07bc1ed07cc1f007c81f407d41f907d81f707e01fafffc1fb07f420108101fc07f81ff080820308002050818207082420c082020a082c20e083c21308342120844210085c2160860214fffc2150868219086c21f087421c088422208982270878220088c22b089022908a822508b022808b422f08b823008d023208dc23508c423608cc23e08e023908ebfff08ec23c0908241090024308fc24508f4244091c249091824b092024c092824e09482dc094c2d90b782da0b742e1fffc2db0b882df0b8c2e00b942e90b9c2e40ba82ec0b982e80bb82ed0bac2f20bbc2f10bc02f30bdc2f50bd02f90bd82fb0bf02f80be82ff0bf42fe0c003010c0c3040c082580c14309fffc30a0c183080c2c3100c1c30c0c343110c3c30e0c4c3120c503180c5831a0c7c3190c543170c6c31d0c783210c703230c8bfff0c943200c903280ca432d0c9832a0c9c32b0cbc32c0cc832e0cc43300ccc3340cd43360cdc33b0cf43390ce033a0cf033e0cfc3400d083410d103430950347fffc3490d183480d2834c0d1434b0d3834f0d343500d443520d6c3540d4c3550d583570d603590d6835d0d7035f0d7bfff0d843620d803670db43640d8c3650dac3660db03690da036f0dc036a0dc43720dd036e0de03730dd43790dd837b0ddc37d0df037e0de83890dfc3810e083800e0c255fffc3840e183850e403880e1c38d0e2c38a0e3038f0e383910e4c3980e543970e483960e643940e6839b0e7439f0e7bfff0e703a60e803a40e843a30e883a80e9c3a90eac3a50ea83ac0eb83af0eb43b20ec43b30ec03b50ed03b60edc3b90eec3b80ef03bd0ee83c00ef83c40f0c3c10f203c5095bfff0efc3c20f2c3c70f183ca0f303c90f343d00f503ce0f3c3d20f583d10f4c3d80f543d90f6c3dc0f783d70f743da0f7c3e10f803e2fffc3e30f9c3e40f943e90fa83e60fa03eb0fb03f10fb43ee0fd03f00fbc3f30fd43f70fc83f80fd83f90fe83fd0ff03fb0ff84030ffc40010044041008257fffc408101c405101840a102c409103040d104040e104c40f104841110504191060415105841b1098417107041a108841d107ffff108041e109042510b04231084429109c42a10a042d10ac42f10d043110e043210c043510cc42e10d843710e843910ec43e10f443c10fc4411100442110c4490967fff111c4451118444113044b112044f112844e11484501134451114c455115c45611504581168459116c45c117845d117ffff11804611190467118c46211a046611a846911b446b119446f11b047211c046e11c447311d047511dc47611f447811e447b11e848111f048411f847f1200483121425afffc482121c486122048b122448c122848e124448d123c49012544971248494124c496126449c126049b126849d127c49efffc4a012844a512884a412984a7128c4aa12a04a912ac4ad12c04ac12c44b212bc4ae12d04b712cc4b612e04b512e44ba12f44bb12f84bf13004c213284bc13104c309704c113184c81327fff131c4cb13144cd13304ce133c4d1134c4d013484d513504d6135c4d813644db13684dc13744de1387fff13884e0138c4e513904df13984e813a44e713ac4ea13c44ed13b84ef13cc4ec13c84f413d84f913ec4f013dc4f513e04fa13f04ff13f850313f45011410502142025b1417fff1400506141c509142850e143050b143c50d144051414485151444517144c51a146c5161460519147451c1487fff1478523148051f1494524149c52214ac52d14c052f14b852c14c85b414c453316d85b216cc5b816d45b716e85b916ec5bd16f85bf17085bc17005c1170c5c717105340977fff17185c517205ca17345c9172c5ce173c5cc17405d117485d317585d417545d817685dc176c5d9175c5df17845de178c5dd179bfff17885e017905e517a05ea179c5e917ac5ed17b85ec17c05f117c85f317d05ef17d45f717e45fa17d85f817ec5fd17f85fc180060217fc604180460314dc25e1827fff1818605181c608182860b183060d184061218386131844614183c616185c615186061a186461b188461d187861f1873fff188062218906231894626189c62918a062a18ac62e18bc62c18cc62d18c063118c863518e063418e463b18d863718e864018f063d191864318f863f1904535097c642fffc64a1914648191c649191064c193464b1938651194064f19486531954656195c6541960659196c65d197865a198065c197ffff19846621990663199466719a066a19a466c199866f19ac66e19b467319c467019c867819d467719d867419e867f19ec67919f068119f867d1a0068314d82601a13fff1a086851a186891a1c68f1a206901a3068b1a386911a286941a346921a4c6971a586951a6469b1a6069e1a6869ffffc69c1a846a01a746a21a8c6a41a946a71a986a91aa06aa1aac6ac1ab46ae1abc6b01acc6b11ac86b41ad86b51adc6b81ae46bc1ae86bf1af46bb1af86c21b00538098c6c11b0c6c41b17fff1b1c6c81b186c91b286cb1b3c6cc1b486cd1b446d31b386d51b506d01b606d71b586d91b686dbfffc6dd1b7c6de1b806dc1b886e11b986e51b8c6e41b9c6e91ba06eb1bb06ea1bb46f01bb86ef1bc46f21bd06f51bdc6f31be06fb1bd86fa1bf06f91bf87011bf470214e4261fffc6ff1c007081c0c7041c187071c287051c2c70d1c307091c3c7101c487111c387151c507131c5c7161c6471b1c6071c1c6871dfffc71e1c8c71f1c847201c887251c9872a1c9c7241ca07291cac72c1cb472f1cc47301cd07351cb87321ccc7361cdc73a1cec7381ce473c1cfc73d1d0053a09887421cf87431d047441d147471d287461d207491d2c74dfffc74c1d3c74e1d407521d507531d447551d587581d5c762fffc7591d6c75a1d7075d1d7875f1d807651d8c7611d9c7641da07661da476a1dac76c1dbc7701dc876e1dc476d1dd07731dd87751df07771de07791de877d1dec78014ec264fffc77e1e0877f1e047831e107861e1c7881e147891e2878b1e3c78c1e4478d1e387921e4c7941e587901e707951e6079afffc7971e6479b1e7479f1e8079e1e847a21e907a61e8c7a51ea07aa1ea47ab1eb47a71eb07ae1ebc7b01ec87b11ecc7b41ed47b61ee07ba1edc7bb1ee47bd1ef853d0997fff1f007bc1f0c7c51f047c41f187c71f287c21f207cf1efc7c91f2c7cc1f347d21f407ce1f447d31f547d81f507d7fffc7d61f687d91f6c7dc1f747df1f787e11f887e31f807e41f947e61fa87ec1fac7e81fb47e71fa47ee1fbc7f01fc87f71fc47f41fd47f31fd87f81fe87fb1ff47f914fc266fffc80720008061ff88042014808202480a203080d204880b2038815203c810204488c222c88e22348902244892223c89622608952250893fffc897226889b227089f22648a0229c89e228489d228c8a222988ab22908a822a88a922bc8ac22b48ae22c08b122cc8b422d48b622c88b71ff0528093ffff22e08b922e88bd22ec8bc22f88bf23048c2230c8c423148c6232c8c723208c923288cc23348d023388d2233c8d5fffc8d1234c8d423588d823748dc23688de235c8e023848d9237c8e223948e323908e923a08e623a88e723ac8ed23b08ee23bc8f223c08f123e48f323dc8f523ec81314f826923d3fff23e08fc23f88fd23e8901240090623fc90324089042414907242490b242090a243890c2450910244890d246bfff244c90f245c91d2454918245891c246c91f248c91e246492024849222490927249492624a092924b492a24ac92e24bc93024c493324d093524c893724d8938205053c09bbfff24e493b24f093d24e893f24f89412518944250894025249432514948253094d252c951253894a253c953254095225509582564955fffc956255c95a256c95f257095d258c961259095e2580966259496925a096725a896e25ac96c25bc96d25c497225c097325d497425e497b25dc8191500267fffc97c25d8978260097a25f898d25fc9822604985260c9842618987262098a262c98c262498e263c990264c994264bfff26449952658997266899b266499c268499d26789a226809a326909a5267c9a6269c9a826b49ac26a89a926c09ab26bc9ae26c89b426c49b526d89b726e49bd205c54209c09b8fffc9bc26f89bb26e89bf27049c027089c6270c9c827109c9272c9c5271c9cc27289d1273c9d027489d527349d3fffc9d727509d627609da27749d9276c9dc278c9e027909df27789e127889e5279c9e827b09e627a89ed27ac9ef27c49ee27c89f527cc9f027dc9f627e09f427e8816151c26f27e49fbfffc9fc27f49ff28049fe2800a02281ca032814a092818a0f282ca0a2820a112830a0d2838a102848a152850a16285ffff284ca182868a19286ca1d2884a1e2880a1c288ca282888a2a2890a2628b0a25289ca2d28aca2f28c0a3228a4a2e28c4a3528e0a3628cca3428dca3b207c54609b7fff28e4a3c28f4a3e28fca412918a402908a44290ca472920a452928a492930a4b2948a4d2940a4f2938a512958a532953fff2964a572960a5b297ca5c2968a652978a602974a612988a64298ca66299ca6b29a0a6929a8a6c29b4a7229bca7129cca7429d8a6e29d4a7729e4a7829f0818152427129f7fff29e8a7b29fca7e2a00a812a08a832a30a852a10a862a1ca892a20a8f2a38a8d2a40a932a44a952a5ca992a48a942a58a9efffca9b2a70a9a2a74a9f2a60aa22a80aa12a90aa32aa0aa72a94aa92aa8aab2ab8aac2ab4ab12abcab22ac0ab32adcab42ad8ab52ae0ab92ae8abb208454809c8abf2af0abefffcabd2b08ac42b0cac52b18ac72b20aca2b2cacc2b24acd2d90b652d9cb682da4b662da8b6b2db4b6cfffcb6e2dbcb712dc8b702dd0b792ddcb752dd8b732de0b7e2decb7d2dfcb802df0b852de8b832e04b822e18b842e1cb882e2cb892e30b8a2e58b8e2e44b8d2b3882415302732e53fff2e4cb952e3cb982e40b922e64b972e68b9c2e6cb9d2e7cba02e94b9e2e84ba22e98ba32e90ba72ea0bac2eb4baa2ea7fff2eacbaf2ec8bae2eccbb02ec4bb42ed4bb82edcbba2ed8bb92ef0bbb2ef4bbf2ef8bc02f0cbc52f08bc12f1cbc62f20bc92f28bc42f30bcb2f34acf206c54d09d0bce2f47fff2f40bd32f50bcf2f48bd82f58bd52f68bd72f64bdb2f70be02f78be52f7cbdd2f84be72f88be32f98be8fffcbe42fa4beb2fb0bea2fbcbf02fb8bed2fc4bf22fd0bf32fd8bf52fe0bf72fe8bfc2fe4c012fecbfd3000bfe301cbff3008c033010c05302cc0c3020c062b4482315282763028c09303cc0dfffcc0e3044c143040c12304cc153058c1b305cc1a3060c1c3064c1e3080c1f3084c1d308cc243097fff3088c273098c2830a4c2a30b0c2b30b8c3130b4c2f30ccc3230d4c3030d0c3830e4c3630dcc3d30e8c3c30f8c3b3104c403108c3f310cc46311cc453110ad0208054b09e3fff3120c4b3124c4a313cc4c3134c4e314cc513140c523150c573154c583158c593168c61316cc5d317cc623170c603178c63fffcc663194c6431a0c6f31b4c6731a4c7431c0c6a31acc7731c8c7531e0c6e31b0c7131ccc7d31d8c7a31ecc7c31e4c803210c7f31f8c813208c832b488221540277fffcc86321cc883214c8b3224c8a3238c8c3234c913240c923258c8f324cc953250c983268c99325cc9b3274c9f3270c9e3280ca13288ca8fffcca6328cca53290ca732a8ca932b4cac32b8cab32cccaf32c0cb132e4cb532d0cb232e8cb632eccb732e0cbe32f0cc232f4cc032fcad31ffc5260937fff3304cc43314cc33318ccb331cccf3330cc83324cd03328cce3334cd23358cd13350cd5335ccd9334ccda3360cddfffccdb3370cde3380ce1337cce2338cce4339cce53398ce833a4ced33accea33bccec33d0cf033b8cf333c4cf533d8cf233dccf933e0cfa33eccfd33fccfc2b54825153c27c33fbfff3400d013408d03341cd053430d043418d093420d0b3440d0a3438d133434d0f3444d173450d123464d153458d1c3460d1b347bfff3468d213480d1f3474d22348cd253490d293498d2834bcd2a349cd2b34b4d3234b8d3334b0d3434c0d3534c4d3634e4d3834dcd3d34ecadd206854109a3fff1544d3a34f0d3f34f8d413500d42351cd453510d433520d4a3524d463530d4e352cd51353cd4d354cd523554d5035605553553fff3564d57356cd5a3558d5e3570d62357cd613580d5d358cd6535a4d66359cd683590d6b35a8d6c35bcd7035b4d7235c4d7535ccd7435b8d762b7c826155827dfffcd7935dcd7835e8d7c35ecd7e35f4d7f3600d813608d833614d843618d873624d883628d8b3634d8e3644d8f3633fff3648d903654d933650d973658d99366cd9c3660d9a3678d9d3694da0367cda43684da23698da3369cdaf36a4da836acdb136b0dad36c8db736b8db636e4ad420ac55209e7fff36ccdbd36ecdba2b84db836f8dbc36fcdc13700dc23710dc63714dc3371cdc93748dd13728e3e38fce433900e3dfffce422b88e41372cdb03910e46391ce483914e4a3924e4d3940e4c392ce4f3938e513950e56394ce523954e57396ce5c3960e5a3964e5d3978e5f3980dd32b78828155027b398bfff3994e613990e6339a8e66399ce6c39a4e6b39a0e7239b4e6e39c4e6f39cce7039d0e7539d8e7839e4e7739e8e7bfffce7c39f8e803a04e7f3a14e8239f4e843a34e833a24e873a20e863a2ce8f3a28e913a30e8e3a50e953a58e903a60e933a5ce923a68e993a70e9b3720ae420a455709f8e9d3a7cea03a93fff3a94e9e3a84ea33a88ea73aa0ea93a98ead3aaceac3ac0eaa3ab8eb23ae4eaf3ad8eb13acceb43adceba3ae3fff3aecebf3ad4ebd3af8ec13b0cec53b08ec43af0ec73b00ec93b18ec83b2cecc3b34ed23b38ed03b3ced13b4ced63b54eca3b5ced43b64dd42b8c82c154c27a3b63fff3b74eda3b6cee23b94edc3b78edf3b80ee43b9cee13b98ee93bb0ee33ba0eed3bb8eea3bbcef03bacef13bd4ef4fffcef83bd8ef73bc8ef33be4efa3bf8efc3bf4f003becf013bfcf023c10f033c18f073c20f0a3c2cf053c24f0c3c34f0e3c3cf133c44f103c54f173754ae820a85610a23fff3c64f123c58f143c60f1a3c6cf1d3c7cf1e3c70f203c84f263c90f273c88f233ca0f253ca4f2b3ca8f2d3cb0f303cc8f2f3cbbfff3cc4f333cd0f353cd8f373ce0f393ce8f3b3d00f423cf0f3f3d04f3d3cf8f443d0cf453d18f473d4cf483d24f4c3d28f4e3d34f4b3d3cdd62b988271538275fffcf503d44f542b80f573d58f583d54f523d64f5b3d80f5d3d68f5c3d7cf633d78f613d88f643d94f683d9cf663db3fff2b94f693da8f6b3db4f6f3db8f703dc8f743dc4f733ddcf753decf763de0f793df8f7a3df0f7d3e08f7f3e00f833e04f853e1cf843e18f883e30f8a375cae720b85630a2bfff3e24f8b3e3cf8e3e40f8d3e44f923e4cf943e54f973e58f9b3e64f983e70f9f3e74f9a3e78fa13e8cfa03e88fa4fffcfa73e94fab3e98fa83ec4fa93ea8fac3eb8fad3ebcfb23ec0fb43ed4fb33edcfbc3eecfb83ee4fb63ef8fba3f08fc33efcfbd3f14fc03f04fc43f18ddc2bb482d1588289fffcfc73f20fc93f28fcb3f34fcf3f38fcc3f44fd03f4cfd23f50fd53f58fd73f60fdd3f70fde3f64fda3f6cfe13f93fff3f88fe03f8cfdf3f94fe63fa0fed3fbcfeb3fa4fe73fa8fec3fb8ff33fc4ff63fc8ff03fd4ff73fe0ff43fe4ffa3fecffd3ffcffc3ff9000400d0013774ae920bc5640a2ffff4008dd940150044019008402500a401d00f402d00c403501340450104039012405101540590174061019406d01c376101dfffd01a40790204085024407d022408d025409902740a902840a502d40b103140b903240cd02b40bd03440c103640dd03840d503940e903c40f4dda2bb883a15a4290410bfff377903b410103e40fd041410d04441150464121049413104a411d04b413504e413d051414d054415d0524157fff4164de04159050416105b418105a417505f4171062417906441ad0614195066418d06741a506841c106e41a906c41bd07141d907241cd07541d106d3788a8a20c05660a35077fffd07941f107841e907b41f507f41f908042050824219084420d087421508f42210954225090426109242450934251099425ffff426909b425909c42750a0427d09e42850a2428d0a442ad1164461117446511a446d11e447112144751234481127447d12444a112642b0ddb2bac8321564280fffd122200512944a912544ad12d44bd12c44c913644c113444dd13144d513344e113944e913b44f913f44f1140450483b450914344f5147fffd145451914a451114d452114c452d14f45411534539151454915945511564555157456115c456915b457515e4589165458d08b36a8ad6200c52a094515f4587fff4581166459d16845c116945a916b45bd16c45b516e45c517245d917445cd17c45d517745e517845e917b460117d45fbfff46091814611183461d1864621189462918c461518b463918d464118f46491914659194464d1974655198466519b467119d467d1a242b8ddf2be4833156828142b51a0fffd1a1468d1a446791a746951a646ad1a946b51b446b11a846a91b046c51ae46bd1b246cd1ba46dd1b846dbfff46f51be42c51b947051bc46ed1c246fd1c4470d1c047311c647151c847251c7472d1ce47291cd474d1cf47511d147491de47551d6475d1d947610aa37b4aea20f85650a311da4773fff47811dd47891db477d1e5478d1e147911e6479d1e847a91e947b11ed47bd1ee47c11f147d11f347dd1f2fffd1f647d51f847f520247e91fb47f91f947fd1fc4805204480d2054801208481d20b483920d482520a483120f484d21148412144859212485521a42c8de42bb083c159c28e2bc3fff486521748712184875226487921b487d222489d220488d224489522848a522a48b922b48b523048b122f48e7fff2be923348d123148c923748d923848ed23d48d524148fd23e48e92434909247491524b492124449192494931240493524a4945250493924f49610af37b0afb20f45680a3ffff494d2544949259495525a496d25e495925c497d26149752624999263499d260499526849a526b499126c49b5270fffd26a49b926f49c527749cd27449d527649e127949e927b49f127d49f92824a052864a212804a2527f4a152844a1d2834a2928b4a3128f4a4528e42c0dee2bf084015a82914a51292fffcde14a4d2954a592974a6529a4a612904a7529c4a6d29f4a8d29e4a812a24a852a44ab52b04a952a74abbfff37c52ac4a992af4aad2aa4aa52b14ac92b44ad52b64ae12b34ae52b74aed2be4ae92bd4b012bc4afd2c14b152c24b212c44b192ca4b1d2c94b310b437c0afd210456c0a4ffff2b00ad72bbcaf12bf8b002be0aff2bc8af32c04b022c0cb042c14b082c18b132c2cb142c24b0c2c54b172c68b16fffcb182c64b072bd0ada2b04aa62a2ca702954a3a287ca0427a49ce26cc99825f4962251c92c24448f6236c8c022952cb4b392d24b352d04b4d2cf42d8df32c7083f15b42944b552d44b452d74b612d94b6d2d64b6bfff4b712dd4b7d2e14b892e34b912e04b952e64ba52e84ba92e74bbd2eb4bb3fff4bb52ee4bc92f14bcd2f04bd52f64bd12f74be92fb4be12fc4bf92ff4bf53004c053034c113024c313064c153094c1d30a4c3930d4c2130f4c4d0b537d0b1b211056b0a493124c41311fffd30b4c553164c613174c6d3194c7931f4c6931d4c713204c8d3214c913224ca13254c993274cb132afffd3294cc132b4ccd3364cc93314cf133b4cd13374ce13354cf533f4ce533e4ce93404d0d3414d093454d113464d353474d393494d413f04d3d34842dcdef2c7884315cc29afffd0a54d453f44fbd3f14fcd3f54fd93f84fc93f74fe53fb4ff54004ff14014fe93fe50153ff500d40650094045025407502140a42e7fff502d40c503940d503d4125045410504d4145059415505d41d5061419506d41c507941f50854225091426508141a508d42b4d4d0a63730af6207454409affff5095428509d42950b942a50b542c50c143350bd43150d143250d543750e543650e943850f5440510543b50f14455109443fffd43e511144750fd44a51314485119449513544b513944f5145450514d4525155454515d456516145a516545d517145b517d462517935442f8df52c7484615bc2965183fff42e1461518d464519d46651a546551a146c51a946b51b546e51c147151d146f51dd47251cd47551e147951effff51e90ba51f147651f548351f948051fd481520948452194875221485522548b523148a523548e5241493523d492524549a5259494525d4984d550c537c8b20211c56e0a57fff4329495526549b527149d527949f52854a052894a5528d4a752994a952ad4a852914aa52b94ac52b54b052bd4b1fffd4b252d94b342a14b752d14b852e54b552e94bb52f14bd52fd4c152f94c353114c053194c253154c753214c953314cb53394ca53494d15341352431cdf62c8484815d829d4d5bfff533d4d453354d353594d753554da53614dc53654dd536d4de537d4e653894e053854e3539d4ec53914e553a935753a3fff53ad4ed53b94e953bd4f153c14f253dd4f353e14f453e94f653f14ff53d54f953f550054114fb53f95025419505540d50954055074d610b337e0b2221245700a5d508fffd359543150b543d510542950d54495115439513545551454595185465517547151f548951b547551a5485528fffd35a548d51e54955245481526549d52954b152b54c552d54b952a54bd53054c953354d553454d953754e153954e953d54fd54354ed53c551135b42ecdfa2c9484c15f42a4fffd53e55015495505542551d545551954c552154a552d551553954d554d5525555557553d5505551556556555a556d55d5571558fffd55f558555e55815655589566559d56855a5563559156a55ad56d55b156e55c156f55cd57155e157255d957755d157955d557b4d710bf3794b0d20d055b0a0935d4d7bfff4dfd35f4df537c4ded37a4de53784ddd3764dd53744dcd3724dc53704dbd36e4db536c4dad36a4da53684df93844e0d381fffd3604d2932f4c512f94b792c34aa128d49c925748f122148191eb47411b5466917f459114944b957c55e957e55fd5815609380429cdce2bd481c150c26afffd34b432136442295804d8558455f5587560d58956155885629586562d58d5645593563958f564158c565559a5653fff43193855649596423134c4d955975671598567559b56655a1569159e567d5a056995a2568d5a5569d5ab56b95a856a95ac56b55af56a55b14e1d0cd37ecb2321085710a63fff432d5b356d138956c15b556c95b656dd5bb56e95b856e55be56f55bc56fd5c157015c457155c357095c857195ca433bfff4e295c757255cc57355cb57415ce57495cf574d5d457555d757695d157595d857655dc576d5df57815de57755e157a95e257915e3579538b433cdfe2ca084a15f82a5fffd38657a138e21155e64e215e957ad5e757b15f057b55ef57cd5f857b95f157d15f557c95f657dd5f957f55fa57ec84ffffd38c57f16004d895fe4e3560258115ff58256085805603581d606581560a582d60c583560f583961158496135841614585561658616194e410d03820b1f21645800a9ffff432538f5869617587161b587561e5881621587d6225895623589162658a562758a962b58a162c58c162d58b962f4e7d0e4fffd63358c563858c963958d163558ed63758e963658f563e591163c5919641591d64959096435921640592964b593164e5945650591539e4330df72ca485015dc29efffd64d593d65259696545b216555b296cb5b256cc5b356ce5b3d6d05b496d45b4d6d15b556db5b5d6dc5b596d85b7bfff5b656dd5b7d6535b696e35b856e85ba96e45ba56e55b9d6eb5b996ee5bb16ed5bc16f15bbd6f35bdd6f25be56e25bd16f65be16f55be96564e810d237e4b3021585830aabfff4e90dfc5bfd6fc5bf96fd5c017015c157025c0d7045c297075c1970e5c2170c5c417095c3570b5c5170f5c557114e87fff38097125c617175c697135c817195c7571c5c6d71e5c8571f5c897235c917285c957265c9d7295cad72a5cb572c5cc17355cc972e595d3a34354e0c2cbc85a16042a85977fff59717345ccd7385cbd7365cf173a5cdd73d5cf97395cfd73b5d017445d057485d0d7465d097455d297495d1d65f5d2ffff598574f5d3974d5d417515d497545d4d7555d597585d697575d6d75c5d7d7595d757615d797605d897655d8d7665dad7645da165e4e890d137fcb2621345740a6ffff59817695da976c5db96625dbd7705dc576d5dd17725dcd7765dd577a5ddd7785de577d5df977c5dfd7805ded784fffd66359957815e197835e157885e2978b5e317875e3578f5e2578e5e457925e517905e4d7955e597975e657985e6979b5e7179e5e857a459913a8435ce012cc885d16102ab5e7ffff5e817a25e8d7a65e957a75ea17a95ead7aa5eb57ac5eb97af5ec17b15ed17b25ed57b65ef57b75ee57b35eed7bf5ef17c1fffd7c05f097ba5f197c55f217c35f257be5f297c75f117cb5f317cd5f457cf5f397d05f597d45f497d55f617d75f657da5f6d6664e450c13798b0f20d855d0a13fff599c8574e497dc5f7d7e15f797e05f897dd5f8d7e45f997e95f957ea5f9d7e85fb57eb5fbd7f05fc97ec5fd57f62173fff59a13945fd17f15fdd7f35fe97fc5fe17f95fed7ff5ff97fd600580260118066015800602180a600d807603180b603580e604d81059e13a54380e072cb885515f02a359ebfff603d8174e9d81160518126059818605581d6065820606d81f607981a60718256085822609d828609982360a7fff59c13aa60b582b60a982e60b183060c583260bd83360d183560dd83860e983960d983b610183c611183e6105843610983d6121845611d6794ea50e13824b34216c5820aa4ad8fffd8496118db5613984a612d851614184c613d854613585261598536155857616185c616585b617985d617d8602cd58616189865382ffff618d86661ad869619186e61a186a619d86d61c187161b187261bd87361d187661e987761e187961f587e61ed87f58fd3664234db42b6c80214a4250fffd3a6620187c6205882622588362358876215884622988c6219888622d88e6245893624988f6251896626589762553ac6263fff626989c627589e626d8a2627d8a162818a462958a6629d8a9628d8a862b18aa62b58ae62bd8b262c58b062cd8b562d98b462e56774ead0d337f4b24212c5720a67fff62f18b743513ae62e90d662e18bb62f58be62fd8c063158c2630d8c1632d8c963298cf63318cd63458d463398d043898d2fffd8d5635908e63613b1635d8d363658e463698db63718e5639d8e663758eb63a18ec66859a2668d8ea66919a5669d9aa66998e959f13ad4360e052cb085315e82a166a18effffd9ab66a59ac66bd9ae66c99ad66c59b066d19b366e19b566f19bd66d99bf67119be67019c367099c1671ffff63b59c567199cc67259cb67219ca673d9cd67459ce67619d367659da67419de675d9dc67759db677d9e167899e767919e367959e663b967d4eed0e33828b31216057f0a993b959b7fff67818f067a19e967a99f267b99eb67b19f467dd9f667cd9f567e19fc67eda0367f59f967e9a0167fda0563c7fff4ebd68168019fe6825a0d6839a07683da026845a136811a066849a146841a166861a176855a1b6865a1e6869a1c687da2c68758fb59fd3b34394e0e2ccc85f16182ad5a03fff68818f463cda2168a5a226891a2868b9a2a68b5a2b68c1a2f68c9a3468cda3168d9a3568e1a3768e5a3c68effff63d98f259a5a3a68f5a4368fda44691da456919a48692da4a6925a516935a4c693da4e6941a52694da546959a576955a5a697da5e63d567e4ef50e63848b3821805870abbfff63dda605a0d8f8698da616961a646995a686989a6669a5a6769b1a6e69c5a6a69ada6f69c1a7269b5a7369e5a75fffd8fa5a15a7a63e5a7b69f5a7f69f9a816a01a826a0da7c6a15a876a19a886a2da846a25a8a6a31a8d6a41a8e6a5da946a61c956a558fd59ed3bc43b0e0d2cd886116202af63f90da6a65a9afffda966a75a9b6a79aa06a7da9c6a89aa76a8daa16aa5aa66a91aa56aa1aab6abdab06addab36ac50e7fffdab46405ab26ad5ab86ad9ab96ae9abb6af5abf6af9abc6b09ac36b01ac66b11aca6b05acf6b31acd6b2dad06b49f716b45ace640d6824ee90ea383cb3b21885890ac3fff37a10bd6b518ff6b4dad56b59ad86b6dade6b65ada6b71ad76b75adf6ba1ae76b85ae66b95ae96ba9aeb6bb9aec3845aed43b7fff6409aef6bc1af36bd9af16c09af56bc9afa6be5ae06b15aaa6a3da746965a3e688da0867b59d266ddaf46bddb006c0590459ad39542f0de32c28831156027f5a4ffff6401afb6415af86bf1b046c0db056c19b086c1db0b6c25b0a6c39b106c31b0d6c3db116c51b166c4db126c5ffff5a119076429b156c79b1c6c6db206c89b1d6c95b216c7db2a6c99b236c9db2c6ca1b246ca5b2d6cbdf5571e9f576cd9f53725db3864216924ef90eb3854b3a218c58a0ac56946ce53c1fffdb2b6ce9b376cedb3f6cf5b3e6d05b406cf1b426d0db446d15b466d1db586d31b516d49c7c71edf5d4f03fff5a19b546d4db576d65c7f6d55b5671f5c7e721dc807205c837225c827215c8a7211f707221c8d7e25f6f7d51c867db9c8b6d6d9095a553c443a0e1b2cf086916402b7fffd9066d79b606d89c8e6d69b6c723dc8c7241c987259c9a7265c9d7dc9c9b7279ca07271c9f7de1f567e29f8c7e2d90c728db5dfffdb5f6d8db5c7289b6d7291ca8729dca57299ca97285caa72adcb572d9f937e35cb072c9f907dd5f5a72c5fda732db6e643566c4e690c337a8b1120e055f0a19cb3fffdb616dc5cb472ddcb872e5cba72edcbd72f9cbc72fdcc07309fae7305cc37eadcc57331fa87e9dfa67e95fa46dcbfff6dbdcc47319cce7335cd3733dcd27345cd47341cd77361ce67f71cd67355fdd7f6dfdf739dcd97e39f737d61ce97ea5cf06dc191b5a593bf43a4e102cdc85e16142ac643d0ee6dd1b756dd9b73fffdcdc7369b7a7381cdb7375cde7385ce8737dcea73adcf173b9cec73bdcf273cdcf473e3fff43d190b6d29ced6dddb786de5b7c73e5cf573ddcfc73d9cfa73edd037405d027411d05741dd06742dd0d7421d0e7431fde7429b7d644d6974f090fc388cb3921c45980afffff384d3c75a6191164419506d2db646d25d0f6dedd117441d127425d15744dd1d7451d1c7479d207459d1f7485d23fffce1464693c559cd90e6df98de6e1db887491b8a7499d2274a1d297495d2a749dd2b74b1d2d74b9d3074bdd3874c5d377fddd396e2591d5a653c643bce162cf4864162c2b2fffd91e647db326cc5b306dfdb2e6e2db8c6e35b906e45b8e6e49b8f6e69b936e51b956e5dba26e8dba56e91ba66e9ffff6ea59216481b966efdba86eb1b986e01b656d35b356c69aff6b91ac96ab9a9369e1a5d6909a2768319f167599bb74c9fe474e9bab65516ae4f0d100389cb4a21d459c0b0dd3b6497fff74fdd427501d3c74f5d3e750dd447519d41751dd457529ff87525d4c7f85d487fd5ff67ff1ff98046013fffdd52649dd4b7559d537555d547561d577565d5a756dd5c7575d5e8185d627e3e0107fe9fe0757dfaa898df747d65d618055d606ef596c5a6d3c843c8e192d0086716382b56daffff436db686d9db666e05b996ea9b9d6eb5b826ec1bb16eb9bb36ee5baf6ed5bb26f29bc06f09bc16ef9bc56f0ffff6f110de6f19bc76f21bc96eddb9c6e0db696d39b336c61afd6b89ac76ab1a9169d9a5b6901a2568299ef67519b988b20147591bcd647169c4f250f0385cb3e219458c0acffff6491398631dd6f759566a6e7dd6675c1d71758dd6875b5d6e759dfff75c9d73804a016805e02f80ba02d80b202bfffdd755a1d3936489bd875d1d7a6549d7675e1d7980c1d7775f5d7b818dd8876fa0187fedfe2768dfac7e45f767d6dd7c80cdd8b6f3d9355a693cb43ece222d24870165c2befffd6b25a79bd97605d7e7629d7f7639d807631d8d7625d90763dd917659d92764dd94765dd997655d9a7661da4783ffff5a7568d6f2dd9e7671d9b7695da6769dda876a9da97769dac76b5d9d7609d697539d337461cfd7389cc772b1c918ace06276adbf564a169f4f510fd3890b4b21c85990b01659fffd396648d92664a5d846f31bce6f45daf6f49db076d1d1776b9db676c5db576cddb776c9dc276fddc07711f7764e3fff6f4139c59bd9126f698df6f71bdb7535db8767ddc37715db976e9d837705dc6771ddc87725dcb7735dcc7729dcf8335dce6f819535a853ca43c4e182cfc86616342b45a8bfff64e9be17741bde6f75dd1774ddd4776ddd97779fbf7771fc17f25fc07f1dfc67f15fc47f0dfc28926248891d936fffd6897039bdf6f8dddf7781ddd7d79de1778e0657791f9477d20647f96031806e000892a2987ebe2627de62328935fca7789bf364b16a04f350f73878b4221b05930aebfff4f4196b6ed1bf45a9195577a9de77795de87799dd277a5def77b9deb77b1df577e226477ddf5c88ba26588b62684f57fff64c166e77b59377755be66f89dfa77d9df977f5df077eddfc77fde00780df7a77fa27d88bdf5f89b225188da2808199e116f959395a8d3cc43cce1a2d04868163c2b67813fff7805e027859e127841e138069e18819de147ff6069833a0e88a0e0d383420d189fe0d483a629b8a1e2b48ba7fff7855e177865e1a78ade1b7871e1d7d81f7b78aa0cf7e55fb07f2e0687f9a03580720018ad62998a0a26789322318baa0d578b5bf965b56ad4f5d0fe3894b4c21cc59a0b07fff5a9993c703d93b6f55e086fa1c107819e056fd9e1e7889e2f78b229d787de3178c22b978b9e338a8a2eb89fa2ec5abffff6e1995764a9be96fe1bb66fdde2078d5e2478d9e3278d1e457921e96792e2ed7da22b68a72281899a24b88c22bd83a9e60704996f5a953ce43d4e1c2d0c86a16442b8fffd95164f9c0081adbd77b3a03680ca098825de4e826e09c826609a8bba09d827e09e8a6a2b78c223078c1a3058c13fff655993f6ff1c117e59fe7800a0377ec5fcc83b20d280760d780e206e8ae20478bbe07d8af229e8a1a26b89422358c360a179fdc1565616b34f5910138a0b4f21d859d0b13fff64619152b653636f9de097885be47895e236fb1e4a7919e6279ee31f8a85e637e4a3218c923238c8a3258c82355fffd96e70659166facadc79f13676fede497985e97799deb17d85f7c7e5e3098c3a2f27eb62bf8a9228989ba25388e23288361ee86ff59405ac13d843fce262d34874166c2c2fffd97165c1c147059c4678dde0a78e1e2678e9c1778f1f648c41fb28d5a35e7f35fc88d6e3298d663588d5e35f8d6bfff6565bfe704d92b7061e7e6ee9e64791de7d7a61f7f7ac9f9a8d75fd08c9e30a8bc5fb58aee2a08a1626a893e2348dc606c7acdc4865d16b14f6910238a4b4e21dc59e0b17fff4f6594164b5e397e0dbed7935e657f51e667a01f9e814e052814605080d204e813604c812e04a812604883b6046fffde994ec19426569c2b8289eb47b35e4c78ee0eb835a0b2828207c81aa04f80e60197ff9fe37f39fb37e61f7d7d8a372840dee771259755ad53dc440ce2a2d40878167c2c65ad3fff656db486d41e5464b9e4f7945e507949e557ee5fe88d19feb8d123438c31fe98d0233f8cfa33d8cf233b8cebfff711593159c5ecc64f5e077a15b9e78f5e6983ba0b4794e3738d7207e8c9a30b8bc20ef8aea29f8a12269893a2338d0610479a1c2965716b64f6d10438acb5121e45a00b1ffff706995d70720b882da06d82ce0a382d60b982920b782ea2da82ee2d88b5e2d68b562d48b4e2d28b462d08b3e2ce65d9feffffdc1f711201e829605481be0f381fe16f836a0bc8dc23618d0a32b8c462f5800e2c08a9628a89be25488e62db8415ed170a995f5a213b54370e032ca885115e029f6e87fff6fc1bd46f4dbee6e6dbef7089bff700dc237005c2c7079c2d70c5c2e70c9bfa7129c47712dc4c7141c4f717ffff7135c2f706dc046fa9bd66ee1ba06e15b6a6d3db346c65afe6b8dac86ab5a9269dda5c6905a26682d9f067559ba8dd21717a11c4e650d6b74f7910538b0b5221e85a10b213b470cd95e70d9e6a79affff782de6c79b602179be01f8bda39780963758e523768e4a3918e4238f8e3a38d8e3238b7185c51fffd3977b3d94479c5e567ba5e9a7ad60bd841e0808dde3608d1632a8c3e2f38b662be8a8e28889b625288de39585cde8170d19615a2d3b24364e002c9c84e15d429c70e8b53fffde41795de6e79c1e9f7a6de9d7a71ea27a79ea37b49ea17a81ed57b51ed37c21eeb7b41f057c11f037c0bfff2d15c527bb1ed67ad9ea57a0de747969e3f789de0c77c5dd676edda07615d6a753dd347465cfe738dcc872b5c928dee1707c1dc6064bd6b94f8110738b8b5521f05a30b2bfff700968a651de828029ed97b5ded88019eda80120c082fe0db83c60f2841a0f083da109842210c84f213b84ea139fffdeba5a319607015e7585d1edc7ba9e5c84360f583760c2829e08181c605680ee0208015fea7f3dfb47e65f7e7d8e37884f9f0671919725ae13dd4418e2d2d5087b16882c97153fff7901e7279dde897a3de737a35e877a19e8a7a2de887a39ea47a99f267ae5f097c8df227c85f207c7df1e7c75c63fffdf0a7bb5edb7addeaa7a31e76796de3e78a1e0d77c9dd776f1da17619d6b7541d357469cff7391cc972b9c938d1e13d7c91c5565cd6a84f3d0f63874b4421ac5920ae7fff70193df820e08282120878216086822608c822208a8de63968bd237a8ebe3938eb63ac8eae3aa8ea63a88e9e3a6fffe03a4ede07070d6055829a08b82fa0dc842e0f485063998df63638d2232c8c4a2f78b722c18a9a28b89c225588ea3b485c9f0b71899775ae93e14420e2f2d5887d16902cbfffde437909ead7961e797a45ea77aa1ea97ab1eab7afdebe7af5ebc7aedef07b01eb87cf9f257cf1f3b7ce9f397ce3fff7c9df0c7bbdedf7b05eaf7a41e787965e4478a5e0e77cddd876f5da2761dd6c7545d36746dd007395cca72bdc948eba1107cf5c6565f56be4f9510c38ccb5a22045a80b3d8e36389bbbfffd32d6ef1e927a55e937a5203c810243b8ec237c90e243790da43590d243390ca43190c242f90ba42dfffd97870dd8e0701dec87bc532e7c35f28843a13f8ec63988dfa3628d2632e8c4e2f88b762c28a9e28c89c625688ee43985d5f42719d9465af13e34428e312d6087f16982cd5a9ffff714df2a65f1c587b0df2c7cae05782363648cb63b3900e40290064008ffe3fe8ff63fc8fee3fa8fe63f88fdd945fffdc6859d5c0c7b19ef290e9f0f7d0610f850a3b78e723818d9a34b8cc23158bea2df8b122a98a3a273896223d90121787cb9c5665e56aa4f450f8387cb4621b45940aeffff8365c69842a0f785de11185e61768f4a17a8e6a3cf8f3a3b28f323cb8f2a3c98f223c78f1a3c58f123c38f0a3c1fffe05b70f2072837a0c182a243d83e6407844a1448ed639b8e023658d2a32f8c522f98b7a2c38aa228d89ca25788f23d185edf4371a997a5af53e4442ce322d64880169c2ce71b3fff70e1ef37b0a0767bddef47bba11483e2163858a161858215f857a15d857215b856a1598562157855a1558553fff7cbdc3b7075edd7bd617c7c46146797a11383ea0df83120a9823a073816203d808a0077fb1fd17ed9f9b7e01f658dfe1657d15c6d65f96bb4f8910938c0b5721f85a50b3169070c3fff70f5c3982b1e5f7976130830e12e84b612c84ae12a84a6128849e1268496124848e1228486120847e11efffdc595a39f0e7021f3085f6164850db84845a0fb83820c582aa08f81d205980fa0238021fed7f49fb77e71f817d9a43c84bdf4071ad9485afd3e64434e342d6c88216a42d0fffcdcf7029ede70260e27b89ee07b864088eda3cd923248b922a4899222487921a43e9212483920a481920247f91fbfff7ca5c3e7080dcd7b25ef890fdee390261408f423b88e763828d9e34c8cc63168bee2e08b162aa8a3e274896623e92161157cfdc6665956c24fa511038dcb5e22145ac0b4d9817cb7fff7d11ef98245f48853214b852a1498522147865e145865617e864e1928646190863e18e863618c862e18afffdf326591efc7b91f108606166853e13184660fe838e0c882b609281de05c8106026802dff07f55fba7e7df847da64058661f4671c597b5b053e8443ce362d7488416ac2d2fffd96671b9c737c4a0fd7d1de7a8f4e423908a421908241f907a41d907241b906a4199062417905a4159052413904bfff65fdf1470864906fc9efa9101ec4902a19c8f523b98e7a3838da234d8cca3178bf22e18b1a2ab8a42275896a23f90921347d29c7265896c04f9d10e38d4b5c220c5aa0b47fff6fc59147b29eae831dec5916e45a9166458915e4569156454914e4529146450913e44e913644c912e44a91264487d31c577c4ffff92359197ac24449096406860a3d88ef63a28e1e36c8d463368c6e3008b962ca8abe29489e625e890e45f8665ef6709594a59d139b4308de92c4083715782856321c407c623f3fffe1187c563ef8fba3ed8fb23eb8faa3e98fa23e78f9a3e58f923e38f8a3e18f823df8f7a3dd8f73fff7ccdc3f631248e7bee45c9106426902e1968f563ba8e7e3848da634e8cce3188bf62e28b1e2ac8a46276896e2408fc217f7d2dc6f65256c34fa911138e0b5f22185ad0b53fff64cdc0b596216a85a5ee5859e1b7860219486d21b386ca1b186c21af86ba1ad86b21ab86aa1a986a21a7869a1a566016a971d1f17fffe19d861216b853a133846a0ff83920c982ba09381e205d810a0278031ff17f59fbb7e81f857daa49186d5ee67035934596d38242a4dd02bdc81e151426cfffdc5a71c215086161ba7bfa1b8874a1b686ee1cf873a1cd87321cb872a1c987221c7871a1c587121c3870a1c18703fff716dc427c5a1b9866a18385a214d84ca11783f20e1831a0ab8242075816a03f80920097fb9fd37ee1f9d7e09f6792561d07d25c7565a56c64fb511438ecb6222245b00b5e19e866ffff903a1a0867e48f90a64c693164c4930e4c293064c092fe4be92f64bc92ee4ba92e64b892de4b692d64b4861a1bcfffe1d3924e1359176442909e40c8fc63d68eee3a08e1636a8d3e3348c662fe8b8e2c88ab629289de25c89064c78685f1971059635a3d3b64374e042cac85215e42a0fffdc787d364c97d464ff924a4fd93f24fb93ea4f993e24f793da4f593d24f393ca4f193c24ef93ba4ed93b24eb93abfff7cc64c8709a4967bfe460911642a903e3f48f663be8e8e3888db63528cde31c8c062e68b2e2b08a5627a897e24494061d17d3dc76659d6c44fad11238e4b60221c5ae0b57fff7c6df1a87521f187c21ef87ba1ed87b21eb87aa1e987a21e7879a1e587921e3878a1e187821df877a1dd87721db7d39f34fffe1d586f61a2861e16c8546136846e10083960ca82be09481e605e810e0288035ff27f5dfbc7e85f867dae4cb87c9f1c710d96a5a453b8437ce062cb485415ec2a2653194efffd99d667199b66699996661997665999566519936649991664198f663998d663198b66299896621987661bfff66099686535932645d8fc63858c662ad89061d585a60fd82460257ee5f4d7b85e757825d9d74c5cc57165bed6e0940a1d77d41c7766796c54fb111338e8b6122205af0b5bfff667e22988a2227889a2258892223888a221888221f887a21d887221b886a2198862217885a2158852213884a211fffd98387ce1d986fa1a3862216d854a1378472101839a0cb82c209581ea05f81120298039ff37f61fbd7e89f877db24fe88a9f5271e59a05b1d3ee4454e3c2d8c88a16c42d8fffdf0091ee47a7b1e47891de47691d647491ce47291c647091be46e91b646c91ae46a91a6468919e4669196464918e5007cd64cafffe4947b2e45e910e42890363f28f5e3bc8e863868dae3508cd631a8bfe2e48b262ae8a4e278897624291e61d67bf5c24652d6724e650c0379cb0e20d455c0a0ffff709e4b192c24af92ba4ad92b24ab92aa4a992a24a7929a4a592924a3928a4a1928249f927a49d927249b926a4999411c5c9333fff926247d918a44790b24118fda3db8f023a58e2a36f8d523398c7a3038ba22cd8aca29789f2261891a4b38761f0170a194f59d939d4310deb2c488391580287fffe1f4883a20d883220b882a2098822207881a2058812203880a20188021ff87fa1fd87f21fb87ea1f987e21f787da22bfffe1f5876a1bf869218985ba15384e211d840a0e783320b1825a07b818204580aa00f7fd1fd97ef9fa37e21f6d933a2107cddc5e66156ac4f4d0fa3884b4821bc5960af64e9fffe4e7939a4e593924e3938a4e193824df937a4dd93724db936a4d993624d7935a4d593524d3934a4d193424cf940ffff93364b2925e47c918644690ae4108fd63da8efe3a48e2636e8d4e3388c763028b9e2cc8ac629689ee26089164e8883df3671759845aad3d243e4e202d1c86e16542bc
open Friedland.Binary.PivotSteps
def mask := geometric 9477 9782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n76 := eval% (catRows 9477 (row 13 27 27 P) 76 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n76eq : catRows 9477 (row 13 27 27 P) 76 0 = block0n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block76n76 := eval% (catRows 9477 (row 13 27 27 P) 76 76)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76n76eq : catRows 9477 (row 13 27 27 P) 76 76 = block76n76 := by decide +kernel
def block0n152 := block0n76 + (block76n76 <<< 720252)
theorem block0n152eq : catRows 9477 (row 13 27 27 P) 152 0 = block0n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 0 block0n76 block76n76 block0n76eq block76n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block152n76 := eval% (catRows 9477 (row 13 27 27 P) 76 152)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152n76eq : catRows 9477 (row 13 27 27 P) 76 152 = block152n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block228n77 := eval% (catRows 9477 (row 13 27 27 P) 77 228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block228n77eq : catRows 9477 (row 13 27 27 P) 77 228 = block228n77 := by decide +kernel
def block152n153 := block152n76 + (block228n77 <<< 720252)
theorem block152n153eq : catRows 9477 (row 13 27 27 P) 153 152 = block152n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 152 block152n76 block228n77 block152n76eq block228n77eq
def block0n305 := block0n152 + (block152n153 <<< 1440504)
theorem block0n305eq : catRows 9477 (row 13 27 27 P) 305 0 = block0n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 0 block0n152 block152n153 block0n152eq block152n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block305n76 := eval% (catRows 9477 (row 13 27 27 P) 76 305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block305n76eq : catRows 9477 (row 13 27 27 P) 76 305 = block305n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block381n77 := eval% (catRows 9477 (row 13 27 27 P) 77 381)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block381n77eq : catRows 9477 (row 13 27 27 P) 77 381 = block381n77 := by decide +kernel
def block305n153 := block305n76 + (block381n77 <<< 720252)
theorem block305n153eq : catRows 9477 (row 13 27 27 P) 153 305 = block305n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 305 block305n76 block381n77 block305n76eq block381n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block458n76 := eval% (catRows 9477 (row 13 27 27 P) 76 458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block458n76eq : catRows 9477 (row 13 27 27 P) 76 458 = block458n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block534n77 := eval% (catRows 9477 (row 13 27 27 P) 77 534)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block534n77eq : catRows 9477 (row 13 27 27 P) 77 534 = block534n77 := by decide +kernel
def block458n153 := block458n76 + (block534n77 <<< 720252)
theorem block458n153eq : catRows 9477 (row 13 27 27 P) 153 458 = block458n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 458 block458n76 block534n77 block458n76eq block534n77eq
def block305n306 := block305n153 + (block458n153 <<< 1449981)
theorem block305n306eq : catRows 9477 (row 13 27 27 P) 306 305 = block305n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 305 block305n153 block458n153 block305n153eq block458n153eq
def block0n611 := block0n305 + (block305n306 <<< 2890485)
theorem block0n611eq : catRows 9477 (row 13 27 27 P) 611 0 = block0n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 0 block0n305 block305n306 block0n305eq block305n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block611n76 := eval% (catRows 9477 (row 13 27 27 P) 76 611)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block611n76eq : catRows 9477 (row 13 27 27 P) 76 611 = block611n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block687n76 := eval% (catRows 9477 (row 13 27 27 P) 76 687)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block687n76eq : catRows 9477 (row 13 27 27 P) 76 687 = block687n76 := by decide +kernel
def block611n152 := block611n76 + (block687n76 <<< 720252)
theorem block611n152eq : catRows 9477 (row 13 27 27 P) 152 611 = block611n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 611 block611n76 block687n76 block611n76eq block687n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block763n76 := eval% (catRows 9477 (row 13 27 27 P) 76 763)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block763n76eq : catRows 9477 (row 13 27 27 P) 76 763 = block763n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block839n77 := eval% (catRows 9477 (row 13 27 27 P) 77 839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block839n77eq : catRows 9477 (row 13 27 27 P) 77 839 = block839n77 := by decide +kernel
def block763n153 := block763n76 + (block839n77 <<< 720252)
theorem block763n153eq : catRows 9477 (row 13 27 27 P) 153 763 = block763n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 763 block763n76 block839n77 block763n76eq block839n77eq
def block611n305 := block611n152 + (block763n153 <<< 1440504)
theorem block611n305eq : catRows 9477 (row 13 27 27 P) 305 611 = block611n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 611 block611n152 block763n153 block611n152eq block763n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block916n76 := eval% (catRows 9477 (row 13 27 27 P) 76 916)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block916n76eq : catRows 9477 (row 13 27 27 P) 76 916 = block916n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block992n77 := eval% (catRows 9477 (row 13 27 27 P) 77 992)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block992n77eq : catRows 9477 (row 13 27 27 P) 77 992 = block992n77 := by decide +kernel
def block916n153 := block916n76 + (block992n77 <<< 720252)
theorem block916n153eq : catRows 9477 (row 13 27 27 P) 153 916 = block916n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 916 block916n76 block992n77 block916n76eq block992n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1069n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1069)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1069n76eq : catRows 9477 (row 13 27 27 P) 76 1069 = block1069n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1145n77 := eval% (catRows 9477 (row 13 27 27 P) 77 1145)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1145n77eq : catRows 9477 (row 13 27 27 P) 77 1145 = block1145n77 := by decide +kernel
def block1069n153 := block1069n76 + (block1145n77 <<< 720252)
theorem block1069n153eq : catRows 9477 (row 13 27 27 P) 153 1069 = block1069n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 1069 block1069n76 block1145n77 block1069n76eq block1145n77eq
def block916n306 := block916n153 + (block1069n153 <<< 1449981)
theorem block916n306eq : catRows 9477 (row 13 27 27 P) 306 916 = block916n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 916 block916n153 block1069n153 block916n153eq block1069n153eq
def block611n611 := block611n305 + (block916n306 <<< 2890485)
theorem block611n611eq : catRows 9477 (row 13 27 27 P) 611 611 = block611n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 611 block611n305 block916n306 block611n305eq block916n306eq
def block0n1222 := block0n611 + (block611n611 <<< 5790447)
theorem block0n1222eq : catRows 9477 (row 13 27 27 P) 1222 0 = block0n1222 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 611 0 block0n611 block611n611 block0n611eq block611n611eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1222n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1222n76eq : catRows 9477 (row 13 27 27 P) 76 1222 = block1222n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1298n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1298)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1298n76eq : catRows 9477 (row 13 27 27 P) 76 1298 = block1298n76 := by decide +kernel
def block1222n152 := block1222n76 + (block1298n76 <<< 720252)
theorem block1222n152eq : catRows 9477 (row 13 27 27 P) 152 1222 = block1222n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 1222 block1222n76 block1298n76 block1222n76eq block1298n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1374n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1374)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1374n76eq : catRows 9477 (row 13 27 27 P) 76 1374 = block1374n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1450n77 := eval% (catRows 9477 (row 13 27 27 P) 77 1450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1450n77eq : catRows 9477 (row 13 27 27 P) 77 1450 = block1450n77 := by decide +kernel
def block1374n153 := block1374n76 + (block1450n77 <<< 720252)
theorem block1374n153eq : catRows 9477 (row 13 27 27 P) 153 1374 = block1374n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 1374 block1374n76 block1450n77 block1374n76eq block1450n77eq
def block1222n305 := block1222n152 + (block1374n153 <<< 1440504)
theorem block1222n305eq : catRows 9477 (row 13 27 27 P) 305 1222 = block1222n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 1222 block1222n152 block1374n153 block1222n152eq block1374n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1527n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1527)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1527n76eq : catRows 9477 (row 13 27 27 P) 76 1527 = block1527n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1603n77 := eval% (catRows 9477 (row 13 27 27 P) 77 1603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1603n77eq : catRows 9477 (row 13 27 27 P) 77 1603 = block1603n77 := by decide +kernel
def block1527n153 := block1527n76 + (block1603n77 <<< 720252)
theorem block1527n153eq : catRows 9477 (row 13 27 27 P) 153 1527 = block1527n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 1527 block1527n76 block1603n77 block1527n76eq block1603n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1680n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1680)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1680n76eq : catRows 9477 (row 13 27 27 P) 76 1680 = block1680n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1756n77 := eval% (catRows 9477 (row 13 27 27 P) 77 1756)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1756n77eq : catRows 9477 (row 13 27 27 P) 77 1756 = block1756n77 := by decide +kernel
def block1680n153 := block1680n76 + (block1756n77 <<< 720252)
theorem block1680n153eq : catRows 9477 (row 13 27 27 P) 153 1680 = block1680n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 1680 block1680n76 block1756n77 block1680n76eq block1756n77eq
def block1527n306 := block1527n153 + (block1680n153 <<< 1449981)
theorem block1527n306eq : catRows 9477 (row 13 27 27 P) 306 1527 = block1527n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 1527 block1527n153 block1680n153 block1527n153eq block1680n153eq
def block1222n611 := block1222n305 + (block1527n306 <<< 2890485)
theorem block1222n611eq : catRows 9477 (row 13 27 27 P) 611 1222 = block1222n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 1222 block1222n305 block1527n306 block1222n305eq block1527n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1833n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1833)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1833n76eq : catRows 9477 (row 13 27 27 P) 76 1833 = block1833n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1909n77 := eval% (catRows 9477 (row 13 27 27 P) 77 1909)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1909n77eq : catRows 9477 (row 13 27 27 P) 77 1909 = block1909n77 := by decide +kernel
def block1833n153 := block1833n76 + (block1909n77 <<< 720252)
theorem block1833n153eq : catRows 9477 (row 13 27 27 P) 153 1833 = block1833n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 1833 block1833n76 block1909n77 block1833n76eq block1909n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1986n76 := eval% (catRows 9477 (row 13 27 27 P) 76 1986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1986n76eq : catRows 9477 (row 13 27 27 P) 76 1986 = block1986n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2062n77 := eval% (catRows 9477 (row 13 27 27 P) 77 2062)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2062n77eq : catRows 9477 (row 13 27 27 P) 77 2062 = block2062n77 := by decide +kernel
def block1986n153 := block1986n76 + (block2062n77 <<< 720252)
theorem block1986n153eq : catRows 9477 (row 13 27 27 P) 153 1986 = block1986n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 1986 block1986n76 block2062n77 block1986n76eq block2062n77eq
def block1833n306 := block1833n153 + (block1986n153 <<< 1449981)
theorem block1833n306eq : catRows 9477 (row 13 27 27 P) 306 1833 = block1833n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 1833 block1833n153 block1986n153 block1833n153eq block1986n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2139n76 := eval% (catRows 9477 (row 13 27 27 P) 76 2139)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2139n76eq : catRows 9477 (row 13 27 27 P) 76 2139 = block2139n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2215n77 := eval% (catRows 9477 (row 13 27 27 P) 77 2215)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2215n77eq : catRows 9477 (row 13 27 27 P) 77 2215 = block2215n77 := by decide +kernel
def block2139n153 := block2139n76 + (block2215n77 <<< 720252)
theorem block2139n153eq : catRows 9477 (row 13 27 27 P) 153 2139 = block2139n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 2139 block2139n76 block2215n77 block2139n76eq block2215n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2292n76 := eval% (catRows 9477 (row 13 27 27 P) 76 2292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2292n76eq : catRows 9477 (row 13 27 27 P) 76 2292 = block2292n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2368n77 := eval% (catRows 9477 (row 13 27 27 P) 77 2368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2368n77eq : catRows 9477 (row 13 27 27 P) 77 2368 = block2368n77 := by decide +kernel
def block2292n153 := block2292n76 + (block2368n77 <<< 720252)
theorem block2292n153eq : catRows 9477 (row 13 27 27 P) 153 2292 = block2292n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 2292 block2292n76 block2368n77 block2292n76eq block2368n77eq
def block2139n306 := block2139n153 + (block2292n153 <<< 1449981)
theorem block2139n306eq : catRows 9477 (row 13 27 27 P) 306 2139 = block2139n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 2139 block2139n153 block2292n153 block2139n153eq block2292n153eq
def block1833n612 := block1833n306 + (block2139n306 <<< 2899962)
theorem block1833n612eq : catRows 9477 (row 13 27 27 P) 612 1833 = block1833n612 :=
  PivotSteps.join 9477 (row 13 27 27 P) 306 306 1833 block1833n306 block2139n306 block1833n306eq block2139n306eq
def block1222n1223 := block1222n611 + (block1833n612 <<< 5790447)
theorem block1222n1223eq : catRows 9477 (row 13 27 27 P) 1223 1222 = block1222n1223 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 612 1222 block1222n611 block1833n612 block1222n611eq block1833n612eq
def block0n2445 := block0n1222 + (block1222n1223 <<< 11580894)
theorem block0n2445eq : catRows 9477 (row 13 27 27 P) 2445 0 = block0n2445 :=
  PivotSteps.join 9477 (row 13 27 27 P) 1222 1223 0 block0n1222 block1222n1223 block0n1222eq block1222n1223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2445n76 := eval% (catRows 9477 (row 13 27 27 P) 76 2445)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2445n76eq : catRows 9477 (row 13 27 27 P) 76 2445 = block2445n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2521n76 := eval% (catRows 9477 (row 13 27 27 P) 76 2521)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2521n76eq : catRows 9477 (row 13 27 27 P) 76 2521 = block2521n76 := by decide +kernel
def block2445n152 := block2445n76 + (block2521n76 <<< 720252)
theorem block2445n152eq : catRows 9477 (row 13 27 27 P) 152 2445 = block2445n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 2445 block2445n76 block2521n76 block2445n76eq block2521n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2597n76 := eval% (catRows 9477 (row 13 27 27 P) 76 2597)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2597n76eq : catRows 9477 (row 13 27 27 P) 76 2597 = block2597n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2673n77 := eval% (catRows 9477 (row 13 27 27 P) 77 2673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2673n77eq : catRows 9477 (row 13 27 27 P) 77 2673 = block2673n77 := by decide +kernel
def block2597n153 := block2597n76 + (block2673n77 <<< 720252)
theorem block2597n153eq : catRows 9477 (row 13 27 27 P) 153 2597 = block2597n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 2597 block2597n76 block2673n77 block2597n76eq block2673n77eq
def block2445n305 := block2445n152 + (block2597n153 <<< 1440504)
theorem block2445n305eq : catRows 9477 (row 13 27 27 P) 305 2445 = block2445n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 2445 block2445n152 block2597n153 block2445n152eq block2597n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2750n76 := eval% (catRows 9477 (row 13 27 27 P) 76 2750)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2750n76eq : catRows 9477 (row 13 27 27 P) 76 2750 = block2750n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2826n77 := eval% (catRows 9477 (row 13 27 27 P) 77 2826)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2826n77eq : catRows 9477 (row 13 27 27 P) 77 2826 = block2826n77 := by decide +kernel
def block2750n153 := block2750n76 + (block2826n77 <<< 720252)
theorem block2750n153eq : catRows 9477 (row 13 27 27 P) 153 2750 = block2750n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 2750 block2750n76 block2826n77 block2750n76eq block2826n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2903n76 := eval% (catRows 9477 (row 13 27 27 P) 76 2903)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2903n76eq : catRows 9477 (row 13 27 27 P) 76 2903 = block2903n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2979n77 := eval% (catRows 9477 (row 13 27 27 P) 77 2979)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2979n77eq : catRows 9477 (row 13 27 27 P) 77 2979 = block2979n77 := by decide +kernel
def block2903n153 := block2903n76 + (block2979n77 <<< 720252)
theorem block2903n153eq : catRows 9477 (row 13 27 27 P) 153 2903 = block2903n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 2903 block2903n76 block2979n77 block2903n76eq block2979n77eq
def block2750n306 := block2750n153 + (block2903n153 <<< 1449981)
theorem block2750n306eq : catRows 9477 (row 13 27 27 P) 306 2750 = block2750n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 2750 block2750n153 block2903n153 block2750n153eq block2903n153eq
def block2445n611 := block2445n305 + (block2750n306 <<< 2890485)
theorem block2445n611eq : catRows 9477 (row 13 27 27 P) 611 2445 = block2445n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 2445 block2445n305 block2750n306 block2445n305eq block2750n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3056n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3056)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3056n76eq : catRows 9477 (row 13 27 27 P) 76 3056 = block3056n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3132n77 := eval% (catRows 9477 (row 13 27 27 P) 77 3132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3132n77eq : catRows 9477 (row 13 27 27 P) 77 3132 = block3132n77 := by decide +kernel
def block3056n153 := block3056n76 + (block3132n77 <<< 720252)
theorem block3056n153eq : catRows 9477 (row 13 27 27 P) 153 3056 = block3056n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 3056 block3056n76 block3132n77 block3056n76eq block3132n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3209n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3209)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3209n76eq : catRows 9477 (row 13 27 27 P) 76 3209 = block3209n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3285n77 := eval% (catRows 9477 (row 13 27 27 P) 77 3285)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3285n77eq : catRows 9477 (row 13 27 27 P) 77 3285 = block3285n77 := by decide +kernel
def block3209n153 := block3209n76 + (block3285n77 <<< 720252)
theorem block3209n153eq : catRows 9477 (row 13 27 27 P) 153 3209 = block3209n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 3209 block3209n76 block3285n77 block3209n76eq block3285n77eq
def block3056n306 := block3056n153 + (block3209n153 <<< 1449981)
theorem block3056n306eq : catRows 9477 (row 13 27 27 P) 306 3056 = block3056n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 3056 block3056n153 block3209n153 block3056n153eq block3209n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3362n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3362)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3362n76eq : catRows 9477 (row 13 27 27 P) 76 3362 = block3362n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3438n77 := eval% (catRows 9477 (row 13 27 27 P) 77 3438)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3438n77eq : catRows 9477 (row 13 27 27 P) 77 3438 = block3438n77 := by decide +kernel
def block3362n153 := block3362n76 + (block3438n77 <<< 720252)
theorem block3362n153eq : catRows 9477 (row 13 27 27 P) 153 3362 = block3362n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 3362 block3362n76 block3438n77 block3362n76eq block3438n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3515n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3515)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3515n76eq : catRows 9477 (row 13 27 27 P) 76 3515 = block3515n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3591n77 := eval% (catRows 9477 (row 13 27 27 P) 77 3591)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3591n77eq : catRows 9477 (row 13 27 27 P) 77 3591 = block3591n77 := by decide +kernel
def block3515n153 := block3515n76 + (block3591n77 <<< 720252)
theorem block3515n153eq : catRows 9477 (row 13 27 27 P) 153 3515 = block3515n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 3515 block3515n76 block3591n77 block3515n76eq block3591n77eq
def block3362n306 := block3362n153 + (block3515n153 <<< 1449981)
theorem block3362n306eq : catRows 9477 (row 13 27 27 P) 306 3362 = block3362n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 3362 block3362n153 block3515n153 block3362n153eq block3515n153eq
def block3056n612 := block3056n306 + (block3362n306 <<< 2899962)
theorem block3056n612eq : catRows 9477 (row 13 27 27 P) 612 3056 = block3056n612 :=
  PivotSteps.join 9477 (row 13 27 27 P) 306 306 3056 block3056n306 block3362n306 block3056n306eq block3362n306eq
def block2445n1223 := block2445n611 + (block3056n612 <<< 5790447)
theorem block2445n1223eq : catRows 9477 (row 13 27 27 P) 1223 2445 = block2445n1223 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 612 2445 block2445n611 block3056n612 block2445n611eq block3056n612eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3668n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3668n76eq : catRows 9477 (row 13 27 27 P) 76 3668 = block3668n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3744n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3744)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3744n76eq : catRows 9477 (row 13 27 27 P) 76 3744 = block3744n76 := by decide +kernel
def block3668n152 := block3668n76 + (block3744n76 <<< 720252)
theorem block3668n152eq : catRows 9477 (row 13 27 27 P) 152 3668 = block3668n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 3668 block3668n76 block3744n76 block3668n76eq block3744n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3820n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3820)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3820n76eq : catRows 9477 (row 13 27 27 P) 76 3820 = block3820n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3896n77 := eval% (catRows 9477 (row 13 27 27 P) 77 3896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3896n77eq : catRows 9477 (row 13 27 27 P) 77 3896 = block3896n77 := by decide +kernel
def block3820n153 := block3820n76 + (block3896n77 <<< 720252)
theorem block3820n153eq : catRows 9477 (row 13 27 27 P) 153 3820 = block3820n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 3820 block3820n76 block3896n77 block3820n76eq block3896n77eq
def block3668n305 := block3668n152 + (block3820n153 <<< 1440504)
theorem block3668n305eq : catRows 9477 (row 13 27 27 P) 305 3668 = block3668n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 3668 block3668n152 block3820n153 block3668n152eq block3820n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3973n76 := eval% (catRows 9477 (row 13 27 27 P) 76 3973)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3973n76eq : catRows 9477 (row 13 27 27 P) 76 3973 = block3973n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4049n77 := eval% (catRows 9477 (row 13 27 27 P) 77 4049)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4049n77eq : catRows 9477 (row 13 27 27 P) 77 4049 = block4049n77 := by decide +kernel
def block3973n153 := block3973n76 + (block4049n77 <<< 720252)
theorem block3973n153eq : catRows 9477 (row 13 27 27 P) 153 3973 = block3973n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 3973 block3973n76 block4049n77 block3973n76eq block4049n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4126n76 := eval% (catRows 9477 (row 13 27 27 P) 76 4126)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4126n76eq : catRows 9477 (row 13 27 27 P) 76 4126 = block4126n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4202n77 := eval% (catRows 9477 (row 13 27 27 P) 77 4202)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4202n77eq : catRows 9477 (row 13 27 27 P) 77 4202 = block4202n77 := by decide +kernel
def block4126n153 := block4126n76 + (block4202n77 <<< 720252)
theorem block4126n153eq : catRows 9477 (row 13 27 27 P) 153 4126 = block4126n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 4126 block4126n76 block4202n77 block4126n76eq block4202n77eq
def block3973n306 := block3973n153 + (block4126n153 <<< 1449981)
theorem block3973n306eq : catRows 9477 (row 13 27 27 P) 306 3973 = block3973n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 3973 block3973n153 block4126n153 block3973n153eq block4126n153eq
def block3668n611 := block3668n305 + (block3973n306 <<< 2890485)
theorem block3668n611eq : catRows 9477 (row 13 27 27 P) 611 3668 = block3668n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 3668 block3668n305 block3973n306 block3668n305eq block3973n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4279n76 := eval% (catRows 9477 (row 13 27 27 P) 76 4279)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4279n76eq : catRows 9477 (row 13 27 27 P) 76 4279 = block4279n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4355n77 := eval% (catRows 9477 (row 13 27 27 P) 77 4355)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4355n77eq : catRows 9477 (row 13 27 27 P) 77 4355 = block4355n77 := by decide +kernel
def block4279n153 := block4279n76 + (block4355n77 <<< 720252)
theorem block4279n153eq : catRows 9477 (row 13 27 27 P) 153 4279 = block4279n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 4279 block4279n76 block4355n77 block4279n76eq block4355n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4432n76 := eval% (catRows 9477 (row 13 27 27 P) 76 4432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4432n76eq : catRows 9477 (row 13 27 27 P) 76 4432 = block4432n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4508n77 := eval% (catRows 9477 (row 13 27 27 P) 77 4508)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4508n77eq : catRows 9477 (row 13 27 27 P) 77 4508 = block4508n77 := by decide +kernel
def block4432n153 := block4432n76 + (block4508n77 <<< 720252)
theorem block4432n153eq : catRows 9477 (row 13 27 27 P) 153 4432 = block4432n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 4432 block4432n76 block4508n77 block4432n76eq block4508n77eq
def block4279n306 := block4279n153 + (block4432n153 <<< 1449981)
theorem block4279n306eq : catRows 9477 (row 13 27 27 P) 306 4279 = block4279n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 4279 block4279n153 block4432n153 block4279n153eq block4432n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4585n76 := eval% (catRows 9477 (row 13 27 27 P) 76 4585)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4585n76eq : catRows 9477 (row 13 27 27 P) 76 4585 = block4585n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4661n77 := eval% (catRows 9477 (row 13 27 27 P) 77 4661)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4661n77eq : catRows 9477 (row 13 27 27 P) 77 4661 = block4661n77 := by decide +kernel
def block4585n153 := block4585n76 + (block4661n77 <<< 720252)
theorem block4585n153eq : catRows 9477 (row 13 27 27 P) 153 4585 = block4585n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 4585 block4585n76 block4661n77 block4585n76eq block4661n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4738n76 := eval% (catRows 9477 (row 13 27 27 P) 76 4738)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4738n76eq : catRows 9477 (row 13 27 27 P) 76 4738 = block4738n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4814n77 := eval% (catRows 9477 (row 13 27 27 P) 77 4814)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4814n77eq : catRows 9477 (row 13 27 27 P) 77 4814 = block4814n77 := by decide +kernel
def block4738n153 := block4738n76 + (block4814n77 <<< 720252)
theorem block4738n153eq : catRows 9477 (row 13 27 27 P) 153 4738 = block4738n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 4738 block4738n76 block4814n77 block4738n76eq block4814n77eq
def block4585n306 := block4585n153 + (block4738n153 <<< 1449981)
theorem block4585n306eq : catRows 9477 (row 13 27 27 P) 306 4585 = block4585n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 4585 block4585n153 block4738n153 block4585n153eq block4738n153eq
def block4279n612 := block4279n306 + (block4585n306 <<< 2899962)
theorem block4279n612eq : catRows 9477 (row 13 27 27 P) 612 4279 = block4279n612 :=
  PivotSteps.join 9477 (row 13 27 27 P) 306 306 4279 block4279n306 block4585n306 block4279n306eq block4585n306eq
def block3668n1223 := block3668n611 + (block4279n612 <<< 5790447)
theorem block3668n1223eq : catRows 9477 (row 13 27 27 P) 1223 3668 = block3668n1223 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 612 3668 block3668n611 block4279n612 block3668n611eq block4279n612eq
def block2445n2446 := block2445n1223 + (block3668n1223 <<< 11590371)
theorem block2445n2446eq : catRows 9477 (row 13 27 27 P) 2446 2445 = block2445n2446 :=
  PivotSteps.join 9477 (row 13 27 27 P) 1223 1223 2445 block2445n1223 block3668n1223 block2445n1223eq block3668n1223eq
def block0n4891 := block0n2445 + (block2445n2446 <<< 23171265)
theorem block0n4891eq : catRows 9477 (row 13 27 27 P) 4891 0 = block0n4891 :=
  PivotSteps.join 9477 (row 13 27 27 P) 2445 2446 0 block0n2445 block2445n2446 block0n2445eq block2445n2446eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4891n76 := eval% (catRows 9477 (row 13 27 27 P) 76 4891)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4891n76eq : catRows 9477 (row 13 27 27 P) 76 4891 = block4891n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4967n76 := eval% (catRows 9477 (row 13 27 27 P) 76 4967)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4967n76eq : catRows 9477 (row 13 27 27 P) 76 4967 = block4967n76 := by decide +kernel
def block4891n152 := block4891n76 + (block4967n76 <<< 720252)
theorem block4891n152eq : catRows 9477 (row 13 27 27 P) 152 4891 = block4891n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 4891 block4891n76 block4967n76 block4891n76eq block4967n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5043n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5043)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5043n76eq : catRows 9477 (row 13 27 27 P) 76 5043 = block5043n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5119n77 := eval% (catRows 9477 (row 13 27 27 P) 77 5119)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5119n77eq : catRows 9477 (row 13 27 27 P) 77 5119 = block5119n77 := by decide +kernel
def block5043n153 := block5043n76 + (block5119n77 <<< 720252)
theorem block5043n153eq : catRows 9477 (row 13 27 27 P) 153 5043 = block5043n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 5043 block5043n76 block5119n77 block5043n76eq block5119n77eq
def block4891n305 := block4891n152 + (block5043n153 <<< 1440504)
theorem block4891n305eq : catRows 9477 (row 13 27 27 P) 305 4891 = block4891n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 4891 block4891n152 block5043n153 block4891n152eq block5043n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5196n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5196)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5196n76eq : catRows 9477 (row 13 27 27 P) 76 5196 = block5196n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5272n77 := eval% (catRows 9477 (row 13 27 27 P) 77 5272)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5272n77eq : catRows 9477 (row 13 27 27 P) 77 5272 = block5272n77 := by decide +kernel
def block5196n153 := block5196n76 + (block5272n77 <<< 720252)
theorem block5196n153eq : catRows 9477 (row 13 27 27 P) 153 5196 = block5196n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 5196 block5196n76 block5272n77 block5196n76eq block5272n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5349n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5349)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5349n76eq : catRows 9477 (row 13 27 27 P) 76 5349 = block5349n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5425n77 := eval% (catRows 9477 (row 13 27 27 P) 77 5425)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5425n77eq : catRows 9477 (row 13 27 27 P) 77 5425 = block5425n77 := by decide +kernel
def block5349n153 := block5349n76 + (block5425n77 <<< 720252)
theorem block5349n153eq : catRows 9477 (row 13 27 27 P) 153 5349 = block5349n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 5349 block5349n76 block5425n77 block5349n76eq block5425n77eq
def block5196n306 := block5196n153 + (block5349n153 <<< 1449981)
theorem block5196n306eq : catRows 9477 (row 13 27 27 P) 306 5196 = block5196n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 5196 block5196n153 block5349n153 block5196n153eq block5349n153eq
def block4891n611 := block4891n305 + (block5196n306 <<< 2890485)
theorem block4891n611eq : catRows 9477 (row 13 27 27 P) 611 4891 = block4891n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 4891 block4891n305 block5196n306 block4891n305eq block5196n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5502n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5502)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5502n76eq : catRows 9477 (row 13 27 27 P) 76 5502 = block5502n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5578n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5578)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5578n76eq : catRows 9477 (row 13 27 27 P) 76 5578 = block5578n76 := by decide +kernel
def block5502n152 := block5502n76 + (block5578n76 <<< 720252)
theorem block5502n152eq : catRows 9477 (row 13 27 27 P) 152 5502 = block5502n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 5502 block5502n76 block5578n76 block5502n76eq block5578n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5654n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5654)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5654n76eq : catRows 9477 (row 13 27 27 P) 76 5654 = block5654n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5730n77 := eval% (catRows 9477 (row 13 27 27 P) 77 5730)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5730n77eq : catRows 9477 (row 13 27 27 P) 77 5730 = block5730n77 := by decide +kernel
def block5654n153 := block5654n76 + (block5730n77 <<< 720252)
theorem block5654n153eq : catRows 9477 (row 13 27 27 P) 153 5654 = block5654n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 5654 block5654n76 block5730n77 block5654n76eq block5730n77eq
def block5502n305 := block5502n152 + (block5654n153 <<< 1440504)
theorem block5502n305eq : catRows 9477 (row 13 27 27 P) 305 5502 = block5502n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 5502 block5502n152 block5654n153 block5502n152eq block5654n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5807n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5807)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5807n76eq : catRows 9477 (row 13 27 27 P) 76 5807 = block5807n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5883n77 := eval% (catRows 9477 (row 13 27 27 P) 77 5883)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5883n77eq : catRows 9477 (row 13 27 27 P) 77 5883 = block5883n77 := by decide +kernel
def block5807n153 := block5807n76 + (block5883n77 <<< 720252)
theorem block5807n153eq : catRows 9477 (row 13 27 27 P) 153 5807 = block5807n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 5807 block5807n76 block5883n77 block5807n76eq block5883n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5960n76 := eval% (catRows 9477 (row 13 27 27 P) 76 5960)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5960n76eq : catRows 9477 (row 13 27 27 P) 76 5960 = block5960n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6036n77 := eval% (catRows 9477 (row 13 27 27 P) 77 6036)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6036n77eq : catRows 9477 (row 13 27 27 P) 77 6036 = block6036n77 := by decide +kernel
def block5960n153 := block5960n76 + (block6036n77 <<< 720252)
theorem block5960n153eq : catRows 9477 (row 13 27 27 P) 153 5960 = block5960n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 5960 block5960n76 block6036n77 block5960n76eq block6036n77eq
def block5807n306 := block5807n153 + (block5960n153 <<< 1449981)
theorem block5807n306eq : catRows 9477 (row 13 27 27 P) 306 5807 = block5807n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 5807 block5807n153 block5960n153 block5807n153eq block5960n153eq
def block5502n611 := block5502n305 + (block5807n306 <<< 2890485)
theorem block5502n611eq : catRows 9477 (row 13 27 27 P) 611 5502 = block5502n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 5502 block5502n305 block5807n306 block5502n305eq block5807n306eq
def block4891n1222 := block4891n611 + (block5502n611 <<< 5790447)
theorem block4891n1222eq : catRows 9477 (row 13 27 27 P) 1222 4891 = block4891n1222 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 611 4891 block4891n611 block5502n611 block4891n611eq block5502n611eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6113n76 := eval% (catRows 9477 (row 13 27 27 P) 76 6113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6113n76eq : catRows 9477 (row 13 27 27 P) 76 6113 = block6113n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6189n76 := eval% (catRows 9477 (row 13 27 27 P) 76 6189)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6189n76eq : catRows 9477 (row 13 27 27 P) 76 6189 = block6189n76 := by decide +kernel
def block6113n152 := block6113n76 + (block6189n76 <<< 720252)
theorem block6113n152eq : catRows 9477 (row 13 27 27 P) 152 6113 = block6113n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 6113 block6113n76 block6189n76 block6113n76eq block6189n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6265n76 := eval% (catRows 9477 (row 13 27 27 P) 76 6265)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6265n76eq : catRows 9477 (row 13 27 27 P) 76 6265 = block6265n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6341n77 := eval% (catRows 9477 (row 13 27 27 P) 77 6341)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6341n77eq : catRows 9477 (row 13 27 27 P) 77 6341 = block6341n77 := by decide +kernel
def block6265n153 := block6265n76 + (block6341n77 <<< 720252)
theorem block6265n153eq : catRows 9477 (row 13 27 27 P) 153 6265 = block6265n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 6265 block6265n76 block6341n77 block6265n76eq block6341n77eq
def block6113n305 := block6113n152 + (block6265n153 <<< 1440504)
theorem block6113n305eq : catRows 9477 (row 13 27 27 P) 305 6113 = block6113n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 6113 block6113n152 block6265n153 block6113n152eq block6265n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6418n76 := eval% (catRows 9477 (row 13 27 27 P) 76 6418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6418n76eq : catRows 9477 (row 13 27 27 P) 76 6418 = block6418n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6494n77 := eval% (catRows 9477 (row 13 27 27 P) 77 6494)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6494n77eq : catRows 9477 (row 13 27 27 P) 77 6494 = block6494n77 := by decide +kernel
def block6418n153 := block6418n76 + (block6494n77 <<< 720252)
theorem block6418n153eq : catRows 9477 (row 13 27 27 P) 153 6418 = block6418n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 6418 block6418n76 block6494n77 block6418n76eq block6494n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6571n76 := eval% (catRows 9477 (row 13 27 27 P) 76 6571)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6571n76eq : catRows 9477 (row 13 27 27 P) 76 6571 = block6571n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6647n77 := eval% (catRows 9477 (row 13 27 27 P) 77 6647)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6647n77eq : catRows 9477 (row 13 27 27 P) 77 6647 = block6647n77 := by decide +kernel
def block6571n153 := block6571n76 + (block6647n77 <<< 720252)
theorem block6571n153eq : catRows 9477 (row 13 27 27 P) 153 6571 = block6571n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 6571 block6571n76 block6647n77 block6571n76eq block6647n77eq
def block6418n306 := block6418n153 + (block6571n153 <<< 1449981)
theorem block6418n306eq : catRows 9477 (row 13 27 27 P) 306 6418 = block6418n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 6418 block6418n153 block6571n153 block6418n153eq block6571n153eq
def block6113n611 := block6113n305 + (block6418n306 <<< 2890485)
theorem block6113n611eq : catRows 9477 (row 13 27 27 P) 611 6113 = block6113n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 6113 block6113n305 block6418n306 block6113n305eq block6418n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6724n76 := eval% (catRows 9477 (row 13 27 27 P) 76 6724)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6724n76eq : catRows 9477 (row 13 27 27 P) 76 6724 = block6724n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6800n77 := eval% (catRows 9477 (row 13 27 27 P) 77 6800)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6800n77eq : catRows 9477 (row 13 27 27 P) 77 6800 = block6800n77 := by decide +kernel
def block6724n153 := block6724n76 + (block6800n77 <<< 720252)
theorem block6724n153eq : catRows 9477 (row 13 27 27 P) 153 6724 = block6724n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 6724 block6724n76 block6800n77 block6724n76eq block6800n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6877n76 := eval% (catRows 9477 (row 13 27 27 P) 76 6877)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6877n76eq : catRows 9477 (row 13 27 27 P) 76 6877 = block6877n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6953n77 := eval% (catRows 9477 (row 13 27 27 P) 77 6953)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6953n77eq : catRows 9477 (row 13 27 27 P) 77 6953 = block6953n77 := by decide +kernel
def block6877n153 := block6877n76 + (block6953n77 <<< 720252)
theorem block6877n153eq : catRows 9477 (row 13 27 27 P) 153 6877 = block6877n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 6877 block6877n76 block6953n77 block6877n76eq block6953n77eq
def block6724n306 := block6724n153 + (block6877n153 <<< 1449981)
theorem block6724n306eq : catRows 9477 (row 13 27 27 P) 306 6724 = block6724n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 6724 block6724n153 block6877n153 block6724n153eq block6877n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7030n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7030)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7030n76eq : catRows 9477 (row 13 27 27 P) 76 7030 = block7030n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7106n77 := eval% (catRows 9477 (row 13 27 27 P) 77 7106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7106n77eq : catRows 9477 (row 13 27 27 P) 77 7106 = block7106n77 := by decide +kernel
def block7030n153 := block7030n76 + (block7106n77 <<< 720252)
theorem block7030n153eq : catRows 9477 (row 13 27 27 P) 153 7030 = block7030n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 7030 block7030n76 block7106n77 block7030n76eq block7106n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7183n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7183)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7183n76eq : catRows 9477 (row 13 27 27 P) 76 7183 = block7183n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7259n77 := eval% (catRows 9477 (row 13 27 27 P) 77 7259)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7259n77eq : catRows 9477 (row 13 27 27 P) 77 7259 = block7259n77 := by decide +kernel
def block7183n153 := block7183n76 + (block7259n77 <<< 720252)
theorem block7183n153eq : catRows 9477 (row 13 27 27 P) 153 7183 = block7183n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 7183 block7183n76 block7259n77 block7183n76eq block7259n77eq
def block7030n306 := block7030n153 + (block7183n153 <<< 1449981)
theorem block7030n306eq : catRows 9477 (row 13 27 27 P) 306 7030 = block7030n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 7030 block7030n153 block7183n153 block7030n153eq block7183n153eq
def block6724n612 := block6724n306 + (block7030n306 <<< 2899962)
theorem block6724n612eq : catRows 9477 (row 13 27 27 P) 612 6724 = block6724n612 :=
  PivotSteps.join 9477 (row 13 27 27 P) 306 306 6724 block6724n306 block7030n306 block6724n306eq block7030n306eq
def block6113n1223 := block6113n611 + (block6724n612 <<< 5790447)
theorem block6113n1223eq : catRows 9477 (row 13 27 27 P) 1223 6113 = block6113n1223 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 612 6113 block6113n611 block6724n612 block6113n611eq block6724n612eq
def block4891n2445 := block4891n1222 + (block6113n1223 <<< 11580894)
theorem block4891n2445eq : catRows 9477 (row 13 27 27 P) 2445 4891 = block4891n2445 :=
  PivotSteps.join 9477 (row 13 27 27 P) 1222 1223 4891 block4891n1222 block6113n1223 block4891n1222eq block6113n1223eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7336n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7336)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7336n76eq : catRows 9477 (row 13 27 27 P) 76 7336 = block7336n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7412n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7412)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7412n76eq : catRows 9477 (row 13 27 27 P) 76 7412 = block7412n76 := by decide +kernel
def block7336n152 := block7336n76 + (block7412n76 <<< 720252)
theorem block7336n152eq : catRows 9477 (row 13 27 27 P) 152 7336 = block7336n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 7336 block7336n76 block7412n76 block7336n76eq block7412n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7488n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7488)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7488n76eq : catRows 9477 (row 13 27 27 P) 76 7488 = block7488n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7564n77 := eval% (catRows 9477 (row 13 27 27 P) 77 7564)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7564n77eq : catRows 9477 (row 13 27 27 P) 77 7564 = block7564n77 := by decide +kernel
def block7488n153 := block7488n76 + (block7564n77 <<< 720252)
theorem block7488n153eq : catRows 9477 (row 13 27 27 P) 153 7488 = block7488n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 7488 block7488n76 block7564n77 block7488n76eq block7564n77eq
def block7336n305 := block7336n152 + (block7488n153 <<< 1440504)
theorem block7336n305eq : catRows 9477 (row 13 27 27 P) 305 7336 = block7336n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 7336 block7336n152 block7488n153 block7336n152eq block7488n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7641n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7641)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7641n76eq : catRows 9477 (row 13 27 27 P) 76 7641 = block7641n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7717n77 := eval% (catRows 9477 (row 13 27 27 P) 77 7717)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7717n77eq : catRows 9477 (row 13 27 27 P) 77 7717 = block7717n77 := by decide +kernel
def block7641n153 := block7641n76 + (block7717n77 <<< 720252)
theorem block7641n153eq : catRows 9477 (row 13 27 27 P) 153 7641 = block7641n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 7641 block7641n76 block7717n77 block7641n76eq block7717n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7794n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7794)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7794n76eq : catRows 9477 (row 13 27 27 P) 76 7794 = block7794n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7870n77 := eval% (catRows 9477 (row 13 27 27 P) 77 7870)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7870n77eq : catRows 9477 (row 13 27 27 P) 77 7870 = block7870n77 := by decide +kernel
def block7794n153 := block7794n76 + (block7870n77 <<< 720252)
theorem block7794n153eq : catRows 9477 (row 13 27 27 P) 153 7794 = block7794n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 7794 block7794n76 block7870n77 block7794n76eq block7870n77eq
def block7641n306 := block7641n153 + (block7794n153 <<< 1449981)
theorem block7641n306eq : catRows 9477 (row 13 27 27 P) 306 7641 = block7641n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 7641 block7641n153 block7794n153 block7641n153eq block7794n153eq
def block7336n611 := block7336n305 + (block7641n306 <<< 2890485)
theorem block7336n611eq : catRows 9477 (row 13 27 27 P) 611 7336 = block7336n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 7336 block7336n305 block7641n306 block7336n305eq block7641n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7947n76 := eval% (catRows 9477 (row 13 27 27 P) 76 7947)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7947n76eq : catRows 9477 (row 13 27 27 P) 76 7947 = block7947n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8023n77 := eval% (catRows 9477 (row 13 27 27 P) 77 8023)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8023n77eq : catRows 9477 (row 13 27 27 P) 77 8023 = block8023n77 := by decide +kernel
def block7947n153 := block7947n76 + (block8023n77 <<< 720252)
theorem block7947n153eq : catRows 9477 (row 13 27 27 P) 153 7947 = block7947n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 7947 block7947n76 block8023n77 block7947n76eq block8023n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8100n76 := eval% (catRows 9477 (row 13 27 27 P) 76 8100)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8100n76eq : catRows 9477 (row 13 27 27 P) 76 8100 = block8100n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8176n77 := eval% (catRows 9477 (row 13 27 27 P) 77 8176)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8176n77eq : catRows 9477 (row 13 27 27 P) 77 8176 = block8176n77 := by decide +kernel
def block8100n153 := block8100n76 + (block8176n77 <<< 720252)
theorem block8100n153eq : catRows 9477 (row 13 27 27 P) 153 8100 = block8100n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 8100 block8100n76 block8176n77 block8100n76eq block8176n77eq
def block7947n306 := block7947n153 + (block8100n153 <<< 1449981)
theorem block7947n306eq : catRows 9477 (row 13 27 27 P) 306 7947 = block7947n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 7947 block7947n153 block8100n153 block7947n153eq block8100n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8253n76 := eval% (catRows 9477 (row 13 27 27 P) 76 8253)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8253n76eq : catRows 9477 (row 13 27 27 P) 76 8253 = block8253n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8329n77 := eval% (catRows 9477 (row 13 27 27 P) 77 8329)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8329n77eq : catRows 9477 (row 13 27 27 P) 77 8329 = block8329n77 := by decide +kernel
def block8253n153 := block8253n76 + (block8329n77 <<< 720252)
theorem block8253n153eq : catRows 9477 (row 13 27 27 P) 153 8253 = block8253n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 8253 block8253n76 block8329n77 block8253n76eq block8329n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8406n76 := eval% (catRows 9477 (row 13 27 27 P) 76 8406)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8406n76eq : catRows 9477 (row 13 27 27 P) 76 8406 = block8406n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8482n77 := eval% (catRows 9477 (row 13 27 27 P) 77 8482)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8482n77eq : catRows 9477 (row 13 27 27 P) 77 8482 = block8482n77 := by decide +kernel
def block8406n153 := block8406n76 + (block8482n77 <<< 720252)
theorem block8406n153eq : catRows 9477 (row 13 27 27 P) 153 8406 = block8406n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 8406 block8406n76 block8482n77 block8406n76eq block8482n77eq
def block8253n306 := block8253n153 + (block8406n153 <<< 1449981)
theorem block8253n306eq : catRows 9477 (row 13 27 27 P) 306 8253 = block8253n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 8253 block8253n153 block8406n153 block8253n153eq block8406n153eq
def block7947n612 := block7947n306 + (block8253n306 <<< 2899962)
theorem block7947n612eq : catRows 9477 (row 13 27 27 P) 612 7947 = block7947n612 :=
  PivotSteps.join 9477 (row 13 27 27 P) 306 306 7947 block7947n306 block8253n306 block7947n306eq block8253n306eq
def block7336n1223 := block7336n611 + (block7947n612 <<< 5790447)
theorem block7336n1223eq : catRows 9477 (row 13 27 27 P) 1223 7336 = block7336n1223 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 612 7336 block7336n611 block7947n612 block7336n611eq block7947n612eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8559n76 := eval% (catRows 9477 (row 13 27 27 P) 76 8559)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8559n76eq : catRows 9477 (row 13 27 27 P) 76 8559 = block8559n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8635n76 := eval% (catRows 9477 (row 13 27 27 P) 76 8635)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8635n76eq : catRows 9477 (row 13 27 27 P) 76 8635 = block8635n76 := by decide +kernel
def block8559n152 := block8559n76 + (block8635n76 <<< 720252)
theorem block8559n152eq : catRows 9477 (row 13 27 27 P) 152 8559 = block8559n152 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 76 8559 block8559n76 block8635n76 block8559n76eq block8635n76eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8711n76 := eval% (catRows 9477 (row 13 27 27 P) 76 8711)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8711n76eq : catRows 9477 (row 13 27 27 P) 76 8711 = block8711n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8787n77 := eval% (catRows 9477 (row 13 27 27 P) 77 8787)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8787n77eq : catRows 9477 (row 13 27 27 P) 77 8787 = block8787n77 := by decide +kernel
def block8711n153 := block8711n76 + (block8787n77 <<< 720252)
theorem block8711n153eq : catRows 9477 (row 13 27 27 P) 153 8711 = block8711n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 8711 block8711n76 block8787n77 block8711n76eq block8787n77eq
def block8559n305 := block8559n152 + (block8711n153 <<< 1440504)
theorem block8559n305eq : catRows 9477 (row 13 27 27 P) 305 8559 = block8559n305 :=
  PivotSteps.join 9477 (row 13 27 27 P) 152 153 8559 block8559n152 block8711n153 block8559n152eq block8711n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8864n76 := eval% (catRows 9477 (row 13 27 27 P) 76 8864)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8864n76eq : catRows 9477 (row 13 27 27 P) 76 8864 = block8864n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8940n77 := eval% (catRows 9477 (row 13 27 27 P) 77 8940)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8940n77eq : catRows 9477 (row 13 27 27 P) 77 8940 = block8940n77 := by decide +kernel
def block8864n153 := block8864n76 + (block8940n77 <<< 720252)
theorem block8864n153eq : catRows 9477 (row 13 27 27 P) 153 8864 = block8864n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 8864 block8864n76 block8940n77 block8864n76eq block8940n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9017n76 := eval% (catRows 9477 (row 13 27 27 P) 76 9017)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9017n76eq : catRows 9477 (row 13 27 27 P) 76 9017 = block9017n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9093n77 := eval% (catRows 9477 (row 13 27 27 P) 77 9093)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9093n77eq : catRows 9477 (row 13 27 27 P) 77 9093 = block9093n77 := by decide +kernel
def block9017n153 := block9017n76 + (block9093n77 <<< 720252)
theorem block9017n153eq : catRows 9477 (row 13 27 27 P) 153 9017 = block9017n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 9017 block9017n76 block9093n77 block9017n76eq block9093n77eq
def block8864n306 := block8864n153 + (block9017n153 <<< 1449981)
theorem block8864n306eq : catRows 9477 (row 13 27 27 P) 306 8864 = block8864n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 8864 block8864n153 block9017n153 block8864n153eq block9017n153eq
def block8559n611 := block8559n305 + (block8864n306 <<< 2890485)
theorem block8559n611eq : catRows 9477 (row 13 27 27 P) 611 8559 = block8559n611 :=
  PivotSteps.join 9477 (row 13 27 27 P) 305 306 8559 block8559n305 block8864n306 block8559n305eq block8864n306eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9170n76 := eval% (catRows 9477 (row 13 27 27 P) 76 9170)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9170n76eq : catRows 9477 (row 13 27 27 P) 76 9170 = block9170n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9246n77 := eval% (catRows 9477 (row 13 27 27 P) 77 9246)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9246n77eq : catRows 9477 (row 13 27 27 P) 77 9246 = block9246n77 := by decide +kernel
def block9170n153 := block9170n76 + (block9246n77 <<< 720252)
theorem block9170n153eq : catRows 9477 (row 13 27 27 P) 153 9170 = block9170n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 9170 block9170n76 block9246n77 block9170n76eq block9246n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9323n76 := eval% (catRows 9477 (row 13 27 27 P) 76 9323)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9323n76eq : catRows 9477 (row 13 27 27 P) 76 9323 = block9323n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9399n77 := eval% (catRows 9477 (row 13 27 27 P) 77 9399)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9399n77eq : catRows 9477 (row 13 27 27 P) 77 9399 = block9399n77 := by decide +kernel
def block9323n153 := block9323n76 + (block9399n77 <<< 720252)
theorem block9323n153eq : catRows 9477 (row 13 27 27 P) 153 9323 = block9323n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 9323 block9323n76 block9399n77 block9323n76eq block9399n77eq
def block9170n306 := block9170n153 + (block9323n153 <<< 1449981)
theorem block9170n306eq : catRows 9477 (row 13 27 27 P) 306 9170 = block9170n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 9170 block9170n153 block9323n153 block9170n153eq block9323n153eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9476n76 := eval% (catRows 9477 (row 13 27 27 P) 76 9476)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9476n76eq : catRows 9477 (row 13 27 27 P) 76 9476 = block9476n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9552n77 := eval% (catRows 9477 (row 13 27 27 P) 77 9552)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9552n77eq : catRows 9477 (row 13 27 27 P) 77 9552 = block9552n77 := by decide +kernel
def block9476n153 := block9476n76 + (block9552n77 <<< 720252)
theorem block9476n153eq : catRows 9477 (row 13 27 27 P) 153 9476 = block9476n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 9476 block9476n76 block9552n77 block9476n76eq block9552n77eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9629n76 := eval% (catRows 9477 (row 13 27 27 P) 76 9629)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9629n76eq : catRows 9477 (row 13 27 27 P) 76 9629 = block9629n76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9705n77 := eval% (catRows 9477 (row 13 27 27 P) 77 9705)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9705n77eq : catRows 9477 (row 13 27 27 P) 77 9705 = block9705n77 := by decide +kernel
def block9629n153 := block9629n76 + (block9705n77 <<< 720252)
theorem block9629n153eq : catRows 9477 (row 13 27 27 P) 153 9629 = block9629n153 :=
  PivotSteps.join 9477 (row 13 27 27 P) 76 77 9629 block9629n76 block9705n77 block9629n76eq block9705n77eq
def block9476n306 := block9476n153 + (block9629n153 <<< 1449981)
theorem block9476n306eq : catRows 9477 (row 13 27 27 P) 306 9476 = block9476n306 :=
  PivotSteps.join 9477 (row 13 27 27 P) 153 153 9476 block9476n153 block9629n153 block9476n153eq block9629n153eq
def block9170n612 := block9170n306 + (block9476n306 <<< 2899962)
theorem block9170n612eq : catRows 9477 (row 13 27 27 P) 612 9170 = block9170n612 :=
  PivotSteps.join 9477 (row 13 27 27 P) 306 306 9170 block9170n306 block9476n306 block9170n306eq block9476n306eq
def block8559n1223 := block8559n611 + (block9170n612 <<< 5790447)
theorem block8559n1223eq : catRows 9477 (row 13 27 27 P) 1223 8559 = block8559n1223 :=
  PivotSteps.join 9477 (row 13 27 27 P) 611 612 8559 block8559n611 block9170n612 block8559n611eq block9170n612eq
def block7336n2446 := block7336n1223 + (block8559n1223 <<< 11590371)
theorem block7336n2446eq : catRows 9477 (row 13 27 27 P) 2446 7336 = block7336n2446 :=
  PivotSteps.join 9477 (row 13 27 27 P) 1223 1223 7336 block7336n1223 block8559n1223 block7336n1223eq block8559n1223eq
def block4891n4891 := block4891n2445 + (block7336n2446 <<< 23171265)
theorem block4891n4891eq : catRows 9477 (row 13 27 27 P) 4891 4891 = block4891n4891 :=
  PivotSteps.join 9477 (row 13 27 27 P) 2445 2446 4891 block4891n2445 block7336n2446 block4891n2445eq block7336n2446eq
def block0n9782 := block0n4891 + (block4891n4891 <<< 46352007)
theorem block0n9782eq : catRows 9477 (row 13 27 27 P) 9782 0 = block0n9782 :=
  PivotSteps.join 9477 (row 13 27 27 P) 4891 4891 0 block0n4891 block4891n4891 block0n4891eq block4891n4891eq
def initialWord := block0n9782
theorem initialEq : catRows 9477 (row 13 27 27 P) 9782 0 = initialWord := block0n9782eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 9477 mask 11 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 9477 mask 11 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 9477 mask 11 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 9477 mask 11 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 9477 mask 11 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 9477 mask 11 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 9477 mask 11 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 9477 mask 11 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 9477 mask 11 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 9477 mask 11 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 9477 mask 11 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 9477 mask 11 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 9477 mask 11 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 9477 mask 11 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 9477 mask 11 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 9477 mask 11 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 9477 mask 11 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 9477 mask 11 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 9477 mask 11 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 9477 mask 11 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 9477 mask 11 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 9477 mask 11 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 9477 mask 11 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 9477 mask 11 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 9477 mask 11 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 9477 mask 11 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 9477 mask 11 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 9477 mask 11 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 9477 mask 11 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 9477 mask 11 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 9477 mask 11 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 9477 mask 11 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 9477 mask 11 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 9477 mask 11 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 9477 mask 11 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 9477 mask 11 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 9477 mask 11 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 9477 mask 11 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 9477 mask 11 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 9477 mask 11 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 9477 mask 11 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 9477 mask 11 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 9477 mask 11 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 9477 mask 11 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 9477 mask 11 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 9477 mask 11 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 9477 mask 11 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 9477 mask 11 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 9477 mask 11 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 9477 mask 11 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 9477 mask 11 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 9477 mask 11 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 9477 mask 11 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 9477 mask 11 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 9477 mask 11 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 9477 mask 11 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 9477 mask 12 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 9477 mask 12 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 9477 mask 12 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 9477 mask 12 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 9477 mask 12 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 9477 mask 12 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 9477 mask 12 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 9477 mask 12 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 9477 mask 12 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 9477 mask 12 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 9477 mask 12 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 9477 mask 12 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 9477 mask 12 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 9477 mask 12 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 9477 mask 12 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 9477 mask 12 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 9477 mask 12 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 9477 mask 12 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 9477 mask 12 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 9477 mask 12 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 9477 mask 12 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 9477 mask 12 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 9477 mask 12 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 9477 mask 12 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 9477 mask 12 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 9477 mask 12 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 9477 mask 12 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 9477 mask 12 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 9477 mask 12 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 9477 mask 12 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 9477 mask 12 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 9477 mask 12 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 9477 mask 12 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 9477 mask 12 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 9477 mask 12 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 9477 mask 12 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 9477 mask 12 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 9477 mask 12 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 9477 mask 12 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 9477 mask 12 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 9477 mask 12 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 9477 mask 12 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 9477 mask 12 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 9477 mask 12 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 9477 mask 12 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 9477 mask 12 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 9477 mask 12 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 9477 mask 12 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 9477 mask 12 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 9477 mask 12 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 9477 mask 12 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 9477 mask 12 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 9477 mask 12 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 9477 mask 12 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 9477 mask 12 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 9477 mask 12 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 9477 mask 12 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 9477 mask 12 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 9477 mask 12 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 9477 mask 12 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 9477 mask 12 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 9477 mask 12 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 9477 mask 12 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 9477 mask 12 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 9477 mask 12 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 9477 mask 12 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 9477 mask 12 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 9477 mask 12 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 9477 mask 12 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 9477 mask 12 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 9477 mask 12 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 9477 mask 12 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 9477 mask 12 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 9477 mask 12 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 9477 mask 12 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 9477 mask 12 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 9477 mask 12 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 9477 mask 12 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 9477 mask 12 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 9477 mask 12 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 9477 mask 12 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 9477 mask 12 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 9477 mask 12 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 9477 mask 12 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 9477 mask 12 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 9477 mask 12 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 9477 mask 12 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 9477 mask 12 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 9477 mask 12 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 9477 mask 12 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 9477 mask 12 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 9477 mask 12 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 9477 mask 12 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 9477 mask 12 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 9477 mask 12 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 9477 mask 12 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 9477 mask 12 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 9477 mask 12 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 9477 mask 12 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 9477 mask 12 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 9477 mask 12 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 9477 mask 12 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 9477 mask 12 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 9477 mask 12 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 9477 mask 12 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 9477 mask 12 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 9477 mask 12 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 9477 mask 12 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 9477 mask 12 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 9477 mask 12 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 9477 mask 12 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 9477 mask 12 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 9477 mask 12 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 9477 mask 12 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 9477 mask 12 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 9477 mask 12 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 9477 mask 12 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 9477 mask 12 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 9477 mask 12 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 9477 mask 12 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 9477 mask 13 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 9477 mask 13 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 9477 mask 13 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 9477 mask 13 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 9477 mask 13 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 9477 mask 13 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 9477 mask 13 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 9477 mask 13 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 9477 mask 13 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 9477 mask 13 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 9477 mask 13 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 9477 mask 13 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 9477 mask 13 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 9477 mask 13 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 9477 mask 13 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 9477 mask 13 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 9477 mask 13 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 9477 mask 13 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 9477 mask 13 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 9477 mask 13 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 9477 mask 13 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 9477 mask 13 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 9477 mask 13 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 9477 mask 13 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 9477 mask 13 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 9477 mask 13 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 9477 mask 13 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 9477 mask 13 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 9477 mask 13 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 9477 mask 13 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 9477 mask 13 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 9477 mask 13 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 9477 mask 13 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 9477 mask 13 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 9477 mask 13 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 9477 mask 13 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 9477 mask 13 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 9477 mask 13 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 9477 mask 13 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 9477 mask 13 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 9477 mask 13 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 9477 mask 13 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 9477 mask 13 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 9477 mask 13 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 9477 mask 13 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 9477 mask 13 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 9477 mask 13 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 9477 mask 13 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 9477 mask 13 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 9477 mask 13 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 9477 mask 13 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 9477 mask 13 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 9477 mask 13 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 9477 mask 13 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 9477 mask 13 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 9477 mask 13 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 9477 mask 13 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 9477 mask 13 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 9477 mask 13 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 9477 mask 13 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 9477 mask 13 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 9477 mask 13 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 9477 mask 13 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 9477 mask 13 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 9477 mask 13 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 9477 mask 13 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 9477 mask 13 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 9477 mask 13 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 9477 mask 13 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 9477 mask 13 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 9477 mask 13 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 9477 mask 13 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 9477 mask 13 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 9477 mask 13 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 9477 mask 13 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 9477 mask 13 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 9477 mask 13 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 9477 mask 13 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 9477 mask 13 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 9477 mask 13 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 9477 mask 13 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 9477 mask 13 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 9477 mask 13 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 9477 mask 13 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 9477 mask 13 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 9477 mask 13 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 9477 mask 13 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 9477 mask 13 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 9477 mask 13 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 9477 mask 13 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 9477 mask 13 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 9477 mask 13 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 9477 mask 13 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 9477 mask 13 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 9477 mask 13 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 9477 mask 13 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 9477 mask 14 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 9477 mask 14 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 9477 mask 14 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 9477 mask 14 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 9477 mask 14 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 9477 mask 14 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 9477 mask 14 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 9477 mask 14 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 9477 mask 14 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 9477 mask 14 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 9477 mask 14 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 9477 mask 14 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 9477 mask 14 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 9477 mask 14 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 9477 mask 14 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 9477 mask 14 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 9477 mask 14 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 9477 mask 14 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 9477 mask 14 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 9477 mask 14 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 9477 mask 14 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 9477 mask 14 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 9477 mask 14 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 9477 mask 14 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 9477 mask 14 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 9477 mask 14 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 9477 mask 14 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 9477 mask 14 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 9477 mask 14 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 9477 mask 14 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 9477 mask 14 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 9477 mask 14 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 9477 mask 14 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 9477 mask 14 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 9477 mask 14 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 9477 mask 14 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 9477 mask 14 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 9477 mask 14 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 9477 mask 14 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 9477 mask 14 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 9477 mask 14 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 9477 mask 14 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 9477 mask 14 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 9477 mask 14 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 9477 mask 14 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 9477 mask 14 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 9477 mask 14 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 9477 mask 14 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 9477 mask 14 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 9477 mask 14 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 9477 mask 14 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 9477 mask 14 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 9477 mask 14 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 9477 mask 14 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 9477 mask 14 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 9477 mask 14 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 9477 mask 14 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 9477 mask 14 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 9477 mask 14 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 9477 mask 14 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 9477 mask 14 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 9477 mask 14 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 9477 mask 14 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 9477 mask 14 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 9477 mask 14 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 9477 mask 14 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 9477 mask 14 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 9477 mask 14 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 9477 mask 14 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 9477 mask 14 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 9477 mask 14 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 9477 mask 14 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 9477 mask 14 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 9477 mask 14 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 9477 mask 14 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 9477 mask 14 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 9477 mask 14 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 9477 mask 14 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 9477 mask 15 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 9477 mask 15 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 9477 mask 15 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 9477 mask 15 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 9477 mask 15 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 9477 mask 15 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 9477 mask 15 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 9477 mask 15 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 9477 mask 15 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 9477 mask 15 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 9477 mask 15 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 9477 mask 15 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 9477 mask 15 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 9477 mask 15 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 9477 mask 15 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 9477 mask 15 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 9477 mask 15 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 9477 mask 15 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 9477 mask 15 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 9477 mask 15 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 9477 mask 15 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 9477 mask 15 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 9477 mask 15 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 9477 mask 15 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 9477 mask 15 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 9477 mask 15 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 9477 mask 15 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 9477 mask 15 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 9477 mask 15 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 9477 mask 15 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 9477 mask 15 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 9477 mask 15 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 9477 mask 15 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 9477 mask 15 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 9477 mask 15 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 9477 mask 15 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 9477 mask 15 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 9477 mask 15 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 9477 mask 15 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 9477 mask 15 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 9477 mask 15 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 9477 mask 15 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 9477 mask 15 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 9477 mask 15 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 9477 mask 15 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 9477 mask 15 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 9477 mask 15 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 9477 mask 15 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 9477 mask 15 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 9477 mask 15 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 9477 mask 15 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 9477 mask 15 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 9477 mask 15 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 9477 mask 15 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 9477 mask 15 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 9477 mask 15 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 9477 mask 15 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 9477 mask 15 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 9477 mask 15 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 9477 mask 15 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 9477 mask 15 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 9477 mask 15 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 9477 mask 15 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 9477 mask 15 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 9477 mask 16 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 9477 mask 16 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 9477 mask 16 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 9477 mask 16 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 9477 mask 16 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 9477 mask 16 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 9477 mask 16 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 9477 mask 16 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 9477 mask 16 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 9477 mask 16 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 9477 mask 16 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 9477 mask 16 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 9477 mask 16 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 9477 mask 16 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 9477 mask 16 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 9477 mask 16 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 9477 mask 16 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 9477 mask 16 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 9477 mask 16 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 9477 mask 16 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 9477 mask 16 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 9477 mask 16 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 9477 mask 16 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 9477 mask 16 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 9477 mask 16 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 9477 mask 16 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 9477 mask 16 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 9477 mask 16 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 9477 mask 16 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 9477 mask 16 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 9477 mask 16 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 9477 mask 16 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 9477 mask 16 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 9477 mask 16 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 9477 mask 16 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 9477 mask 16 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 9477 mask 16 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 9477 mask 16 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 9477 mask 16 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 9477 mask 16 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 9477 mask 16 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 9477 mask 16 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 9477 mask 16 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 9477 mask 16 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 9477 mask 16 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 9477 mask 16 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 9477 mask 16 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 9477 mask 16 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 9477 mask 16 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 9477 mask 16 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 9477 mask 16 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 9477 mask 16 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 9477 mask 17 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 9477 mask 17 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 9477 mask 17 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 9477 mask 17 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 9477 mask 17 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 9477 mask 17 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 9477 mask 17 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 9477 mask 17 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 9477 mask 17 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 9477 mask 17 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 9477 mask 17 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 9477 mask 17 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 9477 mask 17 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 9477 mask 17 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 9477 mask 17 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 9477 mask 17 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 9477 mask 17 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 9477 mask 17 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 9477 mask 17 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 9477 mask 17 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 9477 mask 17 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 9477 mask 17 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 9477 mask 17 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 9477 mask 17 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 9477 mask 17 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 9477 mask 17 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 9477 mask 17 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 9477 mask 17 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 9477 mask 17 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 9477 mask 17 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 9477 mask 17 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 9477 mask 17 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 9477 mask 17 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 9477 mask 17 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 9477 mask 17 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 9477 mask 17 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 9477 mask 17 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 9477 mask 17 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 9477 mask 17 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 9477 mask 17 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 9477 mask 17 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 9477 mask 17 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 9477 mask 17 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 9477 mask 17 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 9477 mask 18 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 9477 mask 18 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 9477 mask 18 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 9477 mask 18 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 9477 mask 18 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 9477 mask 18 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 9477 mask 18 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 9477 mask 18 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 9477 mask 18 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 9477 mask 18 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 9477 mask 18 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 9477 mask 18 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 9477 mask 18 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 9477 mask 18 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 9477 mask 18 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 9477 mask 18 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 9477 mask 18 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 9477 mask 18 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 9477 mask 18 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 9477 mask 18 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 9477 mask 18 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 9477 mask 18 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 9477 mask 18 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 9477 mask 18 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 9477 mask 18 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 9477 mask 18 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 9477 mask 18 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 9477 mask 18 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 9477 mask 18 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 9477 mask 18 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 9477 mask 18 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 9477 mask 18 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 9477 mask 18 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 9477 mask 18 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 9477 mask 18 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 9477 mask 18 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 9477 mask 19 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 9477 mask 19 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 9477 mask 19 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 9477 mask 19 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 9477 mask 19 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 9477 mask 19 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 9477 mask 19 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 9477 mask 19 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 9477 mask 19 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 9477 mask 19 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 9477 mask 19 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 9477 mask 19 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 9477 mask 19 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 9477 mask 19 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 9477 mask 19 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 9477 mask 19 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 9477 mask 19 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 9477 mask 19 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 9477 mask 19 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 9477 mask 19 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 9477 mask 19 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 9477 mask 19 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 9477 mask 19 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 9477 mask 19 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 9477 mask 19 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 9477 mask 19 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 9477 mask 19 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 9477 mask 19 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 9477 mask 19 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 9477 mask 19 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 9477 mask 19 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 9477 mask 19 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 9477 mask 20 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 9477 mask 20 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 9477 mask 20 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 9477 mask 20 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 9477 mask 20 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 9477 mask 20 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 9477 mask 20 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 9477 mask 20 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 9477 mask 20 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 9477 mask 20 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 9477 mask 20 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 9477 mask 20 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 9477 mask 20 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 9477 mask 20 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 9477 mask 20 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 9477 mask 20 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 9477 mask 20 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 9477 mask 20 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 9477 mask 20 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 9477 mask 20 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 9477 mask 20 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 9477 mask 20 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 9477 mask 20 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 9477 mask 20 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 9477 mask 20 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 9477 mask 20 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 9477 mask 20 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 9477 mask 20 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 9477 mask 21 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 9477 mask 21 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 9477 mask 21 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 9477 mask 21 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 9477 mask 21 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 9477 mask 21 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 9477 mask 21 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 9477 mask 21 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 9477 mask 21 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 9477 mask 21 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 9477 mask 21 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 9477 mask 21 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 9477 mask 21 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 9477 mask 21 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 9477 mask 21 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 9477 mask 21 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 9477 mask 21 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 9477 mask 21 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 9477 mask 21 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 9477 mask 21 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 9477 mask 21 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 9477 mask 21 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 9477 mask 22 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 9477 mask 22 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 9477 mask 22 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 9477 mask 22 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 9477 mask 22 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 9477 mask 22 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 9477 mask 22 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 9477 mask 22 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 9477 mask 22 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 9477 mask 22 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 9477 mask 22 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 9477 mask 22 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 9477 mask 22 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 9477 mask 22 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 9477 mask 22 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 9477 mask 22 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 9477 mask 22 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 9477 mask 22 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 9477 mask 22 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 9477 mask 22 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 9477 mask 22 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 9477 mask 22 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 9477 mask 23 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 9477 mask 23 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 9477 mask 23 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 9477 mask 23 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 9477 mask 23 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 9477 mask 23 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 9477 mask 23 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 9477 mask 23 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 9477 mask 23 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 9477 mask 23 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 9477 mask 23 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 9477 mask 23 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 9477 mask 23 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 9477 mask 23 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 9477 mask 23 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 9477 mask 23 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 9477 mask 23 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 9477 mask 23 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 9477 mask 24 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 9477 mask 24 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 9477 mask 24 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 9477 mask 24 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 9477 mask 24 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 9477 mask 24 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 9477 mask 24 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 9477 mask 24 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 9477 mask 24 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 9477 mask 24 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 9477 mask 24 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 9477 mask 24 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 9477 mask 24 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 9477 mask 24 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 9477 mask 24 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 9477 mask 24 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 9477 mask 25 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 9477 mask 25 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 9477 mask 25 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 9477 mask 25 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 9477 mask 25 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 9477 mask 25 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 9477 mask 25 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 9477 mask 25 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 9477 mask 25 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 9477 mask 25 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 9477 mask 25 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 9477 mask 25 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 9477 mask 25 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 9477 mask 25 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 9477 mask 26 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 9477 mask 26 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 9477 mask 26 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 9477 mask 26 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 9477 mask 26 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 9477 mask 26 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 9477 mask 26 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 9477 mask 26 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 9477 mask 26 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 9477 mask 26 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 9477 mask 26 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 9477 mask 26 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 9477 mask 27 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 9477 mask 27 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 9477 mask 27 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 9477 mask 27 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 9477 mask 27 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 9477 mask 27 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 9477 mask 27 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 9477 mask 27 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 9477 mask 27 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 9477 mask 27 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 9477 mask 28 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 9477 mask 28 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 9477 mask 28 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 9477 mask 28 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 9477 mask 28 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 9477 mask 28 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 9477 mask 28 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 9477 mask 28 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 9477 mask 28 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 9477 mask 28 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 9477 mask 29 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 9477 mask 29 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 9477 mask 29 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 9477 mask 29 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 9477 mask 29 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 9477 mask 29 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 9477 mask 29 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 9477 mask 29 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 9477 mask 29 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 9477 mask 29 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 9477 mask 30 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 9477 mask 30 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 9477 mask 30 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 9477 mask 30 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 9477 mask 30 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 9477 mask 30 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 9477 mask 30 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 9477 mask 30 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 9477 mask 31 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 9477 mask 31 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 9477 mask 31 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 9477 mask 31 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 9477 mask 31 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 9477 mask 31 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 9477 mask 31 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 9477 mask 31 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 9477 mask 32 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 9477 mask 32 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 9477 mask 32 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 9477 mask 32 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 9477 mask 32 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 9477 mask 32 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 9477 mask 33 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 9477 mask 33 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 9477 mask 33 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 9477 mask 33 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 9477 mask 33 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 9477 mask 33 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 9477 mask 34 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 9477 mask 34 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 9477 mask 34 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 9477 mask 34 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 9477 mask 34 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 9477 mask 34 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 9477 mask 35 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 9477 mask 35 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 9477 mask 35 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 9477 mask 35 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 9477 mask 35 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 9477 mask 35 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 9477 mask 36 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 9477 mask 36 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 9477 mask 36 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 9477 mask 36 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 9477 mask 37 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 9477 mask 37 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 9477 mask 37 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 9477 mask 37 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 9477 mask 38 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 9477 mask 38 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 9477 mask 38 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 9477 mask 38 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 9477 mask 39 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 9477 mask 39 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 9477 mask 39 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 9477 mask 39 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 9477 mask 40 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 9477 mask 40 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 9477 mask 40 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 9477 mask 40 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 9477 mask 41 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 9477 mask 41 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 9477 mask 41 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 9477 mask 41 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 9477 mask 42 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 9477 mask 42 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 9477 mask 43 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 9477 mask 43 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 9477 mask 44 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 9477 mask 44 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 9477 mask 44 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 9477 mask 44 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 9477 mask 45 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 9477 mask 45 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 9477 mask 46 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 9477 mask 46 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 9477 mask 47 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 9477 mask 47 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 9477 mask 48 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 9477 mask 48 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 9477 mask 49 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 9477 mask 49 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 9477 mask 50 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 9477 mask 50 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 9477 mask 51 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 9477 mask 51 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 9477 mask 52 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 9477 mask 52 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 9477 mask 53 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 9477 mask 53 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 9477 mask 55 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 9477 mask 55 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 9477 mask 56 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 9477 mask 56 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 9477 mask 58 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 9477 mask 58 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 9477 mask 60 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 9477 mask 60 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 9477 mask 62 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 9477 mask 62 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 9477 mask 64 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 9477 mask 64 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 9477 mask 66 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 9477 mask 66 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 9477 mask 69 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 9477 mask 69 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 9477 mask 72 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 9477 mask 72 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 9477 mask 76 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 9477 mask 76 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 9477 mask 80 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 9477 mask 80 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 9477 mask 85 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 9477 mask 85 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 9477 mask 90 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 9477 mask 90 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 9477 mask 97 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 9477 mask 97 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 9477 mask 106 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 9477 mask 106 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 9477 mask 118 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 9477 mask 118 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 9477 mask 135 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 9477 mask 135 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 9477 mask 161 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 9477 mask 161 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 9477 mask 209 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 9477 mask 209 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 9477 mask 334 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 9477 mask 334 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 9477 mask 1 z435 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 27 27 146 P 9775 ops=true :=
  PivotSteps.verify_of_pass 13 27 27 146 P 9775 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 9477 mask 11 9764 z0 z1 step0 (PivotSteps.append 9477 mask 11 9753 z1 z2 step1 (PivotSteps.append 9477 mask 11 9742 z2 z3 step2 (PivotSteps.append 9477 mask 11 9731 z3 z4 step3 (PivotSteps.append 9477 mask 11 9720 z4 z5 step4 (PivotSteps.append 9477 mask 11 9709 z5 z6 step5 (PivotSteps.append 9477 mask 11 9698 z6 z7 step6 (PivotSteps.append 9477 mask 11 9687 z7 z8 step7 (PivotSteps.append 9477 mask 11 9676 z8 z9 step8 (PivotSteps.append 9477 mask 11 9665 z9 z10 step9 (PivotSteps.append 9477 mask 11 9654 z10 z11 step10 (PivotSteps.append 9477 mask 11 9643 z11 z12 step11 (PivotSteps.append 9477 mask 11 9632 z12 z13 step12 (PivotSteps.append 9477 mask 11 9621 z13 z14 step13 (PivotSteps.append 9477 mask 11 9610 z14 z15 step14 (PivotSteps.append 9477 mask 11 9599 z15 z16 step15 (PivotSteps.append 9477 mask 11 9588 z16 z17 step16 (PivotSteps.append 9477 mask 11 9577 z17 z18 step17 (PivotSteps.append 9477 mask 11 9566 z18 z19 step18 (PivotSteps.append 9477 mask 11 9555 z19 z20 step19 (PivotSteps.append 9477 mask 11 9544 z20 z21 step20 (PivotSteps.append 9477 mask 11 9533 z21 z22 step21 (PivotSteps.append 9477 mask 11 9522 z22 z23 step22 (PivotSteps.append 9477 mask 11 9511 z23 z24 step23 (PivotSteps.append 9477 mask 11 9500 z24 z25 step24 (PivotSteps.append 9477 mask 11 9489 z25 z26 step25 (PivotSteps.append 9477 mask 11 9478 z26 z27 step26 (PivotSteps.append 9477 mask 11 9467 z27 z28 step27 (PivotSteps.append 9477 mask 12 9455 z28 z29 step28 (PivotSteps.append 9477 mask 12 9443 z29 z30 step29 (PivotSteps.append 9477 mask 12 9431 z30 z31 step30 (PivotSteps.append 9477 mask 12 9419 z31 z32 step31 (PivotSteps.append 9477 mask 12 9407 z32 z33 step32 (PivotSteps.append 9477 mask 12 9395 z33 z34 step33 (PivotSteps.append 9477 mask 12 9383 z34 z35 step34 (PivotSteps.append 9477 mask 12 9371 z35 z36 step35 (PivotSteps.append 9477 mask 12 9359 z36 z37 step36 (PivotSteps.append 9477 mask 12 9347 z37 z38 step37 (PivotSteps.append 9477 mask 12 9335 z38 z39 step38 (PivotSteps.append 9477 mask 12 9323 z39 z40 step39 (PivotSteps.append 9477 mask 12 9311 z40 z41 step40 (PivotSteps.append 9477 mask 12 9299 z41 z42 step41 (PivotSteps.append 9477 mask 12 9287 z42 z43 step42 (PivotSteps.append 9477 mask 12 9275 z43 z44 step43 (PivotSteps.append 9477 mask 12 9263 z44 z45 step44 (PivotSteps.append 9477 mask 12 9251 z45 z46 step45 (PivotSteps.append 9477 mask 12 9239 z46 z47 step46 (PivotSteps.append 9477 mask 12 9227 z47 z48 step47 (PivotSteps.append 9477 mask 12 9215 z48 z49 step48 (PivotSteps.append 9477 mask 12 9203 z49 z50 step49 (PivotSteps.append 9477 mask 12 9191 z50 z51 step50 (PivotSteps.append 9477 mask 12 9179 z51 z52 step51 (PivotSteps.append 9477 mask 12 9167 z52 z53 step52 (PivotSteps.append 9477 mask 12 9155 z53 z54 step53 (PivotSteps.append 9477 mask 12 9143 z54 z55 step54 (PivotSteps.append 9477 mask 12 9131 z55 z56 step55 (PivotSteps.append 9477 mask 12 9119 z56 z57 step56 (PivotSteps.append 9477 mask 12 9107 z57 z58 step57 (PivotSteps.append 9477 mask 12 9095 z58 z59 step58 (PivotSteps.append 9477 mask 12 9083 z59 z60 step59 (PivotSteps.append 9477 mask 12 9071 z60 z61 step60 (PivotSteps.append 9477 mask 12 9059 z61 z62 step61 (PivotSteps.append 9477 mask 12 9047 z62 z63 step62 (PivotSteps.append 9477 mask 12 9035 z63 z64 step63 (PivotSteps.append 9477 mask 12 9023 z64 z65 step64 (PivotSteps.append 9477 mask 12 9011 z65 z66 step65 (PivotSteps.append 9477 mask 12 8999 z66 z67 step66 (PivotSteps.append 9477 mask 12 8987 z67 z68 step67 (PivotSteps.append 9477 mask 12 8975 z68 z69 step68 (PivotSteps.append 9477 mask 12 8963 z69 z70 step69 (PivotSteps.append 9477 mask 12 8951 z70 z71 step70 (PivotSteps.append 9477 mask 12 8939 z71 z72 step71 (PivotSteps.append 9477 mask 12 8927 z72 z73 step72 (PivotSteps.append 9477 mask 12 8915 z73 z74 step73 (PivotSteps.append 9477 mask 12 8903 z74 z75 step74 (PivotSteps.append 9477 mask 12 8891 z75 z76 step75 (PivotSteps.append 9477 mask 12 8879 z76 z77 step76 (PivotSteps.append 9477 mask 12 8867 z77 z78 step77 (PivotSteps.append 9477 mask 12 8855 z78 z79 step78 (PivotSteps.append 9477 mask 12 8843 z79 z80 step79 (PivotSteps.append 9477 mask 12 8831 z80 z81 step80 (PivotSteps.append 9477 mask 12 8819 z81 z82 step81 (PivotSteps.append 9477 mask 12 8807 z82 z83 step82 (PivotSteps.append 9477 mask 12 8795 z83 z84 step83 (PivotSteps.append 9477 mask 12 8783 z84 z85 step84 (PivotSteps.append 9477 mask 12 8771 z85 z86 step85 (PivotSteps.append 9477 mask 12 8759 z86 z87 step86 (PivotSteps.append 9477 mask 12 8747 z87 z88 step87 (PivotSteps.append 9477 mask 13 8734 z88 z89 step88 (PivotSteps.append 9477 mask 13 8721 z89 z90 step89 (PivotSteps.append 9477 mask 13 8708 z90 z91 step90 (PivotSteps.append 9477 mask 13 8695 z91 z92 step91 (PivotSteps.append 9477 mask 13 8682 z92 z93 step92 (PivotSteps.append 9477 mask 13 8669 z93 z94 step93 (PivotSteps.append 9477 mask 13 8656 z94 z95 step94 (PivotSteps.append 9477 mask 13 8643 z95 z96 step95 (PivotSteps.append 9477 mask 13 8630 z96 z97 step96 (PivotSteps.append 9477 mask 13 8617 z97 z98 step97 (PivotSteps.append 9477 mask 13 8604 z98 z99 step98 (PivotSteps.append 9477 mask 13 8591 z99 z100 step99 (PivotSteps.append 9477 mask 13 8578 z100 z101 step100 (PivotSteps.append 9477 mask 13 8565 z101 z102 step101 (PivotSteps.append 9477 mask 13 8552 z102 z103 step102 (PivotSteps.append 9477 mask 13 8539 z103 z104 step103 (PivotSteps.append 9477 mask 13 8526 z104 z105 step104 (PivotSteps.append 9477 mask 13 8513 z105 z106 step105 (PivotSteps.append 9477 mask 13 8500 z106 z107 step106 (PivotSteps.append 9477 mask 13 8487 z107 z108 step107 (PivotSteps.append 9477 mask 13 8474 z108 z109 step108 (PivotSteps.append 9477 mask 13 8461 z109 z110 step109 (PivotSteps.append 9477 mask 13 8448 z110 z111 step110 (PivotSteps.append 9477 mask 13 8435 z111 z112 step111 (PivotSteps.append 9477 mask 13 8422 z112 z113 step112 (PivotSteps.append 9477 mask 13 8409 z113 z114 step113 (PivotSteps.append 9477 mask 13 8396 z114 z115 step114 (PivotSteps.append 9477 mask 13 8383 z115 z116 step115 (PivotSteps.append 9477 mask 13 8370 z116 z117 step116 (PivotSteps.append 9477 mask 13 8357 z117 z118 step117 (PivotSteps.append 9477 mask 13 8344 z118 z119 step118 (PivotSteps.append 9477 mask 13 8331 z119 z120 step119 (PivotSteps.append 9477 mask 13 8318 z120 z121 step120 (PivotSteps.append 9477 mask 13 8305 z121 z122 step121 (PivotSteps.append 9477 mask 13 8292 z122 z123 step122 (PivotSteps.append 9477 mask 13 8279 z123 z124 step123 (PivotSteps.append 9477 mask 13 8266 z124 z125 step124 (PivotSteps.append 9477 mask 13 8253 z125 z126 step125 (PivotSteps.append 9477 mask 13 8240 z126 z127 step126 (PivotSteps.append 9477 mask 13 8227 z127 z128 step127 (PivotSteps.append 9477 mask 13 8214 z128 z129 step128 (PivotSteps.append 9477 mask 13 8201 z129 z130 step129 (PivotSteps.append 9477 mask 13 8188 z130 z131 step130 (PivotSteps.append 9477 mask 13 8175 z131 z132 step131 (PivotSteps.append 9477 mask 13 8162 z132 z133 step132 (PivotSteps.append 9477 mask 13 8149 z133 z134 step133 (PivotSteps.append 9477 mask 13 8136 z134 z135 step134 (PivotSteps.append 9477 mask 13 8123 z135 z136 step135 (PivotSteps.append 9477 mask 14 8109 z136 z137 step136 (PivotSteps.append 9477 mask 14 8095 z137 z138 step137 (PivotSteps.append 9477 mask 14 8081 z138 z139 step138 (PivotSteps.append 9477 mask 14 8067 z139 z140 step139 (PivotSteps.append 9477 mask 14 8053 z140 z141 step140 (PivotSteps.append 9477 mask 14 8039 z141 z142 step141 (PivotSteps.append 9477 mask 14 8025 z142 z143 step142 (PivotSteps.append 9477 mask 14 8011 z143 z144 step143 (PivotSteps.append 9477 mask 14 7997 z144 z145 step144 (PivotSteps.append 9477 mask 14 7983 z145 z146 step145 (PivotSteps.append 9477 mask 14 7969 z146 z147 step146 (PivotSteps.append 9477 mask 14 7955 z147 z148 step147 (PivotSteps.append 9477 mask 14 7941 z148 z149 step148 (PivotSteps.append 9477 mask 14 7927 z149 z150 step149 (PivotSteps.append 9477 mask 14 7913 z150 z151 step150 (PivotSteps.append 9477 mask 14 7899 z151 z152 step151 (PivotSteps.append 9477 mask 14 7885 z152 z153 step152 (PivotSteps.append 9477 mask 14 7871 z153 z154 step153 (PivotSteps.append 9477 mask 14 7857 z154 z155 step154 (PivotSteps.append 9477 mask 14 7843 z155 z156 step155 (PivotSteps.append 9477 mask 14 7829 z156 z157 step156 (PivotSteps.append 9477 mask 14 7815 z157 z158 step157 (PivotSteps.append 9477 mask 14 7801 z158 z159 step158 (PivotSteps.append 9477 mask 14 7787 z159 z160 step159 (PivotSteps.append 9477 mask 14 7773 z160 z161 step160 (PivotSteps.append 9477 mask 14 7759 z161 z162 step161 (PivotSteps.append 9477 mask 14 7745 z162 z163 step162 (PivotSteps.append 9477 mask 14 7731 z163 z164 step163 (PivotSteps.append 9477 mask 14 7717 z164 z165 step164 (PivotSteps.append 9477 mask 14 7703 z165 z166 step165 (PivotSteps.append 9477 mask 14 7689 z166 z167 step166 (PivotSteps.append 9477 mask 14 7675 z167 z168 step167 (PivotSteps.append 9477 mask 14 7661 z168 z169 step168 (PivotSteps.append 9477 mask 14 7647 z169 z170 step169 (PivotSteps.append 9477 mask 14 7633 z170 z171 step170 (PivotSteps.append 9477 mask 14 7619 z171 z172 step171 (PivotSteps.append 9477 mask 14 7605 z172 z173 step172 (PivotSteps.append 9477 mask 14 7591 z173 z174 step173 (PivotSteps.append 9477 mask 14 7577 z174 z175 step174 (PivotSteps.append 9477 mask 15 7562 z175 z176 step175 (PivotSteps.append 9477 mask 15 7547 z176 z177 step176 (PivotSteps.append 9477 mask 15 7532 z177 z178 step177 (PivotSteps.append 9477 mask 15 7517 z178 z179 step178 (PivotSteps.append 9477 mask 15 7502 z179 z180 step179 (PivotSteps.append 9477 mask 15 7487 z180 z181 step180 (PivotSteps.append 9477 mask 15 7472 z181 z182 step181 (PivotSteps.append 9477 mask 15 7457 z182 z183 step182 (PivotSteps.append 9477 mask 15 7442 z183 z184 step183 (PivotSteps.append 9477 mask 15 7427 z184 z185 step184 (PivotSteps.append 9477 mask 15 7412 z185 z186 step185 (PivotSteps.append 9477 mask 15 7397 z186 z187 step186 (PivotSteps.append 9477 mask 15 7382 z187 z188 step187 (PivotSteps.append 9477 mask 15 7367 z188 z189 step188 (PivotSteps.append 9477 mask 15 7352 z189 z190 step189 (PivotSteps.append 9477 mask 15 7337 z190 z191 step190 (PivotSteps.append 9477 mask 15 7322 z191 z192 step191 (PivotSteps.append 9477 mask 15 7307 z192 z193 step192 (PivotSteps.append 9477 mask 15 7292 z193 z194 step193 (PivotSteps.append 9477 mask 15 7277 z194 z195 step194 (PivotSteps.append 9477 mask 15 7262 z195 z196 step195 (PivotSteps.append 9477 mask 15 7247 z196 z197 step196 (PivotSteps.append 9477 mask 15 7232 z197 z198 step197 (PivotSteps.append 9477 mask 15 7217 z198 z199 step198 (PivotSteps.append 9477 mask 15 7202 z199 z200 step199 (PivotSteps.append 9477 mask 15 7187 z200 z201 step200 (PivotSteps.append 9477 mask 15 7172 z201 z202 step201 (PivotSteps.append 9477 mask 15 7157 z202 z203 step202 (PivotSteps.append 9477 mask 15 7142 z203 z204 step203 (PivotSteps.append 9477 mask 15 7127 z204 z205 step204 (PivotSteps.append 9477 mask 15 7112 z205 z206 step205 (PivotSteps.append 9477 mask 15 7097 z206 z207 step206 (PivotSteps.append 9477 mask 16 7081 z207 z208 step207 (PivotSteps.append 9477 mask 16 7065 z208 z209 step208 (PivotSteps.append 9477 mask 16 7049 z209 z210 step209 (PivotSteps.append 9477 mask 16 7033 z210 z211 step210 (PivotSteps.append 9477 mask 16 7017 z211 z212 step211 (PivotSteps.append 9477 mask 16 7001 z212 z213 step212 (PivotSteps.append 9477 mask 16 6985 z213 z214 step213 (PivotSteps.append 9477 mask 16 6969 z214 z215 step214 (PivotSteps.append 9477 mask 16 6953 z215 z216 step215 (PivotSteps.append 9477 mask 16 6937 z216 z217 step216 (PivotSteps.append 9477 mask 16 6921 z217 z218 step217 (PivotSteps.append 9477 mask 16 6905 z218 z219 step218 (PivotSteps.append 9477 mask 16 6889 z219 z220 step219 (PivotSteps.append 9477 mask 16 6873 z220 z221 step220 (PivotSteps.append 9477 mask 16 6857 z221 z222 step221 (PivotSteps.append 9477 mask 16 6841 z222 z223 step222 (PivotSteps.append 9477 mask 16 6825 z223 z224 step223 (PivotSteps.append 9477 mask 16 6809 z224 z225 step224 (PivotSteps.append 9477 mask 16 6793 z225 z226 step225 (PivotSteps.append 9477 mask 16 6777 z226 z227 step226 (PivotSteps.append 9477 mask 16 6761 z227 z228 step227 (PivotSteps.append 9477 mask 16 6745 z228 z229 step228 (PivotSteps.append 9477 mask 16 6729 z229 z230 step229 (PivotSteps.append 9477 mask 16 6713 z230 z231 step230 (PivotSteps.append 9477 mask 16 6697 z231 z232 step231 (PivotSteps.append 9477 mask 16 6681 z232 z233 step232 (PivotSteps.append 9477 mask 17 6664 z233 z234 step233 (PivotSteps.append 9477 mask 17 6647 z234 z235 step234 (PivotSteps.append 9477 mask 17 6630 z235 z236 step235 (PivotSteps.append 9477 mask 17 6613 z236 z237 step236 (PivotSteps.append 9477 mask 17 6596 z237 z238 step237 (PivotSteps.append 9477 mask 17 6579 z238 z239 step238 (PivotSteps.append 9477 mask 17 6562 z239 z240 step239 (PivotSteps.append 9477 mask 17 6545 z240 z241 step240 (PivotSteps.append 9477 mask 17 6528 z241 z242 step241 (PivotSteps.append 9477 mask 17 6511 z242 z243 step242 (PivotSteps.append 9477 mask 17 6494 z243 z244 step243 (PivotSteps.append 9477 mask 17 6477 z244 z245 step244 (PivotSteps.append 9477 mask 17 6460 z245 z246 step245 (PivotSteps.append 9477 mask 17 6443 z246 z247 step246 (PivotSteps.append 9477 mask 17 6426 z247 z248 step247 (PivotSteps.append 9477 mask 17 6409 z248 z249 step248 (PivotSteps.append 9477 mask 17 6392 z249 z250 step249 (PivotSteps.append 9477 mask 17 6375 z250 z251 step250 (PivotSteps.append 9477 mask 17 6358 z251 z252 step251 (PivotSteps.append 9477 mask 17 6341 z252 z253 step252 (PivotSteps.append 9477 mask 17 6324 z253 z254 step253 (PivotSteps.append 9477 mask 17 6307 z254 z255 step254 (PivotSteps.append 9477 mask 18 6289 z255 z256 step255 (PivotSteps.append 9477 mask 18 6271 z256 z257 step256 (PivotSteps.append 9477 mask 18 6253 z257 z258 step257 (PivotSteps.append 9477 mask 18 6235 z258 z259 step258 (PivotSteps.append 9477 mask 18 6217 z259 z260 step259 (PivotSteps.append 9477 mask 18 6199 z260 z261 step260 (PivotSteps.append 9477 mask 18 6181 z261 z262 step261 (PivotSteps.append 9477 mask 18 6163 z262 z263 step262 (PivotSteps.append 9477 mask 18 6145 z263 z264 step263 (PivotSteps.append 9477 mask 18 6127 z264 z265 step264 (PivotSteps.append 9477 mask 18 6109 z265 z266 step265 (PivotSteps.append 9477 mask 18 6091 z266 z267 step266 (PivotSteps.append 9477 mask 18 6073 z267 z268 step267 (PivotSteps.append 9477 mask 18 6055 z268 z269 step268 (PivotSteps.append 9477 mask 18 6037 z269 z270 step269 (PivotSteps.append 9477 mask 18 6019 z270 z271 step270 (PivotSteps.append 9477 mask 18 6001 z271 z272 step271 (PivotSteps.append 9477 mask 18 5983 z272 z273 step272 (PivotSteps.append 9477 mask 19 5964 z273 z274 step273 (PivotSteps.append 9477 mask 19 5945 z274 z275 step274 (PivotSteps.append 9477 mask 19 5926 z275 z276 step275 (PivotSteps.append 9477 mask 19 5907 z276 z277 step276 (PivotSteps.append 9477 mask 19 5888 z277 z278 step277 (PivotSteps.append 9477 mask 19 5869 z278 z279 step278 (PivotSteps.append 9477 mask 19 5850 z279 z280 step279 (PivotSteps.append 9477 mask 19 5831 z280 z281 step280 (PivotSteps.append 9477 mask 19 5812 z281 z282 step281 (PivotSteps.append 9477 mask 19 5793 z282 z283 step282 (PivotSteps.append 9477 mask 19 5774 z283 z284 step283 (PivotSteps.append 9477 mask 19 5755 z284 z285 step284 (PivotSteps.append 9477 mask 19 5736 z285 z286 step285 (PivotSteps.append 9477 mask 19 5717 z286 z287 step286 (PivotSteps.append 9477 mask 19 5698 z287 z288 step287 (PivotSteps.append 9477 mask 19 5679 z288 z289 step288 (PivotSteps.append 9477 mask 20 5659 z289 z290 step289 (PivotSteps.append 9477 mask 20 5639 z290 z291 step290 (PivotSteps.append 9477 mask 20 5619 z291 z292 step291 (PivotSteps.append 9477 mask 20 5599 z292 z293 step292 (PivotSteps.append 9477 mask 20 5579 z293 z294 step293 (PivotSteps.append 9477 mask 20 5559 z294 z295 step294 (PivotSteps.append 9477 mask 20 5539 z295 z296 step295 (PivotSteps.append 9477 mask 20 5519 z296 z297 step296 (PivotSteps.append 9477 mask 20 5499 z297 z298 step297 (PivotSteps.append 9477 mask 20 5479 z298 z299 step298 (PivotSteps.append 9477 mask 20 5459 z299 z300 step299 (PivotSteps.append 9477 mask 20 5439 z300 z301 step300 (PivotSteps.append 9477 mask 20 5419 z301 z302 step301 (PivotSteps.append 9477 mask 20 5399 z302 z303 step302 (PivotSteps.append 9477 mask 21 5378 z303 z304 step303 (PivotSteps.append 9477 mask 21 5357 z304 z305 step304 (PivotSteps.append 9477 mask 21 5336 z305 z306 step305 (PivotSteps.append 9477 mask 21 5315 z306 z307 step306 (PivotSteps.append 9477 mask 21 5294 z307 z308 step307 (PivotSteps.append 9477 mask 21 5273 z308 z309 step308 (PivotSteps.append 9477 mask 21 5252 z309 z310 step309 (PivotSteps.append 9477 mask 21 5231 z310 z311 step310 (PivotSteps.append 9477 mask 21 5210 z311 z312 step311 (PivotSteps.append 9477 mask 21 5189 z312 z313 step312 (PivotSteps.append 9477 mask 21 5168 z313 z314 step313 (PivotSteps.append 9477 mask 22 5146 z314 z315 step314 (PivotSteps.append 9477 mask 22 5124 z315 z316 step315 (PivotSteps.append 9477 mask 22 5102 z316 z317 step316 (PivotSteps.append 9477 mask 22 5080 z317 z318 step317 (PivotSteps.append 9477 mask 22 5058 z318 z319 step318 (PivotSteps.append 9477 mask 22 5036 z319 z320 step319 (PivotSteps.append 9477 mask 22 5014 z320 z321 step320 (PivotSteps.append 9477 mask 22 4992 z321 z322 step321 (PivotSteps.append 9477 mask 22 4970 z322 z323 step322 (PivotSteps.append 9477 mask 22 4948 z323 z324 step323 (PivotSteps.append 9477 mask 22 4926 z324 z325 step324 (PivotSteps.append 9477 mask 23 4903 z325 z326 step325 (PivotSteps.append 9477 mask 23 4880 z326 z327 step326 (PivotSteps.append 9477 mask 23 4857 z327 z328 step327 (PivotSteps.append 9477 mask 23 4834 z328 z329 step328 (PivotSteps.append 9477 mask 23 4811 z329 z330 step329 (PivotSteps.append 9477 mask 23 4788 z330 z331 step330 (PivotSteps.append 9477 mask 23 4765 z331 z332 step331 (PivotSteps.append 9477 mask 23 4742 z332 z333 step332 (PivotSteps.append 9477 mask 23 4719 z333 z334 step333 (PivotSteps.append 9477 mask 24 4695 z334 z335 step334 (PivotSteps.append 9477 mask 24 4671 z335 z336 step335 (PivotSteps.append 9477 mask 24 4647 z336 z337 step336 (PivotSteps.append 9477 mask 24 4623 z337 z338 step337 (PivotSteps.append 9477 mask 24 4599 z338 z339 step338 (PivotSteps.append 9477 mask 24 4575 z339 z340 step339 (PivotSteps.append 9477 mask 24 4551 z340 z341 step340 (PivotSteps.append 9477 mask 24 4527 z341 z342 step341 (PivotSteps.append 9477 mask 25 4502 z342 z343 step342 (PivotSteps.append 9477 mask 25 4477 z343 z344 step343 (PivotSteps.append 9477 mask 25 4452 z344 z345 step344 (PivotSteps.append 9477 mask 25 4427 z345 z346 step345 (PivotSteps.append 9477 mask 25 4402 z346 z347 step346 (PivotSteps.append 9477 mask 25 4377 z347 z348 step347 (PivotSteps.append 9477 mask 25 4352 z348 z349 step348 (PivotSteps.append 9477 mask 26 4326 z349 z350 step349 (PivotSteps.append 9477 mask 26 4300 z350 z351 step350 (PivotSteps.append 9477 mask 26 4274 z351 z352 step351 (PivotSteps.append 9477 mask 26 4248 z352 z353 step352 (PivotSteps.append 9477 mask 26 4222 z353 z354 step353 (PivotSteps.append 9477 mask 26 4196 z354 z355 step354 (PivotSteps.append 9477 mask 27 4169 z355 z356 step355 (PivotSteps.append 9477 mask 27 4142 z356 z357 step356 (PivotSteps.append 9477 mask 27 4115 z357 z358 step357 (PivotSteps.append 9477 mask 27 4088 z358 z359 step358 (PivotSteps.append 9477 mask 27 4061 z359 z360 step359 (PivotSteps.append 9477 mask 28 4033 z360 z361 step360 (PivotSteps.append 9477 mask 28 4005 z361 z362 step361 (PivotSteps.append 9477 mask 28 3977 z362 z363 step362 (PivotSteps.append 9477 mask 28 3949 z363 z364 step363 (PivotSteps.append 9477 mask 28 3921 z364 z365 step364 (PivotSteps.append 9477 mask 29 3892 z365 z366 step365 (PivotSteps.append 9477 mask 29 3863 z366 z367 step366 (PivotSteps.append 9477 mask 29 3834 z367 z368 step367 (PivotSteps.append 9477 mask 29 3805 z368 z369 step368 (PivotSteps.append 9477 mask 29 3776 z369 z370 step369 (PivotSteps.append 9477 mask 30 3746 z370 z371 step370 (PivotSteps.append 9477 mask 30 3716 z371 z372 step371 (PivotSteps.append 9477 mask 30 3686 z372 z373 step372 (PivotSteps.append 9477 mask 30 3656 z373 z374 step373 (PivotSteps.append 9477 mask 31 3625 z374 z375 step374 (PivotSteps.append 9477 mask 31 3594 z375 z376 step375 (PivotSteps.append 9477 mask 31 3563 z376 z377 step376 (PivotSteps.append 9477 mask 31 3532 z377 z378 step377 (PivotSteps.append 9477 mask 32 3500 z378 z379 step378 (PivotSteps.append 9477 mask 32 3468 z379 z380 step379 (PivotSteps.append 9477 mask 32 3436 z380 z381 step380 (PivotSteps.append 9477 mask 33 3403 z381 z382 step381 (PivotSteps.append 9477 mask 33 3370 z382 z383 step382 (PivotSteps.append 9477 mask 33 3337 z383 z384 step383 (PivotSteps.append 9477 mask 34 3303 z384 z385 step384 (PivotSteps.append 9477 mask 34 3269 z385 z386 step385 (PivotSteps.append 9477 mask 34 3235 z386 z387 step386 (PivotSteps.append 9477 mask 35 3200 z387 z388 step387 (PivotSteps.append 9477 mask 35 3165 z388 z389 step388 (PivotSteps.append 9477 mask 35 3130 z389 z390 step389 (PivotSteps.append 9477 mask 36 3094 z390 z391 step390 (PivotSteps.append 9477 mask 36 3058 z391 z392 step391 (PivotSteps.append 9477 mask 37 3021 z392 z393 step392 (PivotSteps.append 9477 mask 37 2984 z393 z394 step393 (PivotSteps.append 9477 mask 38 2946 z394 z395 step394 (PivotSteps.append 9477 mask 38 2908 z395 z396 step395 (PivotSteps.append 9477 mask 39 2869 z396 z397 step396 (PivotSteps.append 9477 mask 39 2830 z397 z398 step397 (PivotSteps.append 9477 mask 40 2790 z398 z399 step398 (PivotSteps.append 9477 mask 40 2750 z399 z400 step399 (PivotSteps.append 9477 mask 41 2709 z400 z401 step400 (PivotSteps.append 9477 mask 41 2668 z401 z402 step401 (PivotSteps.append 9477 mask 42 2626 z402 z403 step402 (PivotSteps.append 9477 mask 43 2583 z403 z404 step403 (PivotSteps.append 9477 mask 44 2539 z404 z405 step404 (PivotSteps.append 9477 mask 44 2495 z405 z406 step405 (PivotSteps.append 9477 mask 45 2450 z406 z407 step406 (PivotSteps.append 9477 mask 46 2404 z407 z408 step407 (PivotSteps.append 9477 mask 47 2357 z408 z409 step408 (PivotSteps.append 9477 mask 48 2309 z409 z410 step409 (PivotSteps.append 9477 mask 49 2260 z410 z411 step410 (PivotSteps.append 9477 mask 50 2210 z411 z412 step411 (PivotSteps.append 9477 mask 51 2159 z412 z413 step412 (PivotSteps.append 9477 mask 52 2107 z413 z414 step413 (PivotSteps.append 9477 mask 53 2054 z414 z415 step414 (PivotSteps.append 9477 mask 55 1999 z415 z416 step415 (PivotSteps.append 9477 mask 56 1943 z416 z417 step416 (PivotSteps.append 9477 mask 58 1885 z417 z418 step417 (PivotSteps.append 9477 mask 60 1825 z418 z419 step418 (PivotSteps.append 9477 mask 62 1763 z419 z420 step419 (PivotSteps.append 9477 mask 64 1699 z420 z421 step420 (PivotSteps.append 9477 mask 66 1633 z421 z422 step421 (PivotSteps.append 9477 mask 69 1564 z422 z423 step422 (PivotSteps.append 9477 mask 72 1492 z423 z424 step423 (PivotSteps.append 9477 mask 76 1416 z424 z425 step424 (PivotSteps.append 9477 mask 80 1336 z425 z426 step425 (PivotSteps.append 9477 mask 85 1251 z426 z427 step426 (PivotSteps.append 9477 mask 90 1161 z427 z428 step427 (PivotSteps.append 9477 mask 97 1064 z428 z429 step428 (PivotSteps.append 9477 mask 106 958 z429 z430 step429 (PivotSteps.append 9477 mask 118 840 z430 z431 step430 (PivotSteps.append 9477 mask 135 705 z431 z432 step431 (PivotSteps.append 9477 mask 161 544 z432 z433 step432 (PivotSteps.append 9477 mask 209 335 z433 z434 step433 (PivotSteps.append 9477 mask 334 1 z434 z435 step434 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex9477

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness9477 : BoundedSquare 13 27 :=
  LiftTwo.bounded 13 27 Ex9477.P 9775 Ex9477.ops (by decide) (by decide) Ex9477.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness9477
