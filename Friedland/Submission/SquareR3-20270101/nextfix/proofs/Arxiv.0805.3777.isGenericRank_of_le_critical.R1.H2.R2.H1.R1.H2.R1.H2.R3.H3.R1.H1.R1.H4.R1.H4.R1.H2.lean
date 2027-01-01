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
namespace Friedland.Binary.Ex10571
def P : Array Point := #[(1730,1626942045,436829706),(789,279654870,2075647965),(1553,1882850038,1647868020),(1824,321156893,124663446),(862,1982945637,1693609306),(83,82982132,1452132273),(531,1809169557,339750447),(1978,172331949,1815535497),(1048,1928812092,347793725),(996,1501784277,735110585),(830,1982304446,1137037238),(1881,1781038886,538346968),(1606,1160929501,251712667),(1700,1467801606,1281599747),(622,840301858,1978730933),(1983,1799301887,949862147),(977,1514584569,1429377622),(734,1126513961,375421997),(1195,591919775,28354855),(1827,1120535700,1012807867),(1860,1742959379,1463039110),(448,505736120,880265136),(1034,1824257226,1932945848),(286,462141251,1222160303),(578,1922081540,1878628774),(287,1459160068,1092210450),(1548,1266588393,1970340144),(195,1772239433,668825185),(1267,2039604539,1393574050),(1638,900704545,766977396),(514,1244885562,834602863),(2022,591010721,1798863669),(1864,967576897,1412220039),(1091,1057969379,538873794),(2013,1417866153,329451410),(1445,1376959694,1203879804),(1660,2139447417,1483530582),(1233,1503722855,26706790),(1848,1969116265,983449165),(301,2109817607,1592518862),(636,1703652654,169809667),(203,767440974,721375304),(1495,176894649,1587025038),(152,696482299,98132473),(1841,1315941700,1168917222),(1742,247711696,603192010),(1401,1044630971,289561555),(677,1260733319,515676113),(967,1353231108,1636740428),(1147,719987868,2046829676),(207,1814790274,1034715790),(725,408835464,756398638),(890,521915031,1310256346),(648,34808624,618213111),(1252,1570861146,1446122919),(1312,582049600,771378691),(1870,251543978,1267611671),(419,1514691333,2033464790),(1980,473435403,1915434175),(1132,798993181,1360963151),(907,1706353949,1833466523),(1773,366106817,1333752371),(1068,714115951,284207179),(534,915109645,1536780856),(128,1752160034,666358979),(1649,133557283,833260668),(1882,216052999,1607361187),(1124,1681734194,889955855),(1876,314302462,1780055150),(29,1836791344,1397652931),(192,1498236292,173351567),(1474,469812644,3273240),(1721,97139417,1276844229),(817,1754752483,412981596),(1455,1232367925,1500194904),(1690,1361947903,718122171),(1608,1954244506,343768707),(1369,2011160784,514141865),(1281,1147181399,479098916),(3,1293151277,1368804792),(1254,1461554039,962363293),(1011,158907136,813140537),(1696,57330933,1525464956),(1777,267240858,1879957417),(683,1363651929,1446921218),(500,404844947,1220095878),(1496,1302101825,1878055300),(667,1782596400,889930967),(1442,1236849552,67743405),(1783,257044076,863861957),(129,840115819,1871936140),(392,196563161,1507167639),(1879,794869472,1218637571),(1163,1790667275,898134686),(455,2105643473,1658256193),(489,249207195,1422054833),(1646,78151306,1522578875),(1982,1300310307,100458616),(292,46464060,355784292),(1645,417880883,956386546),(1113,2063798945,137194806),(918,2084545023,556685569),(187,397224214,1506494508),(165,1542136638,338629339),(2035,266062846,958560924),(656,1029146437,1132954663),(1793,452209614,1900406016),(1041,1561553961,1046394899),(2044,1719590222,1950000746),(1911,131178804,1205607894),(1003,2012125949,1297031561),(224,1458887003,1622391200),(618,48925210,148519),(1129,1168736655,1898107441),(597,914009483,83558984),(1448,1332728302,1062108200),(256,217970063,699959212),(1122,1795087286,670139982),(682,558173714,1799026172),(1669,150333093,1002643443),(1889,474227261,107067079),(1107,154558024,1737412745),(417,1389262413,1766777584),(1974,646524736,1879083251),(1236,752250573,2092028920),(1121,936450293,1744647791),(1204,387229747,891500814),(590,131087648,403729711),(912,1081551160,1178028060),(188,1003156676,2146238876),(1222,84565126,2068107859),(1635,1280941624,1359547747),(650,216726713,2101466835),(1179,1501784961,179244121),(496,2122218817,1798406735),(595,840259237,1558116119),(377,428113304,280293314),(388,558631907,2119183004),(1683,769991648,31630905),(383,1942181276,862895051),(68,1571095398,2039137799),(1255,1009781506,1457099878),(2010,1800292578,896542378),(1345,1937683573,678985238),(533,1972425212,7286011),(976,1223568632,458540731),(142,363836570,30690365),(184,1498293055,1540441862),(1391,1444484618,1620821491)]
def ops : ℕ := 0x2fffc001000c000001c0040014008002c006002800d0024010003800c003c0110050012004c015fffc0160068019005c018007401b007801c008c01f00800240088021009402a00a402700cc02b00a003100b002600b802d00c003200bc03400d403600dc03800e803900f403b00fc03cfffc03e0100042010404301100450118047012404b012004a013404c013c04e014005301440520154054015c05a01700580158059016ffff017805d018005f018406401880630194068019806701a406d01ac06c01a807101bc07001d407201b807701d007301d807b01e007901e807c01f807d01fc0800208081020c084021408a0218087022c0890223fff023008f023408e02400910248094024c0960254097026009c026409b026809d027c0a002780a1028c0a802880a4fffc0a602940aa029c0a902ac0ac02b40ae02c00b802c40b202cc0af02d40b402dc0b602ec0b902f40c003080bc02f80ba032c0c403040c502fc0c303180c903200cd031c0ca03400ccfffc0d1034c0ce033c0d203500d603540db035c0dc03600e003740d9037c0da03780e103880e303900e703940e603a00ea03a7fff03b80ec03ac0ef03c00f103c80ed03cc0f703d00f503d80f803e40fb03f40fe03e80ff03f01020404100041c1040414106040c108042410a043810b0430111043c112044010d044c117047011404581150460119046ffff046811d049011f0478120048c121048812504a8129049812704ac12804b012d04b813204bc130fffc13404c413304d813504dc13804e813b04e413c04f413e04fc14305001410508144051814705241450528148052c14e053414c053c150054c151055415205501570558159056015a0573fff057815b0574164057c16105881660580165059c16305a016a05a416c05b416b05b816f05c417005c817605d417705e417305e3fff05e817405ec17c05f417e060417f0610182060c18006141860620187062418b062818c063418e064018f064819506441930664194065c19a065819c066019e06801a1067c19b06741a9fffc1a6068c1a506901a806881ac06a81af06c41ab069c1ad06b81b206cc1b006dc1b406d41b906d81b806e81bb06f01bd06fc1befffc1c007041c207101c307141c6071c1c807241cc07281cd072c1ce073c1d307441d007501d207541d807581d707641da076c1dc07841dd07781df07801e2078c1e407941e707a41e6fffc1ee07a01ec07a81ed07ac1ef07c01f207d01f107e41f307d41f707e01fa07f01fd07f81f607fc1fb080020408042030808206081c20dfffc205082c20c082420e082020f084020a0844212084c21408542170858219086c218087021d087c21e0880221086822308902220898225089c22808a422b08a822d08b822c08c7fff08bc23008d023208d423608cc23708e023908f023b08e823d08fc23e090024209042430918245091c2440920249092824b093424ffffc250095824e0930251096025b0948253095025a0954257096425d098825c097c25e0980261098c2650990266099c26809a826b09a426e09b426c09c826f09cc27509c027109dc27409e7fff09d827809ec27c09e827d0a0427f09f82800a082830a1028c0a1428d0a182870a202890a2828b0a3c2900a382a00a442920a53fff0a582970a4c2950a682980a6429c0a6c29e0a742a10a7c2a20a8c2a60a942a40ab42ab0ac82a70aa42ac0aa02af0ac42b00ad82aa0ab82b30ad02b90ae02b70ae82bd0ad42bc0afc2bb0af82c00b042c40b0ffff0b182c20b202c50b242c70b342cc0b382ca0b2c2cf0b442d30b482d00b5c2d40b582d80b6c2d90b542da0b77fff0b702e10b882de0b7c2e50b802e60b8c2e70ba02e40bb42e90bb82eb0ba82ec0bc02f10bc82ef0bcc2f40bd42f70be02f90bd82fa0bec2fd0bf03000bfc2fe0c0c3010c10307fffc3020c143080c2430a0c403060c3030d0c2c30e0c3c3130c443140c543160c683170c743190c8031b0c703120c7831f0c843270c98322fffc3290ca83280cac32e0cb432c0cbc3300cc43c10f083c30cc83c40f183c50f243ca0f1c3c80f2c3d10f303cd0f483ce0f3c3d00f503d30f543d60f6c3d70f603d90f683dc0cdc3dd0f7bfff0f803e20f843e30f943e40f9c3e80fa43e60fa83eb0fb03f10fd83ee0fb43ef0fc03f20fd43f30fdc3f80fd03f90fec3fc0fe83fffffc4000ff44021004406101c40310144081030404102840f102440d104440e102c410104c415104841a1058418106c41e105c414106441c107c4211080424108c4261094336fffc42210a042710a842b10a442c10b442f10c443010b843210cc43710d043d10e443510d843810e844010ec43e110444210fc444110c446fffc4481114449111c44a112c44c113444e113c4501144456114c4541148455115c45f11604591170460116845d11784611198462118c464119c468119446b11a446a11b44710cd3fff11b046e11bc47011d447211cc47711d047611e047b11e447d11f048011f848211fc481120c48412144861220489121c48a123448cfffc490122c48e123c49112484951260493125049a125c496127049b127849f12744a112804a212904a6128c4a5129c4a812b04a912ac4ad12b84b012bc4b212c44aa12d84b312e433312d04b512ebfff12f84bb12dc4bd12fc4c012f04c113084c4130c4c713144c613304ca13204cb13384cf13244d213404cd13444d4134ffff13544da13644db13704d813744d613784df13804e2138c4e113944e413984e8139c4ea13b84ec13ac4ed13a44ef13c44f213d04f513c04f313dc4fc13e04f913f44fa13ec4fe0cd7fff13fc500140c505140450214185091410507142050a143850c142c50d144050f1444512144c5141458518145c51b146851d146451e1470520147ffff1494521148c52214a052a1490526149c52c14a453014ac52d14c452e14bc53214cc53514e053614ec53714e453a14f053e14fc54014f4541150854615105431514338fffc5471528549152054d152c550153054e153c552155055715445561554558156855b156455c157c563157855d15805611590565158bfff15a4567159856a15a056c15b456b15b856f15e457115d057015cc57515e057615dc57a15ec57c160457d15f857f1600582160c584161c5861614588162858c163458e162458b0ceffff1648595164c58f1640594165c596166059d1668599166c59c167c59e16805a2168c5a416845a6169c5ab16945a816a45ac16c85b116a85ad16bc5aefffc5b316d05b516d85b716e05bb16e85b916f85bd17045bf16f05c017085c417145c317185d2171c5ca17245c817305cb17385cd17445d017545d4174c5d6175c33cfffc5da17605d917705de176c5e117745e3177c5e017945e217905e717ac5e917985ec17c05f117a05ed17bc5ea17e45f217cc5f417d45f6fffc5f717f45fa17f85f817ec5fc17fc600180860318046041818605182060a181c609182c60c184060f18386111848613185461818506171870619185861a187c61b18a061d0ce7fff188061e1884622188c6251890626189c62b18a863418b862d18c863018a462f18d463118cc63618ec63718e463818f063a18f463efffc63f1904640190c642191464419186491920647193464e192864f193065019446521950655194c6591958658196865e1970657196c65f19746601988661198c6641994667199833a19a0669fffc66b19b066d19b867019c466f19c867319dc67519d067619e867919ec67819f067d19f867f1a086801a106861a146811a0c6881a3468b1a1ffff1a286901a3068f1a446921a386961a506931a5c6991a5469b1a706981a786a01a7c69a1a746a21aa86a11ab06a91a946a31abc6ad1aac6ae1ac46b01ad86b20cfc6b4fffc6b51adc6b31ae46ba1aec6b81afc6be1af46c11af06c21b0c6c51b006c61b106c81b2c6c91b286cd1e0c6ce1e086d01e147861e10787fffc7891e287931e2078b1e3c7901e3478c1e387911e647961e507951e487971e6079c1e6879b1e7879d1e7c7a11e887a01e907a61e8c7a71e947a81eac7a91ea87af1b3c33dfffc6cc1eb07ae1ec47ad1ecc7b01ec87b51ed07b91edc7b61ee07ba1eec7bf1ef07c01f047be1f087c41ef47c31f187c71f287c91f146d1fffc7c81f307cd1f2c7ce1f407cf1f447d21f4c7d51f507d81f587d91f5c7e01f687df1f6c7dc1f847dd1f787e21f8c7e81f907e61f9c7eb1fa47ec1fa87ed1f947ef1fc46d20d1bfff1fc87f01fd07ee1fe07f61fd47f71fcc7f91fe87fb1ff080020087fd200c80d1ffc7fe201080120188092014807202080f203880b202bfff2044812205881020308142068815204c819206c8172060820207481c208481f2078822208c827209082520a082620a482a20ac82f20b082d20c083120cc83420b883a1b50347fffc83220d483620dc83820fc83c20f883d20ec84020e48442108843211484721288412118849212c848213084f213485121388502148853fffc85421588572154859216085a217085b218885f2178861217486021908632194867219886821ac86921b086a21b886f21c487221cc86d21c087421d487821e887621dc6d30d17fff21f06d521e487b21fc87d220087e22048822210885221c883222488b221888a2230888223488e2240891223c89222508932254897fffc89622606d7226489a227489c227c8a0227889b22848a722888a322908a822a88a522988a922ac8ac22b48af22c08b122b88b222cc8b622e08b922d08b522e88b722ec8bd1b60348fffc8be22f08c223008bf23108c1230c8c523188c723208ca23308d023248cb233c8cd23488ce234c8d123508d523588da235c8d923608dc23748dbfffc8df23808de23848e2239c8e323948e823908e923988eb23a88ec23b48ef23c88ee23c08f123d08f323e88f523e08f623dc8fc23ec8fe23e48fd23fc90024046dd0d2890224109032417fff241890a241c9092430908242c90d2438911244c90f2440914246091624549172448919247091b247491e248891a247c921fffc920248c928249092524a892c249c92d249893124a492e24ac93224bc93024cc93524d893a24d093724e093924ec93c250093d250893f24f8941251c94825149441b5833e251bfff252494d252c943253094e253c94a2544953254095425589522554957256495a257495b2570958257895f258496025889632590965259c966fffc96a25a496825c496b25b096d25cc97525c096f25b897625c897425dc97825e498025ec97d25e897e260497f260897c260c98426189872620985262498b26386db0d2ffff0d2498a2634992263c993264498c265899426789952640998265c999266899b267499c268099f26849a226a09a326909a526a89a60d37fff269c9ad26b09ae26ac9af26c09b326a49b226c49b726d49b426ec9b626e09bd26e89b926f09be27089c026fc9c627049c327109c527249d0272c9c727209ca27389cd1b6834e2747fff274c9cf27509cc27589d527489d827709d9275c9db27689df27789e227749e027849e327909e827a49e527989ea279c9ee27b3fff27ac9ed27c09f427bc9f227c49f727cc9f527d89f827e49fd27f89fc27e8a0027fc9fb2808a012810a032814a06281ca092820a0d2828a0f282ca0c2840a0e2848a1128506dc0d3ca16fffca132864a152860a172870a1a287ca1b2874a202878a232898a272894a2b2888a2128a0a2428a4a2d28b8a3228b0a2f28a8a3128cca3028dbfff28d0a3528dca3928e8a3828eca3f28f4a3c28f8a422904a462900a432920a452910a47292ca4a2924a4c2934a4e2944a50293ca532954a542958a522960a5a1b9c3512967fff295ca5c296ca5f2974a5e2998a602988a652984a63299ca6429b4a6a29aca6c29b8a6f29c0a7129e0a7229dca7429e8a7329d7fff29d8a7929eca8129f0a8029fca7e29f4a822a10a852a0ca872a24a862a2ca8d2a28a8c2a38a882a3ca912a40a952a4ca942a48a962a5ca982a6ca992a70a9d2a7caa12a786de0d30aa32aa8aa02aa7fff2aa0aad2aacab12ab8aac2abcab32ac8ab02ae0ab42adcab62ad4ab92aecaba2af0abd2d14abe2b00b462d0cb482d13fff2d24b472d2cb4a2d30b4e2d3cb512d34b502d58b572d48b582d54b532d68b542d6cb5d2d64b5e2d80b5c2d7cb642d84b622d98b632da0b672d94b692dacb6a2db4ac11b7c350fffcabf2db0b702dbcb762db8b722dc4b732dd0b752ddcb792de0b7a2df0b7b2df4b7e2dfcb802e0cb812e08b852e18b882e3cb842e27fff2b20b872e28b8c2e40b8b2e38b8d2e44b932e54b922e5cb942e58b982e68b9c2e64b9b2e74ba72e78ba02e7cba32e94ba12e88ba42e98ba82ea4bac2ea8bad2eacbaf2b1c6e10d4caa42eb8bb02ec4bb32ec8bb82edcbba2ed0bb92ef0bb6fffcbb52eecbbd2f04bbe2f0cbbf2f00bc22f14bc42f18bc82f1cbc92f28bcb2f34ac92f38bcc2f3ffff2f48bd12f54bd02f4cbd72f60bd42f6cbdd2f58bda2f64bdc2f78bdf2f84be02f90be22f94be62fa0be32f9cbeb2fa8bee2fb4be92fc4bec2fc0a9a1b64318fffcbef2fccbf22fd4bf42fd8bf72fe0bfb2ffcbf93004bfd2fe8bfc2ff8c003008c033010c083014c06301cc0a302cc0c3034c09303bfff3044c12303cc143040c133054c173060c163068c1b3070c193074c1f3080c223078c253084c24308cc2c30a8c26309cc2930a0c2b30bcc2e30b4c3030c4c3230ccc362b286e20d5bfff30dcc3930d0c3530e0c3a3100c3b30f0c3e30f4c4130fcc423110c453118c48311cc433124c4a312cc4c3134c4f3138c503144c53fffcc543148c553158c583164c573168c5c3178c5b3180c5d317cc623184c633190c66319cc6531a0c6a31a4c6b31b4c6e31c0c6c31bcc7331c4c7431c8c7531d8c7b31e4acb1ba0352fffcc7731e8c7831f0c7d31f8c803204c853218c7f3208c84320cc87322cc883228c893230c8e324cc8d3240c8f3248c943244c963254c993268c973263fff326cca13270c9f3278ca03274ca23290ca5328cca632accaa329cca832a4cad32c0cac32b8caf32cccb432c4cb232d4cb732d8cb832e4cbb32f4cba2b086ea0d03fff32f8cbf32f0cc63310cc03304cc2330ccc93314cc73338cca333cccc3320cd03344ccb3348cd43334cd5334ccd63360cd7336ccd9fffccdc3368cdd3378ce1337cce0338cce633a0ce2339ccea33a4ce433accec3394ced33d8cef33b8cf033c4cf233d0cf333d4cf733e0cfa33e4cfc33f8d0033f4cfb33fcacc1ba43543407fff3410d033408d053418d073420d0a3424d12342cd0d3438d0f3430d113440d15344cd143458d173460d1c346cd193468d1d347bfff3480d1f3484d22348cd253490d2634a8d2734a4d2d34a0d2b34b0d2f34b8d3034ccd3434dcd3234c4d3534d8d3c34e4d3834e8d3d34ecd3f3500d4234f8d45350cd412b386ed0d6bfff3510d46352cd473520d4c3534d493528d553544d503538d4f3548d56355cd54354cd5b3564d583568d5c3578d5f3580d5d358cd653590d66fffcd61359cd693588d6a35acd6835b0d6e35bcd7335b4d7035d0d7535c8d7635e0d7935e8d7c35f4d7b35dcd713608d7e35fcd833600d843604d86361cd853620ad01bac355fffcd8c3628d8b3634d893638d8f3648d913640d94364cd973654d993658d9b367cd9a3678d983680da13674da23670da33690da5369cda8fffcdaa3698da936b4dab36b0dae36bcdb036c8db136ccdb436e0db536e4db636dcdba36f4dbc36f8dc036ecdbf3714dc83704dc33708dc4372cdc73724dc63728dcc2b3c6ef0d9cdcefffcdcf3734dd23740dd13760dd5374cdd63750dd9375cdda376cddc3778de13780ddd377cde33790de237acde637a0de5379cde937b4dea37b3fff37c0dee37c4df237d0df337d8def37dcdf537e0e0037e8df937ecdfc37f4dfe3808dff3824e013814e063820e033810e0a3834e07382ce0e3844e0c383cacd1bb0357384ce10fffce153848e143858e173864e1a3870e183878e1b3874e1f3888e2338b0e203884e253890e2738a4e2d38ace2f38b8e2838c7fff38cce3638d4e3038c8e3438e8e3838dce3c3900e3938f8e3b38f4e4438fce413908e433918e4b3914e473930e493920e4a3934e523944e533938e54393ce503954e572b486ee0d67fff3958e583964e5c396ce5a3974e61398ce5e397ce603988e6539a4e6a39ace6c39b4e6f39c0e6e39c4f053c10e753c18f083c1cf0a3c2cf0cfffcf0d3c24f0e3c40f0f3c48f133c44f143c58f183c5cf193c54f1c3c68f243c74f1b3c78f203c8cf1f3c84f253c9cf293ca0f263cacf2a3cb8f2d3cc0f3139d8ad11bd03643cb3fff3cbcf373cd0f323cd8f333cd4f393cf0f383ce8f3b3cf8f3f3cf4f443d00f423d0cf453d2cf463d20f4a3d1cf493d30f4d3d3ffff3d38f503d48f533d50f573d44f593d54f563d60f5a3d6cf5c3d7cf613d74f5e3d88f653d8cf643d98f683d9cf6d3da4f6c3da8f6b3dc4f6f3db8f703dc8f733de0e732b546f00d98f763dd0f79fffcf7a3dd4f773decf7c3df8f7d3e04f803e10f823e18f833e1cf893e30f853e20f8a3e50f8e3e2cf8f3e34f913e40f96fffcf923e4cf9a3e54f983e64f973e6cf9c3e7cfa23e80fa53e74fa33e9cfa13e90fa83e98fa93eb0faa3eb8fab3eccfad3ec0fb13ec8faf3ed0fb53edcfb63ee0fb939c8adc1bc43681bcbfff39dcfba3ef8fbc3eecfbf3f00fc23f10fc13f18fc33f14fc73f34fc93f38fca3f20fcb3f30fcf3f40fd63f4cfd23f44fd83f50fd539e7fff3f5c6f53f6cfdd3f68fd93f7cfde3f84fe03f8cfe43f88fe53f9cfe63fa0fea3fa4feb3fb0fed3fbcfee3fc0ff13fc8ff63fccff53fdcffa3fd0ff93fe0e7b2b4c6f30d94e643ff3fff3ffcffe3ff500340090004005006401d0094011005402100a402d00c4035010403900f40550114049017404d018406501639d101b407d0144077fff408101e407102140890234091027409502c40a102640a502a40ad02d40bd03040c903540b903140cd03440d903740e903840ed03d40f103f3998aa21b803231a983692b59040fffd041410903e410d04741250454111046412104a412d04d413104e414104f414d055414505441490564169059415ffff0da86f62b5d05b417506241710614179060418d05f4191065419906741a506841ad06f41a906e41b106d41c907141c107341d107641d507841e507a41f507b41fce782b9c6a40db3fff39f507e420107c4209081420d0884211087421508a421908b4231089423508e4241091423d09242550934251098425d09a426509b4270e7a427509efffd0a0428d0a2427d0a142950a442a50a6429d0aa42b90a842b10ab42b50af42d10b242d90b342c10b142dd0b842e90b942f90bd42ed0bc42fd0c039f0ac31bdc341fffd0c1430d0c443090ca43250c643150cc43210c743350cf432d0d143410ce43550d643490db434d0d743650d843710da43750e0437d0de43850e4fffd0e243950e7438d0e643a10ec43a50ea43b50ee43ad0ef43c10f443c90f143d50f643dd0fa43e10fb43e50fc43f50ff43f91014401104440910b440ce812b506f80d6ffff2b9910944151074421106442910d443d10e44411134455114445d10c44651114461116446911c446d121447911d447d1234495120fffd1222ba1124449912744a912944b112844b512f44c913044b912b44d113644cd13744d513844ed13a44e513e44f113d450d13f450114145091464511145451d14839f8ad91c2436d452bfff452514b453114d453d15145391534551155455d15245711564565158456d15a458d15d457915f4581164458916645851694597fff45a116745a916c45b916d45c117145ad17245d517445cd17c45d917845ed17945e917745f917f460917d46011834605184461518a4619189461d188463d18c4634e882ba46f90dc3fff1bf4e7f462d1903a25192464d194464519546591974661199466d19c46751a0467919a467d1a146951a2468d1a6469d1aa46911a93a2ffff1bf8e8a46a11ac46ad1ae46bd1b046c51b446c91b346e91b546e11b646dd1bc46f91bd46ed1c047091c346e51c147111c547191c946fd1cb47351ce471d1d13a30aea1bfc36bfffd1ca47411c8474d1d247511cf47551d647651da47611db47751df475d1e247811de47851dc478d1e447a11e547a91e747991ed47b91ec47bd1f1fffd1f247d11f847c11f347d91f947dd1fa47d51fb47f91fc47f51ff4b392c54b1d2c64b212c94b3d2cb4b292d04b312d54b492d34b592d14b512cd4800e832b6870a0d63fff0db92d74b612014b712da4b652dd4b792db4b7d2e04b852e24b952e34b9d2e44ba12e64bad2e94bb12ea4bb92ef4bb52f04bc52f20dcbfff48112f34bd12f74bd52f94be12f64be92fb4bf52fc4bfd3024c152fe4c013064c053044c0d3074c293094c2d30d4c2130c4c393104c3d3114c553134c492023a40aeb1c1837129a7fff4c591e94c513174c613194c6d31a4c7131d4c8131f4c793234c913214c953224cb53274ca93284ca532c4c9932e4cad32f4cc13314cc9203fffd3334cd533429a13364ce53374ce133f4ce933c4ced3404d1133d4d0533e4d093434d153464d2d3474d213494d3134f4d393564d4534d4d293524814e8d2b607070d70aec4d50e2a4d57fff4d4d3504d5d3584d6535b4d8135a4d7135e4d7535f4d893654d853694d8d3644d993674da136a4db136b4dcd370fffd36d2bbd36e4dbd3714dc8e264dd53764dd13794de93774de137b4df137d4e0d37f4df93804e053824e113854e213864e2538c4e293904e353874e393914e3d20b3a48af11be836f4e4bfff483138b4e553934e513984e653964e6d3974e7d39a4e7139e4e753a24e813a34e853a44e953a84e993a74ea53aa4ead3ad4ebffff4eb13ae4ec13b248393b14ecd3b64ed13b74ed53ba4ee13b94ef13bb4ef93bf4ef53c04f053c24f193c54f1d3c34f113c84f293c94f413cb4f353d14f313ce4840e8e2bc07080dcffff3a3d3cf4f493d44f4d3d64f553d848353da4f5d3dc4f653dd4f793db4f893df4f953e04f853e94f8d3e44f993ea4f9d3e84fc93edfffd3eb483ce934fb13ee4fbd3f34fc13f14fd13f84fd93f54fe93fb4fdd3f94ff14014ffd3fd4ff9400500d404501940550094075021409502d40a503140d503d2123a44aed1a9c374fffd40e50414145045415504d4125059419506d41e505d418507141a507d420508542350754225095426509142750a142950b542a50ad42c50bffff50c143150b943250cd43450e143550d943b50dd43950f943a50f144050f544150fd4445115442510d446511d449512944c512144d513944f512d4504844e952bc870b0ddffff5148e975151451514d4565155457516145b516945d5179459517d45c5181461518d4625191467519946851ad46551b146951a946dfffd4713a6146e51bd47051c947c51cd47851d147551d947751e9479520547d520148751ed47e51fd482520d48452154865221489522948d522d48c523948f52452143a50af41c30384fffd2135241492524d4955261496525d499525149c526d49d528149a528549e52954a352914a2527d4a6529d4a852a54aa52ad4ad52b14af52b9219fffd4b252c54b052d14b752e14b552cd4b952d94bb52e94bc52fd4c052f54be53054c553094c353194c453294c8531d4c953354cb53314ce53514d2486ce9a2b6c70d0d83fff5340aa5534d4d1533d4d5536d215535d4d653614d953694dc53794dd537d4e053894e1538d4e753954e453994e853a54ef53a94ed2bd54ee53c94f3485bfff53ad4ec53c14f753d14f153d54f653e54fb53e94f854014fe53f1501540d4ff53f55025415504541d508541950a542d50d5431510545121a39a0aa71b8c325544bfff486150e5445515544d50f5459518545d509546551a547151b5479524547d52154755205489523549552854a5526549d52a54ad21754c552dfffd52e54bd52c54dd53354e153254d553654c153454e953d54e553b54fd53c550554054f9542550d5445515546551d548552554c552d54e552954d4874e962b8070e0d7870ffffd54f554121e5551552554d55155695575555556556155d556d55c5579559557d56155915605595566558d56255a156755ad569fffd21c55a871255b156e55bd57755c157155c956d55d957555e157355e557a55d157b55f157d560158455fd58155f95835615588561d582562558a561958b563121f3a6caee1c40375fffc6fb1b906fc1c4c7001c087111c507151c587171c6c7181c6471a1c7471c1c9c7251c987281ca472d1ca872b1cbc72c1cb87301cd3fff1cc47321c847011b986c71aa068919a864b18b060d17b85cf16c059115c855314d051513d84d712e049911e845b10f041d0ff83df563558f564158e56495914884eab2bdc7330e2d594564ffff56755975655598567159a5659599567d5a2566d59e56855a056955a4569d5a356995a856b15aa56a55ae56ad5af56b55b0fffd5b556c95b156cd5bc56e15b756e95b456d95b956ed5bd57015c257055c557115bf56f95c3571d5c657215c9572d5cc57295d157355cf57395d057495da57512203a64af61cd437d574d5d5fffd5dd57595d757655dc576d5d857855e3577d5e257795e557815ed57b15e657c95f057ad5f157b95ef57cd5f457d55f857effff57d95f757e55fa57f1600582960b57f960c583960f58356865a2168b5a1d68c5a3568a5a2568e5a3d6925a416935a456955a596945a5d6995a6d69d5a716104888e9c2c207360e196115813fff3a756125a616a05a7969a5a8d69f5a856a25a956aa5a9d6a65aa56a85ab56ac5aad6ae5ac16b25ac56af5ad16b55acd6b6fffce9e5add61357f56145ae16b95ae96bb5af16be5af56bf5b016c45b256c15b096c55b196c75b216cc5b296ce5b456cd5b416d45b2d6d35b3d6d25b556d6585522a3a9caf31d1038357fffff5b696d95b616df5b756db58616de5b5d6dc5b816e45b856e55b996e85bad6e35ba56e75ba96ee5bc16ed5bb16ef5bc56f65bcbfff5bcd6f55bd160157916f75be16f95bf16fb5bf56fa5c0d6fe5bfd7045c017025c157075c197095c2970c5c2d7085c357105c3970f5c497155c457145c6961c488cea92be47460e17fff5c4cea85c5d71c5c6d7185c597215c757195c8971e5c7d7235c957275c917265ca97285ca572b5cb572c5cbd72e5cc17315cc9735fffd7333ab17345cdd7385cd973a5d0d73b5ce573d5cf173e5d117405d1d7425d057465d157485d2574a5d2d74c5d3574e5d3d7515d417525d517535d5575658592243ab4b071d1c3873aa9617fffd7575d657585d6975b5d717615d817635d8975f5d917655d757665da17675da97695dad76c5db976d5dbd7715dd17735dd7fff5dc0eaf58657725dd97785de577b5ddd7805df977a5df177f5e057845e097865e0d7855e1d7885e2d78e5e2578d5e3d7915e297975e317905e4d7925e5161a48b0eae2c147490e23fff5e657955e617965e8d79a5e6d22d5e7579f5e797a05e957a15e897a45ea97ab5e9d7a65eb17a85ebd7a95eb97ad5ec57b25ed57b748ad7b45ecd7b0fffd7bd5ed97b95ee17bc5f017ba5f097be5f057c65f1d7bf5f0d7c45f257c55f217ca5f417cc5f397d35f457cb5f497cd5f3d7d55f657d6581522e3a00ac41c0c34248c17dc5f5d7d45f757d85f6d7de5f7ffff5f8d7e15f897e45f817e55f9d7e85fb17ee5fa57e65fad7ea5fb57ef5fc17f25fc57f35fd57f45fdffff48c57fa5fd97fb5ff17f85ff97ff5ff58016001803600980560118076021806602580a602d80d603980f60458106049813605980c6051815607161b48bceb32be07370dd98171ce0eb1fffceb4606581a606d81d6079820607d827608d8226085824609582860a982b60b182660b982960b583160c982f60c1833fffc7453add8353ac183960e183460d983a60ed83c60f583f60f98426101841611584761118436121849611984f612984c613584e61458526141857615584b58752323ad8b0b1d20389fffd209482120748cd23448d523948e923f48d923748f923b48f123d48e1240490524a4925245492d250493124d494524e494d24f495bfff49492554951243489920647ad1cc46b518e45bd15044c511243cd0d442d509641dd05840e501a3fecfdc3ef4f9e3dfcf603d04f22614d854616585b617161e4960eb92bfc74a0e2bfff3ad4ec049a985a495d268616185d617d861618185e6199862618d864619586761a586861ad86a61b186d61b986f61c587061c98733ac9259fffce9f61e125a49c187461e587661dd87f61ed87a61f1880620587d61f988362098846219885621d889622188a6235890622d88f6239891624d892588125b3ae0afb1ce83783aebfff49a562962318966255897626589a62758a2626189f626d89e62718a0628d8a162918a562a58a6629d8ab62a98a862b58ac62bbfff3aed62b62bd26b62c58b262c18b462d58b662e18b762e98bb62f58bc62fd8b963018c162f98c263158c4630d8c763218cb63198cf63258cd63298cc633962c49b0ec72c1874c0e33fff1c7d22748298d449718d6634d8d0635d8da63458d563618dc636d8dd63658e063798df63858e563998e863898e363a98e463ad8e71d2d26d63b3fff63a522949d18ed63bd8ee63c18f263cd8f463d98fb63d58f863dd8f963f98fa63f18fd63fd900640d906640990164119056421907642d909587d25d3a80add1c7835d3a0bfff4909606644590a643590c6451915644d917646191b6449920645991a646591d647991c647d9216489924648d925649d92664a0ec649c992b58bbfff64b192d64c192964a992e64d193864d593164c993764cd93a64d993c64e593e64ed93d64fd94065099416519944650d945651d94f65216074918e842b147040d0d94afffd95165492736541954654d95765559586559a476569a496921a4a6931a4b6939a4d6945a4f6951a506955a566949a53695da5afffd2766965a5b656da586565a5c657da606979a656999a5f699da6969b5a6a69a1a6b69b1a6f69b9a7269c5a7069d1a7369d5a766975a7769e9a7869e595c58a926e3b28b0a1d34390fffd26f2c259496575a7b6579a7c69f5a7e69fda856a1da896a11a866a3da8a6a2da886a35a8c6a51a8e6a4da906a49a956a5da916a58b0dfffd271658994b6a65a986a699606a75a9b6a79a9c6a8daa56a91aa66ab1aa76ab5aaf6aa1aa96aadab06ab9aaa6acdab26ac5ab76ad5ab46ae5ab8658d62d49d4ecd2c3074e0e3562f6587fff65356306595abb6ae9abd6ad9ac56af1ac26b0dac66b11ac76b29ac96b31ac86b2dacf6b39acd6b49ad16b4dad06b55ad458c7fff58c996665bdad66b61ad96531adb6b5dadc6b69ae36b89ae56b85ae46b99ae76ba5ae86ba9aeb6bb1aef6bb5aee6bc1af36bc5af26be1af46bd596e58cd2773b20b0f1d4838ffffd63458ddaf76be59646be9af66bedb006c11b026c05b066c0db056c21b096c29b076c2db0c6c39b0d6c3db106c45b126c4db146c5564865a3fff5885b166c5db196c61b1a6c91b1f6c89b206c85b256c8db266c9db286ca5b2e6ca9b2c6cb5b2f6cadb316cc9b356ccdb306cd9b376ce1b3965cd63549ecebe2bf473c0deffff65c597065c9b436cd1b3e6d01b416d1db3f6d11b456d2db4a6d09b486d19b4e6d25b506d3db4c6d35b546d49b536d59b516d5db55fffd9756d619746d759766d7db5e6d81b636d89b616d95b676d91b686d99b6a6da5b736db9b6b6db5b6c6dbdb716dc1b726dd9b776dd1b756df1b7e6df597958e127d3b24b101d3c38efffd24765dd6086dfd9786e01b816e0db826e15b846e19b876e25b8a6e21b8d6e39b906e31b8b6e3db926e45b946e4db9c6e59b9b6e7597bfffd63665f92446e55b9e6e7dba06e89ba36e85ba76eadbaa6e95ba46ea1ba66ebdba96eb5bac6ec1bb16ed5bb36ed1bb26ef5bae6ef1bba6ef9bc065e963b4a1cece2c387510e4bfff1cf8afa660997c6f0dbc16eedbc26f11bbf6f19bc96f15bc76f21bca6f3dbcd6f31bcb6f45bce6f49bdb6f41bd36f71bd96f79bda1d4197dfffcadf6f51bdd6f899816f81bdf6f85be36f9dbe86f91beb6f95bec6fb9be66fa5bea6fbdbed6fc5bf26fc1bf36fe1bfe6fe5bfb6fe9bfd6ff197f58e527c3af0b011ce4379fffd9806ffdc007009c037005c047015c067025c087029c07702dc0d7039c0c7049c0f7041c11705dc1c7075c1a7065c187821c21706ffff7079983707dc237081c227095c247099c2970b1c28709dc2a70adc3670b5c2e70c1c3170ddc3b70e1c3c70e5c3e70e9e0b78a5e0a70fde0e78adc3d661d64949e4ecc2c447540e4ffff4894ade66119853a859896629c407105c427115c437111c46711dc487131c497129c4e7141c4b7159c557135c597161c5a715dc5d3b2cb156637fff716d28866419917171992717dc5e7181c627199c647185c6371a9c68719dc6571adc697831c6c7841e097835e127845e0f7851e1771b9993588925f3a88ae11c8035f71b7fff6651c6f784de187865e1c7855e167875e1a786de1e7889e1f78a1e20789de2a7885e2c78b5e2e78c1e2f78c5e477919e357929c74fffd99571d5e3778d1e3378d9e3278e1e3d78e5e3b78e9e3c78fde3e7901e4c7905e4b7921e497935e4e793de857941e547949e51794de577955c77663d64d49e0ecf2c587530e53fff71d9c7871e528979596037965e5a659dc7a7975e58796de5c7979e5f7995e697981e6779a1e6679a9e6c79b9e7679ade6f79b5e71fffd28a71edc7d580998e71f9c7c79c1e7979d1e7279cde7a79f1e7579dde7879ede7f7a19e8a79f5e897a11e887a2de7e7a39e8d7a1de8f7a55e8c720d996592d28b3b40b121d543917203fff57a19977211c4f6661c817a41c857a51e937a49e967a61e977a45e9a7a65e9c7a6dea37a75ea47a95e9e7a99ea987321ca872564a72099996671c7ffffdc877219eaa7aa1ea77225eab7ab1ead7abdeae7ac5eb07ad1eb27ad5eb67ace1d07ae9eb8872e1ef87a21ce7ade1e97ae5c88666d5e748a0e672a986e50c93fff58e999e6669c8c7af1c967af5ebb7229ec57b09ec67b0dec47b25ec77b29ec87b35ecb7b31ecf87a9ed187b5ece881e20e882220c5931c8bfffd99f7255c987b41ed37b51ed26675ed87b55ed67b5ded97b69edc7b85edb7b89ee57b8dee48829ee9882622788461eb874dee68899ee7725d9a158f527a3afcafe1cf437c723bfff3b099a07251c997ba9c9b7ba1ca37bb1eeb7bbdef07bb5eee7bc5ef37bd1ef687c9ef97bca2297bd62457c0222888ae2488918ed17273fff6689c9a7279ca07be1ef77bedf017275f037be9f047c09f077c19f057c21f097c2df0d7c2a22d88c224788b220d87ba1cf7c3224b7c39c9f669163c49fcec32c087410e01ca1fffcb143a159887291c8d7289ca572a9ca97299cb372d1ca772d5ca872ddcb672e1cb972edcbd72e9cc072f1cbe7305cc272fdcc5fffcb137311cc33a19cc6669dcd47349cc97329cab7245c72714dc2f7055bf66f5dbb86e65b7a6d6db3c6c75afe6b7dac06a85a82698df108991f0f73219a3593928c3b48b171d58395fffd63e66a19a97c45f13734df127c7dcd97359f147c55f167c61f177c65f207c89f24893df257c6a24a899a2657c862678a162698a0d9aafffd6406731f23731dcd8735df277ca5f267ca1f2d7cc5f2b7cb1f2f7cc1f2a7cc9f337cb9f3489aa26b89b624e88be21087c61d27cfa26e7cd5cdc672d64f4a40ed32c607570e5bfff49856247355cdb7cd9f407cddf387375f397cfdf427d05f437d11f457d1df487d1a2868a11f4b893228a8a31f498a262a28a222a3fffdcde737d2607d296237d31f537d35f4f733df507d49f4e7d45f547d55f587d59f5d8a95f5e7d822a48a1e268892622a882e1ec8735f578b81f6273859ce594528f3b50b191d603977369ce0fffd9cd73cdccc7d7dce37d85f657da1f647d8df677da5f667da9f6b7dbdf6d8a362a77db22a68aa62a88b162c48b0e2c28b07fff7391ce66745ce2739dcf27dc5f6e7dc1f727dd1f737dd9f7e7dddf7c7df5f757e0a2c78b19f7f8ab228f89c225188ca21387d21d57e062ca7e11cf467a96524a44ed82c687590e61cf17e03fff73d5f857e0df867e1df897e21f8b7e31f8d7e39f8a7e3df907e4a2ae7e462cb8b8a2c88b862cd8b962e48b8e2ff8b9e58b73dffff7e4dcf67e55f947e59f9c7e79f9d7e89fa17e6dfa67e7dfa47e81fa77e8dfa57ea62e68b262aa8a2e26c893622e883e1f08745fad8c01fac73e19eb594128d3b54b1c1d6c39a673ffff3a8dc937ea1cfb73e5d1173e9fb27eadfaa7eb9fb37ed1fb07ebdfb57ec5fbb7ef9fba7ef21d97f15fbf7ef658a87525a99630ed9674dcfefffdfc073f5cfc7401fc173a1fc27f25fc77f11fc67f0dfca7f21fcb7f75fd97f79fda7f6dfcc875a58d7f725ab96aa58e989a3017f7dcff67416264988ea42b8c7220d87fff3b6996a6699263675129270d1cad72b1cb27f35fcf7f39fd07f45fd27f81fd37f8dfe27f95fe17f91fea7fa61f896b25ca97a25c9fffced74a0525e73a99d267559d77419fe67fa1fef744dd107fb1ff27fc1feb7fe1ffb87e5ff97ff61da7fea606981e1f397225b096465e78c0a01874499ed595528e3b94b241d8c3a273c196b72c19eefffdceb7395ce97409d15740dd16745dd187465d147485d1d7469d1c7479d20747dd23746dd2274c9d3174bdd3074959ecfffdd3574d996974cdd347491d0573b1ccd72b9c8f71c1c5170c9c136fd1bd56ed9b976de1b596ce9b1b6bf1add6af9a9f6a01a6197a63047f9dd3867c56544a4cedb2c7875d0e73fff7f519d67ff9ffc8001fff8006002801200380160078aae0088ba22e98c1631e8c0e3218c82326973e31f8c8e32297aa60897ae60967be01b801bfff806600a805e01c806a01e807601f87d61d78c9221288d2231894226f8c262eb8b322ad8a3a62797ba5f0972e5b2964e6258c9607574dd9d8589d2643a94ae21c8c3627413fff73b8ed67405d077421d2674fdd39749dd2974edd4074e9d5074f1d3d74f9d437511d4f7505d4e7551d537545d707549d577554eddfffdd6d75b9d717569d4774add0973b5ccb72bdc9071c5c5270cdc146fd5bd66eddb986de5b5a6cedb1c6bf5ade6afdaa06a05a6298a23068085d8c68256574a50ee02c7c75e0e7529667c1642fffd9dc75ca0098081fee8092022809602780da217808e21588522ec8ca62ea8c2232a8d123438d0a3418d0233f8cfa33dfffd29959059df67c9d6f802e026803200d80e602980de02a8d15ff380e203c80ea32c8c362ee8b3e2b08a46272894e23b88621f6877a6298d1e03b75cd9f459652a63b9cb261d943a4fffdd75594d65c803a04180a203e80f603f810a04081120438156056816605a8122045815e074816205d817a05b817209681de07a8257fff596164581d9d7881e2079824e07c825e07d817e04780b60107fc5fd67eddf987de5f5a7cedf1c7bf5ede7afdea07a05e62790de2497323b98265d74682d65a4a54ee62c947640e8d986fffd9d9743129767752a77429d0b743dff581260117fb607f803e046826a04b81fa23388da0949836237896a60a991662c99126c0fffd29b4a019da75e59f367d9d5681820b2826207b75ddd0d820a10f827a09b876e0d1834a1fa8866252991a60f982e5ec97365ae963e6c18d1a14d75d99f9599d2a93ba0b271d983a55959d5875761d88c1e30bfffe1e182859a5756e30a8dee37d8df23808d2237e8dfe3848e1662a8e0a64b8e0664799226499b0e64d9bfbfff596dd7b75ea09c67d5d8d820209d885a21c88d61f789523ba89ce2928c3a3498c9e6c28bbe2d08ac664e98ba61097c65d296b65949bfe387827dd9367dd6684aa0eeb2ca87690ea3fff4ab19e0589604e7515d42662e0a482820a2828e08582d2255829e0b7834e2af82ce5b399b22b799aa25699a2667999a6659992663fffd29c75fd65d8185d8e68319db80520b9821e0b682d602e83520bf880221f9c021119b12238895e25d992a62b98325ed973a5af96426698e1a14f763d9f859a52ad3bb0b281d9c3a6fffe0d582e235c8ca235d82ee35f83ca0be8d8635e8d823628d963638daa3668da23679aae6aa8d926a89a9e6a69a966a49a8e6a29a87fff82ea0bd853a29083660d789c62ed8aca2ce8da630c8cae3be8e263838d2a7028f626c88e6a3f799ae64c98b660e97be5d096c65929aa641683c5dca68a166a4aa8ee92ca47680e9d66c67ebfff76ada0d76b202b7609d7d76ba03080b203380c62b38e2e02f8d3238a8e3666d97466c59b1a6e59b926c99b8a6e19b826dffffd65f68399de75f1d487565d90818a0da85460c283d1daf835a32d8e7238c9c0e3889b2a6ac8f6a66e993e63098465f2974e5b496566e890621107645a0a59ad2b03bbcb2e1da83a9684bfff683e34b8dae390757e39b8e75dcb8e7a39f8e963a28e863a08e8e3a78e926e398be6e79c966e69c127229c1a7019c7e6e99c15a29fffd9fb764a29876561fd89e62f58cce2d68dc63148d4a3bb8f663f8905e7079bae6cb9ab64b199be65098c661297ce5d496d65969c763a6836ddb1684165e4a68edc2c6c75a0e67fff4a619fe8135a113b7e04a74a9d46753601289d2050819627688fa06389d66cc9baa70a9c7a7089b1e7619c8e75f9d7a75d9d7275b3babfff67f12ab7665a2b7571db081920bc85420f083621128ef23db8fe67209c266ec9b366ae90666709946632984e5f497565b6965e76292d218b7731a1459852a13b84b201d7c39efffda18765204f684dd28820e0817739dcd821a29389f20848a56294822268f9a3a68d9a3268b9a2a6899a226879a1a6859a126839a09a15fffddad6785d818311d5e766a067837215483de3bf844e3e09d923bd9c8670b9bb66ce9abe41e99c665298ce61497d65d696de5989a424b38635dd068596624a74ee22c847600e7da03fffd2a0686604c765a29b82960a68ea20aa82a22b48aea2d18ea63c08f0e3c18f0a401900249a8f1a3fa8ff23fb9256494924e492fffd2a2685d9e48459d978f120dd83d6152822a41a8ff63dc8f163aa8e4636c8d3632e8c3e2f08b4a2b88a6627a896e23c88761fe877e727925a1147745a2a59b92af3bb8b2d1db03ab65b3fff68696638199d2c74ba06c81ae06881b632f8b6606a8cc22d39c3272a9ca67289d827269d967249cae7639da27bb9eea7b99ee1670fffdd9d678a06e75860c068b20de845615383da3df92ca41d9d9e3fe9cb270d9bba6cf9ac269199ca65398d261597da5d796e25999ef24998631dd268796654a90ee32c887610e83fff76cdd9f8f224028f1da2d927249d8ffe498926e497901249e9d2e74a9d267489d1e7469d167449d0e7429d067409cfe73e9cf673cfffda1f760dd9c8cd23118d3e2f28f2e4038eb236e9ef63e1907e766929272d9c3a6ef9b426b19a4a6739952635985a5f797625b9966a74c92d618f76d1a2f59bd2ae3bb4b2b1dac3aa758bfff7529d6075a1d677599d647611d637681d7e7601d877679d9b769ddb27661db576d9dd376dddf076e5dcf77b5dd477addea77a7fff7771dba768dd867595d4974b5d0e73bdcce72c5c9271cdc5470d5c166fddbd86ee5b9a6dedb5c6cf5b1e6bfdae06b05aa26a0da649efa4b88639dec68c16714ac8ef12cb076f0ebbfff76892a3679a0c176920a982ae0c883860df8d3a3538d567699ea27a79e9a7a59e927a39e8a7a19e8279f9e7a79d9e7279b9e6a799fffd29e76e19e781a5dd5830e190838a3dd855e0fa9f02407906e76a9d3a72f9c426f19b4a6b39a52675995a63798625f9976a5bb96727a992da11977b9a2e59b52b33bc8b301dc03acfffddf181c43af822608c82b60e083920c783960e8838e0f983e20fb83fa15a83ce158864a15685561b186461af86ba1ad86b21ab86abfff864c37f8565dbd845e0ff83a60c582ba08b81c205180ca0137fd1fd57ed9f977de1f597ce9f1b7bf1edd7af9e9f7a01e617909e239efe4b986c9df268cd6724ac4ef02cbc76e0eb7fff82b167367f60c675a637483262d78f3a118846a4058db63c99026424908e422908642090a245c916e41c9166458915e4569156454fffd66467fe15b83f5dd692ea49f8472195823a425901a3e38f323ad8e3a36f8d423318c4a2f38b522b58a5a2778962239886a1fb87727c1917e1b777d1a3559d12b73bd8b311dd03b3fffdd8882be0ea839e101832a10783f2100840a103841210684fa108846e13b847611e84e213784da13584d213384ca13184c212f84ba1b5865bfff8579d89847e10983ae0cb82c608f81be05480d60167fddfd87ee5f9a7dedf5c7cf5f1e7bfdee07b05ea27a0de647915e269f0e4bc84e5dbc680163f49f8ebd2bf073b0debfff9099284918245a9175dbe917a461918a463919e76d919278a9e267889e1e7869e167849e0e7829e067809dfe77e9df677c9dee77afffdddd4a0e2f18f7a3108cda4a28eae40892de4279f0a7ac8f2a76b9d3e7309c466f29b4e6b49a56676995e63898665fa976e5bc967678d91961b077bda3659d52b43bccb321dc43b08343fff814a0cc848a0ef83b212584ea0e684f213f8502141851e13d8572179859e17785da16185d217385ca17185c216f85ba16d85b21b38653fff858a142848610583ba0ce82c209181ca05380d20157fd9fd77ee1f997de9f5b7cf1f1d7bf9edf7b01ea17a09e637911e259e3240a85d5dbb68056444a14ec42c0c7400e07fff49959e383359e576961448c56073762a1489dba7ca8c5e7c49f1e7c59f1a7e39f8a7e19f827df9f7a7dd9f727db9f6a7d99f627d7fffda1c68092667616120768614385e23e2929e1979f2e7ad9e3a76f9d427319c4a6f39b526b59a5a6779962639986a5fb97725bd967a7e492ee1b477cda3259e12b93be0b371db43b5775ffff686e1451dd9dd88666393851a19a9f227e69fa640c9f96805a012803a00a801a0027e79ffa7fd9ff27fb9fea7f99fe27f79fdbfff688c74276a2149848ddda866217a8f923af9faa7cd9eba78f9dc27519cca7139bd26d59ada69799e265998ea61b97f25dd96fa59f9ffe4bd86d9df568c56774ad8ef52cd07730eca4a19035ddb92964be92fffff930e4c19fb27cca0228c292828069fae80aa2f680ba2ee8baa2e68b8a2de8b6a2d68b4a2ce8b2a2c68b077dbfff8be23b28f9642b903e4aa8f46469a01e7e89f267aa9e2e76c9d3672e9c3e6f09b466b29a4e6749956636985e5f897665ba966e8be930219c7765a1d598129f3b78b1d1d7039b77e614afffe160852dde08fc21818bda3ed86023eb8faa3e98fa23e78f9a4fc919a4fa93e64f893de4f693d64f493ce4f293c64f093bffff777ddbf859219b84924c292a217b91aa08d90a640e8fba3cf8ec23928dca3548cd63168bde2d88ae629a89ee25c88f621e87fe1e0a2f24fb86e1df768d16764ad4ef42ccc7720ec7fff57a5d6a75add6c849a42e90b642c931e12891b24e293124e0937e4de93764dc936e4da93664d8935e4d693564d4934e4d293464d0fffddde770a19f93f95ea93164a3849e468734642a902e3ec8f363ae8e3e3708d463328c4e2f48b562b68a5e278896623a886e1fc87768bf93921b977e1a3759e92ba3be4b351ddc3b62ce3fff752e10b77ea10c84363b1843a82aa0a6809a09e826a096824a08e822a086820a07e81ea07681ca06e81aa066818a05e816a057fff8675dc02b928c084add4c857617c93f680f9fc27d19eca7939dd27559cda7179be26d99aea69b99f265d98fa61f98025e1970a5a3a0a24a686e9dfc68e567b4aecefa2ce47780edffff833da21867a1a2868248b8dce4899222487921a4859212483920a481920247f91fa47d91f247b91ea47991e247791da47591d247368e3fff85f616693fe4e193264ab86ee46d824a42f90423f18f4a3b38e523758d5a3378c622f98b6a2bb8a7227d897a23f8882201878a8c592321a37789a2259992a53b90b231d883a1fffdde46881dc1842a82e84aa3ef84b2849a1228479eae845a112843a10a841a10283fa0fa83da0f283ba0ea839a0e2837a0da835a0d3fff6895dc3857e8c1778617e8686500a0ae80c9fb67ce9ebe7909dc67529cce7149bd66d69ade69899e665a98ee61c97f65de96fe5a0a11a4e386f1dfb68e96794ae0ef72cd87750ed1a268691de6fffe1a5a3261a98f42923a48a921a48291fa47a91da47291ba46a919a462917a45a915a452913a44a911a44290fa43a90dfffda24778e165a30e18394061a6a13282da03a7ef9f427b19e4a7739d527359c5a6f79b626b99a6a67b997263d987a5ff97825c1968a925932a1be77f5a3b59f52bc3becb3a1de43b877fffff83b612d68fa86ca1ae4a9a1a6868a19e866a196864a18e862a186860a17e85ea17685ca16e85aa166858a15e856a156854a14ffffa499a0576a68c485fe50285aa851a0ca8139fd27d59eda7979de27599cea71b9bf26dd9afa69f9a02661990a62398125e5971a5a7a1c24c686f5dfe68f167c4af8efd2cf077b0eebfff59fd90f7342090913a44d913244b912a4499122447911a4459112443910a441910243f90fa43d90f243b90ea43990e243790da435fffdde5591a189940e4e5932e4ac923646e643a43090463f28f4e3b48e563768d5e3388c662fa8b6e2bc8a7627e897e2408886202878e8c6913e1bf7805a405a012bf3bf8b3d1df03bb77a3fff780a1a7959a5659592563958a561958255f957a55d957255b956a5599562557955a5559552553954a551954254f953a54d9533fff779ddc886a250493b64ce92be49091c645290ce4148fd63d68ede3988de635a8cee31c8bf62de8afe2a08a06262890e22488161e6a4aa569871de0668f56844b0cf022d047800efe4e8a23ffff93a6507a22e88a939a84aa21e886a216884a20e882a206880a1fe87ea1f687ca1ee87aa1e6878a1de876a1d6874a1ce872fffe924922a46ba31e4e7932286aa12e82ca0367ee9f3e7b09e467729d4e7349c566f69b5e6b89a6667a996e63c98765fe977e5c09686889941a1c17801a3f59f92bd3bf0b3b1de83b9fffe8ec858e168769a8e8a39e8e6a2228e4a38e8e2a3868e0a37e8dea3768dca36e8daa3668d8a35e8d6a3568d4a34e8d2a3468d0a33e1c0a4a1dc6fffe8cb860a88da1ba84fa0c28119fca7d39ed27959dda7579ce27199bea6db9af269d99fa65f9902621980a5e397125a5a39650585addaa67a1628499cea62b947240d8e18494affff870e528949e5269496524948e5229486520947e51e947651c946e51a9466518945e5169456514944e5129446510943e50efffe567861e169942a4eb93324ad923a46f9142431904a3f38f523b58e5a3778d623398c6a2fb8b722bd8a7a27f8982241888a20387928ea94a61c57811a435a092c13c00b3f1df83bdfffd9c967219c767199c567119c367099c167019bf66f99bd66f19bb66e99b966e19b766d99b566d19b366c99b166c19af66b99ad66b1a45689da0767a7fff66ad98c65b594e64bd91063c58d262cd89461d585660dd8185fe57da5eed79c5df575e5cfd7205c056e25b0d6a4a33650c8531d8b67296094920e872b187050d13fff9621a41961a5099422583960a581960257f95fa57d95f257b95ea57995e257795da57595d257395ca57195c256f95ba56d95b256bfffe568681a52a942e4ec93364ae923e4709146432904e3f48f563b68e5e3788d6633a8c6e2fc8b762be8a7e2808986242888e20487968c896161c2780da425a052c03bfcb3e1df43bc86168ae86228acfffe8aaa2a68a8a29e8a6a2968a4a28e8a2a2868a0a27e89ea27689ca26e89aa266898a25e896a256894a24e892a2461c4a49ffffa3a68ca84a688ca1b684ea0be8109fc67d29ece7949dd67569cde7189be66da9aee69c99f665e98fe62098065e2970e5a4a2ae4ea8619dc568116434a08ec12c0073f0dfbfffa42ddc4a426908a136906a416904a40e902a406900a3fe8fea3f68fca3ee8faa3e68f8a3de8f6a3d68f4a3ce8f2a3c68f0a3be8eefffe92b771e8eda33a8afa242871a14a833a0527f59f5a7b79e627799d6a73b9c726fd9b7a6bf9a82681998a6439892605979a5c796a290796121c8781da465a152c43c0cb421e043c0fffe54a9526548951e5469516544950e542950654094fe53e94f653c94ee53a94e653894de53694d653494ce53294c653094be52e94b658995abfff94b250d93ba4cf92c249191ca45390d24158fda3d78ee23998dea35b8cf231d8bfa2df8b022a18a0a2638912225881a1e7a43254b8629dc968216474a18ec52c107430e0a94aa527fffa51e946a516944a50e942a506940a4fe93ea4f693ca4ee93aa4e6938a4de936a4d6934a4ce932a4c6930a4be92ea4b692cfffe929a42a8eba3328ada23a86fa142831a04a7f39f527b59e5a7779d627399c6a6fb9b726bd9a7a67f9982641988a60397925c5969a948961e1c67815a445a0d2c23c04b401dfc3be
open Friedland.Binary.PivotSteps
def mask := geometric 10571 10877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n84 := eval% (catRows 10571 (row 11 31 31 P) 84 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n84eq : catRows 10571 (row 11 31 31 P) 84 0 = block0n84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block84n85 := eval% (catRows 10571 (row 11 31 31 P) 85 84)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84n85eq : catRows 10571 (row 11 31 31 P) 85 84 = block84n85 := by decide +kernel
def block0n169 := block0n84 + (block84n85 <<< 887964)
theorem block0n169eq : catRows 10571 (row 11 31 31 P) 169 0 = block0n169 :=
  PivotSteps.join 10571 (row 11 31 31 P) 84 85 0 block0n84 block84n85 block0n84eq block84n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block169n85 := eval% (catRows 10571 (row 11 31 31 P) 85 169)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block169n85eq : catRows 10571 (row 11 31 31 P) 85 169 = block169n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block254n85 := eval% (catRows 10571 (row 11 31 31 P) 85 254)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block254n85eq : catRows 10571 (row 11 31 31 P) 85 254 = block254n85 := by decide +kernel
def block169n170 := block169n85 + (block254n85 <<< 898535)
theorem block169n170eq : catRows 10571 (row 11 31 31 P) 170 169 = block169n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 169 block169n85 block254n85 block169n85eq block254n85eq
def block0n339 := block0n169 + (block169n170 <<< 1786499)
theorem block0n339eq : catRows 10571 (row 11 31 31 P) 339 0 = block0n339 :=
  PivotSteps.join 10571 (row 11 31 31 P) 169 170 0 block0n169 block169n170 block0n169eq block169n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block339n85 := eval% (catRows 10571 (row 11 31 31 P) 85 339)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block339n85eq : catRows 10571 (row 11 31 31 P) 85 339 = block339n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block424n85 := eval% (catRows 10571 (row 11 31 31 P) 85 424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block424n85eq : catRows 10571 (row 11 31 31 P) 85 424 = block424n85 := by decide +kernel
def block339n170 := block339n85 + (block424n85 <<< 898535)
theorem block339n170eq : catRows 10571 (row 11 31 31 P) 170 339 = block339n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 339 block339n85 block424n85 block339n85eq block424n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block509n85 := eval% (catRows 10571 (row 11 31 31 P) 85 509)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block509n85eq : catRows 10571 (row 11 31 31 P) 85 509 = block509n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block594n85 := eval% (catRows 10571 (row 11 31 31 P) 85 594)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block594n85eq : catRows 10571 (row 11 31 31 P) 85 594 = block594n85 := by decide +kernel
def block509n170 := block509n85 + (block594n85 <<< 898535)
theorem block509n170eq : catRows 10571 (row 11 31 31 P) 170 509 = block509n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 509 block509n85 block594n85 block509n85eq block594n85eq
def block339n340 := block339n170 + (block509n170 <<< 1797070)
theorem block339n340eq : catRows 10571 (row 11 31 31 P) 340 339 = block339n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 339 block339n170 block509n170 block339n170eq block509n170eq
def block0n679 := block0n339 + (block339n340 <<< 3583569)
theorem block0n679eq : catRows 10571 (row 11 31 31 P) 679 0 = block0n679 :=
  PivotSteps.join 10571 (row 11 31 31 P) 339 340 0 block0n339 block339n340 block0n339eq block339n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block679n85 := eval% (catRows 10571 (row 11 31 31 P) 85 679)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block679n85eq : catRows 10571 (row 11 31 31 P) 85 679 = block679n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block764n85 := eval% (catRows 10571 (row 11 31 31 P) 85 764)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block764n85eq : catRows 10571 (row 11 31 31 P) 85 764 = block764n85 := by decide +kernel
def block679n170 := block679n85 + (block764n85 <<< 898535)
theorem block679n170eq : catRows 10571 (row 11 31 31 P) 170 679 = block679n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 679 block679n85 block764n85 block679n85eq block764n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block849n85 := eval% (catRows 10571 (row 11 31 31 P) 85 849)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block849n85eq : catRows 10571 (row 11 31 31 P) 85 849 = block849n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block934n85 := eval% (catRows 10571 (row 11 31 31 P) 85 934)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block934n85eq : catRows 10571 (row 11 31 31 P) 85 934 = block934n85 := by decide +kernel
def block849n170 := block849n85 + (block934n85 <<< 898535)
theorem block849n170eq : catRows 10571 (row 11 31 31 P) 170 849 = block849n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 849 block849n85 block934n85 block849n85eq block934n85eq
def block679n340 := block679n170 + (block849n170 <<< 1797070)
theorem block679n340eq : catRows 10571 (row 11 31 31 P) 340 679 = block679n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 679 block679n170 block849n170 block679n170eq block849n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1019n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1019)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1019n85eq : catRows 10571 (row 11 31 31 P) 85 1019 = block1019n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1104n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1104)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1104n85eq : catRows 10571 (row 11 31 31 P) 85 1104 = block1104n85 := by decide +kernel
def block1019n170 := block1019n85 + (block1104n85 <<< 898535)
theorem block1019n170eq : catRows 10571 (row 11 31 31 P) 170 1019 = block1019n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 1019 block1019n85 block1104n85 block1019n85eq block1104n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1189n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1189)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1189n85eq : catRows 10571 (row 11 31 31 P) 85 1189 = block1189n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1274n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1274n85eq : catRows 10571 (row 11 31 31 P) 85 1274 = block1274n85 := by decide +kernel
def block1189n170 := block1189n85 + (block1274n85 <<< 898535)
theorem block1189n170eq : catRows 10571 (row 11 31 31 P) 170 1189 = block1189n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 1189 block1189n85 block1274n85 block1189n85eq block1274n85eq
def block1019n340 := block1019n170 + (block1189n170 <<< 1797070)
theorem block1019n340eq : catRows 10571 (row 11 31 31 P) 340 1019 = block1019n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 1019 block1019n170 block1189n170 block1019n170eq block1189n170eq
def block679n680 := block679n340 + (block1019n340 <<< 3594140)
theorem block679n680eq : catRows 10571 (row 11 31 31 P) 680 679 = block679n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 679 block679n340 block1019n340 block679n340eq block1019n340eq
def block0n1359 := block0n679 + (block679n680 <<< 7177709)
theorem block0n1359eq : catRows 10571 (row 11 31 31 P) 1359 0 = block0n1359 :=
  PivotSteps.join 10571 (row 11 31 31 P) 679 680 0 block0n679 block679n680 block0n679eq block679n680eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1359n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1359)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1359n85eq : catRows 10571 (row 11 31 31 P) 85 1359 = block1359n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1444n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1444)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1444n85eq : catRows 10571 (row 11 31 31 P) 85 1444 = block1444n85 := by decide +kernel
def block1359n170 := block1359n85 + (block1444n85 <<< 898535)
theorem block1359n170eq : catRows 10571 (row 11 31 31 P) 170 1359 = block1359n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 1359 block1359n85 block1444n85 block1359n85eq block1444n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1529n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1529)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1529n85eq : catRows 10571 (row 11 31 31 P) 85 1529 = block1529n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1614n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1614)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1614n85eq : catRows 10571 (row 11 31 31 P) 85 1614 = block1614n85 := by decide +kernel
def block1529n170 := block1529n85 + (block1614n85 <<< 898535)
theorem block1529n170eq : catRows 10571 (row 11 31 31 P) 170 1529 = block1529n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 1529 block1529n85 block1614n85 block1529n85eq block1614n85eq
def block1359n340 := block1359n170 + (block1529n170 <<< 1797070)
theorem block1359n340eq : catRows 10571 (row 11 31 31 P) 340 1359 = block1359n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 1359 block1359n170 block1529n170 block1359n170eq block1529n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1699n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1699)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1699n85eq : catRows 10571 (row 11 31 31 P) 85 1699 = block1699n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1784n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1784)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1784n85eq : catRows 10571 (row 11 31 31 P) 85 1784 = block1784n85 := by decide +kernel
def block1699n170 := block1699n85 + (block1784n85 <<< 898535)
theorem block1699n170eq : catRows 10571 (row 11 31 31 P) 170 1699 = block1699n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 1699 block1699n85 block1784n85 block1699n85eq block1784n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1869n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1869)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1869n85eq : catRows 10571 (row 11 31 31 P) 85 1869 = block1869n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1954n85 := eval% (catRows 10571 (row 11 31 31 P) 85 1954)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1954n85eq : catRows 10571 (row 11 31 31 P) 85 1954 = block1954n85 := by decide +kernel
def block1869n170 := block1869n85 + (block1954n85 <<< 898535)
theorem block1869n170eq : catRows 10571 (row 11 31 31 P) 170 1869 = block1869n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 1869 block1869n85 block1954n85 block1869n85eq block1954n85eq
def block1699n340 := block1699n170 + (block1869n170 <<< 1797070)
theorem block1699n340eq : catRows 10571 (row 11 31 31 P) 340 1699 = block1699n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 1699 block1699n170 block1869n170 block1699n170eq block1869n170eq
def block1359n680 := block1359n340 + (block1699n340 <<< 3594140)
theorem block1359n680eq : catRows 10571 (row 11 31 31 P) 680 1359 = block1359n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 1359 block1359n340 block1699n340 block1359n340eq block1699n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2039n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2039)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2039n85eq : catRows 10571 (row 11 31 31 P) 85 2039 = block2039n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2124n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2124)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2124n85eq : catRows 10571 (row 11 31 31 P) 85 2124 = block2124n85 := by decide +kernel
def block2039n170 := block2039n85 + (block2124n85 <<< 898535)
theorem block2039n170eq : catRows 10571 (row 11 31 31 P) 170 2039 = block2039n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 2039 block2039n85 block2124n85 block2039n85eq block2124n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2209n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2209)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2209n85eq : catRows 10571 (row 11 31 31 P) 85 2209 = block2209n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2294n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2294n85eq : catRows 10571 (row 11 31 31 P) 85 2294 = block2294n85 := by decide +kernel
def block2209n170 := block2209n85 + (block2294n85 <<< 898535)
theorem block2209n170eq : catRows 10571 (row 11 31 31 P) 170 2209 = block2209n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 2209 block2209n85 block2294n85 block2209n85eq block2294n85eq
def block2039n340 := block2039n170 + (block2209n170 <<< 1797070)
theorem block2039n340eq : catRows 10571 (row 11 31 31 P) 340 2039 = block2039n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 2039 block2039n170 block2209n170 block2039n170eq block2209n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2379n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2379)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2379n85eq : catRows 10571 (row 11 31 31 P) 85 2379 = block2379n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2464n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2464)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2464n85eq : catRows 10571 (row 11 31 31 P) 85 2464 = block2464n85 := by decide +kernel
def block2379n170 := block2379n85 + (block2464n85 <<< 898535)
theorem block2379n170eq : catRows 10571 (row 11 31 31 P) 170 2379 = block2379n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 2379 block2379n85 block2464n85 block2379n85eq block2464n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2549n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2549)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2549n85eq : catRows 10571 (row 11 31 31 P) 85 2549 = block2549n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2634n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2634n85eq : catRows 10571 (row 11 31 31 P) 85 2634 = block2634n85 := by decide +kernel
def block2549n170 := block2549n85 + (block2634n85 <<< 898535)
theorem block2549n170eq : catRows 10571 (row 11 31 31 P) 170 2549 = block2549n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 2549 block2549n85 block2634n85 block2549n85eq block2634n85eq
def block2379n340 := block2379n170 + (block2549n170 <<< 1797070)
theorem block2379n340eq : catRows 10571 (row 11 31 31 P) 340 2379 = block2379n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 2379 block2379n170 block2549n170 block2379n170eq block2549n170eq
def block2039n680 := block2039n340 + (block2379n340 <<< 3594140)
theorem block2039n680eq : catRows 10571 (row 11 31 31 P) 680 2039 = block2039n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 2039 block2039n340 block2379n340 block2039n340eq block2379n340eq
def block1359n1360 := block1359n680 + (block2039n680 <<< 7188280)
theorem block1359n1360eq : catRows 10571 (row 11 31 31 P) 1360 1359 = block1359n1360 :=
  PivotSteps.join 10571 (row 11 31 31 P) 680 680 1359 block1359n680 block2039n680 block1359n680eq block2039n680eq
def block0n2719 := block0n1359 + (block1359n1360 <<< 14365989)
theorem block0n2719eq : catRows 10571 (row 11 31 31 P) 2719 0 = block0n2719 :=
  PivotSteps.join 10571 (row 11 31 31 P) 1359 1360 0 block0n1359 block1359n1360 block0n1359eq block1359n1360eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2719n84 := eval% (catRows 10571 (row 11 31 31 P) 84 2719)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2719n84eq : catRows 10571 (row 11 31 31 P) 84 2719 = block2719n84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2803n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2803)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2803n85eq : catRows 10571 (row 11 31 31 P) 85 2803 = block2803n85 := by decide +kernel
def block2719n169 := block2719n84 + (block2803n85 <<< 887964)
theorem block2719n169eq : catRows 10571 (row 11 31 31 P) 169 2719 = block2719n169 :=
  PivotSteps.join 10571 (row 11 31 31 P) 84 85 2719 block2719n84 block2803n85 block2719n84eq block2803n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2888n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2888)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2888n85eq : catRows 10571 (row 11 31 31 P) 85 2888 = block2888n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2973n85 := eval% (catRows 10571 (row 11 31 31 P) 85 2973)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2973n85eq : catRows 10571 (row 11 31 31 P) 85 2973 = block2973n85 := by decide +kernel
def block2888n170 := block2888n85 + (block2973n85 <<< 898535)
theorem block2888n170eq : catRows 10571 (row 11 31 31 P) 170 2888 = block2888n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 2888 block2888n85 block2973n85 block2888n85eq block2973n85eq
def block2719n339 := block2719n169 + (block2888n170 <<< 1786499)
theorem block2719n339eq : catRows 10571 (row 11 31 31 P) 339 2719 = block2719n339 :=
  PivotSteps.join 10571 (row 11 31 31 P) 169 170 2719 block2719n169 block2888n170 block2719n169eq block2888n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3058n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3058)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3058n85eq : catRows 10571 (row 11 31 31 P) 85 3058 = block3058n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3143n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3143)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3143n85eq : catRows 10571 (row 11 31 31 P) 85 3143 = block3143n85 := by decide +kernel
def block3058n170 := block3058n85 + (block3143n85 <<< 898535)
theorem block3058n170eq : catRows 10571 (row 11 31 31 P) 170 3058 = block3058n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 3058 block3058n85 block3143n85 block3058n85eq block3143n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3228n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3228n85eq : catRows 10571 (row 11 31 31 P) 85 3228 = block3228n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3313n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3313)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3313n85eq : catRows 10571 (row 11 31 31 P) 85 3313 = block3313n85 := by decide +kernel
def block3228n170 := block3228n85 + (block3313n85 <<< 898535)
theorem block3228n170eq : catRows 10571 (row 11 31 31 P) 170 3228 = block3228n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 3228 block3228n85 block3313n85 block3228n85eq block3313n85eq
def block3058n340 := block3058n170 + (block3228n170 <<< 1797070)
theorem block3058n340eq : catRows 10571 (row 11 31 31 P) 340 3058 = block3058n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 3058 block3058n170 block3228n170 block3058n170eq block3228n170eq
def block2719n679 := block2719n339 + (block3058n340 <<< 3583569)
theorem block2719n679eq : catRows 10571 (row 11 31 31 P) 679 2719 = block2719n679 :=
  PivotSteps.join 10571 (row 11 31 31 P) 339 340 2719 block2719n339 block3058n340 block2719n339eq block3058n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3398n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3398)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3398n85eq : catRows 10571 (row 11 31 31 P) 85 3398 = block3398n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3483n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3483)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3483n85eq : catRows 10571 (row 11 31 31 P) 85 3483 = block3483n85 := by decide +kernel
def block3398n170 := block3398n85 + (block3483n85 <<< 898535)
theorem block3398n170eq : catRows 10571 (row 11 31 31 P) 170 3398 = block3398n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 3398 block3398n85 block3483n85 block3398n85eq block3483n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3568n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3568)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3568n85eq : catRows 10571 (row 11 31 31 P) 85 3568 = block3568n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3653n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3653)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3653n85eq : catRows 10571 (row 11 31 31 P) 85 3653 = block3653n85 := by decide +kernel
def block3568n170 := block3568n85 + (block3653n85 <<< 898535)
theorem block3568n170eq : catRows 10571 (row 11 31 31 P) 170 3568 = block3568n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 3568 block3568n85 block3653n85 block3568n85eq block3653n85eq
def block3398n340 := block3398n170 + (block3568n170 <<< 1797070)
theorem block3398n340eq : catRows 10571 (row 11 31 31 P) 340 3398 = block3398n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 3398 block3398n170 block3568n170 block3398n170eq block3568n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3738n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3738)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3738n85eq : catRows 10571 (row 11 31 31 P) 85 3738 = block3738n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3823n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3823)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3823n85eq : catRows 10571 (row 11 31 31 P) 85 3823 = block3823n85 := by decide +kernel
def block3738n170 := block3738n85 + (block3823n85 <<< 898535)
theorem block3738n170eq : catRows 10571 (row 11 31 31 P) 170 3738 = block3738n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 3738 block3738n85 block3823n85 block3738n85eq block3823n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3908n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3908n85eq : catRows 10571 (row 11 31 31 P) 85 3908 = block3908n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3993n85 := eval% (catRows 10571 (row 11 31 31 P) 85 3993)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3993n85eq : catRows 10571 (row 11 31 31 P) 85 3993 = block3993n85 := by decide +kernel
def block3908n170 := block3908n85 + (block3993n85 <<< 898535)
theorem block3908n170eq : catRows 10571 (row 11 31 31 P) 170 3908 = block3908n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 3908 block3908n85 block3993n85 block3908n85eq block3993n85eq
def block3738n340 := block3738n170 + (block3908n170 <<< 1797070)
theorem block3738n340eq : catRows 10571 (row 11 31 31 P) 340 3738 = block3738n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 3738 block3738n170 block3908n170 block3738n170eq block3908n170eq
def block3398n680 := block3398n340 + (block3738n340 <<< 3594140)
theorem block3398n680eq : catRows 10571 (row 11 31 31 P) 680 3398 = block3398n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 3398 block3398n340 block3738n340 block3398n340eq block3738n340eq
def block2719n1359 := block2719n679 + (block3398n680 <<< 7177709)
theorem block2719n1359eq : catRows 10571 (row 11 31 31 P) 1359 2719 = block2719n1359 :=
  PivotSteps.join 10571 (row 11 31 31 P) 679 680 2719 block2719n679 block3398n680 block2719n679eq block3398n680eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4078n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4078n85eq : catRows 10571 (row 11 31 31 P) 85 4078 = block4078n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4163n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4163)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4163n85eq : catRows 10571 (row 11 31 31 P) 85 4163 = block4163n85 := by decide +kernel
def block4078n170 := block4078n85 + (block4163n85 <<< 898535)
theorem block4078n170eq : catRows 10571 (row 11 31 31 P) 170 4078 = block4078n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 4078 block4078n85 block4163n85 block4078n85eq block4163n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4248n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4248)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4248n85eq : catRows 10571 (row 11 31 31 P) 85 4248 = block4248n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4333n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4333)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4333n85eq : catRows 10571 (row 11 31 31 P) 85 4333 = block4333n85 := by decide +kernel
def block4248n170 := block4248n85 + (block4333n85 <<< 898535)
theorem block4248n170eq : catRows 10571 (row 11 31 31 P) 170 4248 = block4248n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 4248 block4248n85 block4333n85 block4248n85eq block4333n85eq
def block4078n340 := block4078n170 + (block4248n170 <<< 1797070)
theorem block4078n340eq : catRows 10571 (row 11 31 31 P) 340 4078 = block4078n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 4078 block4078n170 block4248n170 block4078n170eq block4248n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4418n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4418)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4418n85eq : catRows 10571 (row 11 31 31 P) 85 4418 = block4418n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4503n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4503)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4503n85eq : catRows 10571 (row 11 31 31 P) 85 4503 = block4503n85 := by decide +kernel
def block4418n170 := block4418n85 + (block4503n85 <<< 898535)
theorem block4418n170eq : catRows 10571 (row 11 31 31 P) 170 4418 = block4418n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 4418 block4418n85 block4503n85 block4418n85eq block4503n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4588n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4588)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4588n85eq : catRows 10571 (row 11 31 31 P) 85 4588 = block4588n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4673n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4673)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4673n85eq : catRows 10571 (row 11 31 31 P) 85 4673 = block4673n85 := by decide +kernel
def block4588n170 := block4588n85 + (block4673n85 <<< 898535)
theorem block4588n170eq : catRows 10571 (row 11 31 31 P) 170 4588 = block4588n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 4588 block4588n85 block4673n85 block4588n85eq block4673n85eq
def block4418n340 := block4418n170 + (block4588n170 <<< 1797070)
theorem block4418n340eq : catRows 10571 (row 11 31 31 P) 340 4418 = block4418n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 4418 block4418n170 block4588n170 block4418n170eq block4588n170eq
def block4078n680 := block4078n340 + (block4418n340 <<< 3594140)
theorem block4078n680eq : catRows 10571 (row 11 31 31 P) 680 4078 = block4078n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 4078 block4078n340 block4418n340 block4078n340eq block4418n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4758n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4758)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4758n85eq : catRows 10571 (row 11 31 31 P) 85 4758 = block4758n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4843n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4843n85eq : catRows 10571 (row 11 31 31 P) 85 4843 = block4843n85 := by decide +kernel
def block4758n170 := block4758n85 + (block4843n85 <<< 898535)
theorem block4758n170eq : catRows 10571 (row 11 31 31 P) 170 4758 = block4758n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 4758 block4758n85 block4843n85 block4758n85eq block4843n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4928n85 := eval% (catRows 10571 (row 11 31 31 P) 85 4928)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4928n85eq : catRows 10571 (row 11 31 31 P) 85 4928 = block4928n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5013n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5013)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5013n85eq : catRows 10571 (row 11 31 31 P) 85 5013 = block5013n85 := by decide +kernel
def block4928n170 := block4928n85 + (block5013n85 <<< 898535)
theorem block4928n170eq : catRows 10571 (row 11 31 31 P) 170 4928 = block4928n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 4928 block4928n85 block5013n85 block4928n85eq block5013n85eq
def block4758n340 := block4758n170 + (block4928n170 <<< 1797070)
theorem block4758n340eq : catRows 10571 (row 11 31 31 P) 340 4758 = block4758n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 4758 block4758n170 block4928n170 block4758n170eq block4928n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5098n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5098)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5098n85eq : catRows 10571 (row 11 31 31 P) 85 5098 = block5098n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5183n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5183)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5183n85eq : catRows 10571 (row 11 31 31 P) 85 5183 = block5183n85 := by decide +kernel
def block5098n170 := block5098n85 + (block5183n85 <<< 898535)
theorem block5098n170eq : catRows 10571 (row 11 31 31 P) 170 5098 = block5098n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 5098 block5098n85 block5183n85 block5098n85eq block5183n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5268n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5268)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5268n85eq : catRows 10571 (row 11 31 31 P) 85 5268 = block5268n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5353n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5353)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5353n85eq : catRows 10571 (row 11 31 31 P) 85 5353 = block5353n85 := by decide +kernel
def block5268n170 := block5268n85 + (block5353n85 <<< 898535)
theorem block5268n170eq : catRows 10571 (row 11 31 31 P) 170 5268 = block5268n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 5268 block5268n85 block5353n85 block5268n85eq block5353n85eq
def block5098n340 := block5098n170 + (block5268n170 <<< 1797070)
theorem block5098n340eq : catRows 10571 (row 11 31 31 P) 340 5098 = block5098n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 5098 block5098n170 block5268n170 block5098n170eq block5268n170eq
def block4758n680 := block4758n340 + (block5098n340 <<< 3594140)
theorem block4758n680eq : catRows 10571 (row 11 31 31 P) 680 4758 = block4758n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 4758 block4758n340 block5098n340 block4758n340eq block5098n340eq
def block4078n1360 := block4078n680 + (block4758n680 <<< 7188280)
theorem block4078n1360eq : catRows 10571 (row 11 31 31 P) 1360 4078 = block4078n1360 :=
  PivotSteps.join 10571 (row 11 31 31 P) 680 680 4078 block4078n680 block4758n680 block4078n680eq block4758n680eq
def block2719n2719 := block2719n1359 + (block4078n1360 <<< 14365989)
theorem block2719n2719eq : catRows 10571 (row 11 31 31 P) 2719 2719 = block2719n2719 :=
  PivotSteps.join 10571 (row 11 31 31 P) 1359 1360 2719 block2719n1359 block4078n1360 block2719n1359eq block4078n1360eq
def block0n5438 := block0n2719 + (block2719n2719 <<< 28742549)
theorem block0n5438eq : catRows 10571 (row 11 31 31 P) 5438 0 = block0n5438 :=
  PivotSteps.join 10571 (row 11 31 31 P) 2719 2719 0 block0n2719 block2719n2719 block0n2719eq block2719n2719eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5438n84 := eval% (catRows 10571 (row 11 31 31 P) 84 5438)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5438n84eq : catRows 10571 (row 11 31 31 P) 84 5438 = block5438n84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5522n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5522)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5522n85eq : catRows 10571 (row 11 31 31 P) 85 5522 = block5522n85 := by decide +kernel
def block5438n169 := block5438n84 + (block5522n85 <<< 887964)
theorem block5438n169eq : catRows 10571 (row 11 31 31 P) 169 5438 = block5438n169 :=
  PivotSteps.join 10571 (row 11 31 31 P) 84 85 5438 block5438n84 block5522n85 block5438n84eq block5522n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5607n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5607)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5607n85eq : catRows 10571 (row 11 31 31 P) 85 5607 = block5607n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5692n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5692)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5692n85eq : catRows 10571 (row 11 31 31 P) 85 5692 = block5692n85 := by decide +kernel
def block5607n170 := block5607n85 + (block5692n85 <<< 898535)
theorem block5607n170eq : catRows 10571 (row 11 31 31 P) 170 5607 = block5607n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 5607 block5607n85 block5692n85 block5607n85eq block5692n85eq
def block5438n339 := block5438n169 + (block5607n170 <<< 1786499)
theorem block5438n339eq : catRows 10571 (row 11 31 31 P) 339 5438 = block5438n339 :=
  PivotSteps.join 10571 (row 11 31 31 P) 169 170 5438 block5438n169 block5607n170 block5438n169eq block5607n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5777n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5777)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5777n85eq : catRows 10571 (row 11 31 31 P) 85 5777 = block5777n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5862n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5862)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5862n85eq : catRows 10571 (row 11 31 31 P) 85 5862 = block5862n85 := by decide +kernel
def block5777n170 := block5777n85 + (block5862n85 <<< 898535)
theorem block5777n170eq : catRows 10571 (row 11 31 31 P) 170 5777 = block5777n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 5777 block5777n85 block5862n85 block5777n85eq block5862n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5947n85 := eval% (catRows 10571 (row 11 31 31 P) 85 5947)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5947n85eq : catRows 10571 (row 11 31 31 P) 85 5947 = block5947n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6032n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6032)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6032n85eq : catRows 10571 (row 11 31 31 P) 85 6032 = block6032n85 := by decide +kernel
def block5947n170 := block5947n85 + (block6032n85 <<< 898535)
theorem block5947n170eq : catRows 10571 (row 11 31 31 P) 170 5947 = block5947n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 5947 block5947n85 block6032n85 block5947n85eq block6032n85eq
def block5777n340 := block5777n170 + (block5947n170 <<< 1797070)
theorem block5777n340eq : catRows 10571 (row 11 31 31 P) 340 5777 = block5777n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 5777 block5777n170 block5947n170 block5777n170eq block5947n170eq
def block5438n679 := block5438n339 + (block5777n340 <<< 3583569)
theorem block5438n679eq : catRows 10571 (row 11 31 31 P) 679 5438 = block5438n679 :=
  PivotSteps.join 10571 (row 11 31 31 P) 339 340 5438 block5438n339 block5777n340 block5438n339eq block5777n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6117n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6117)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6117n85eq : catRows 10571 (row 11 31 31 P) 85 6117 = block6117n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6202n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6202)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6202n85eq : catRows 10571 (row 11 31 31 P) 85 6202 = block6202n85 := by decide +kernel
def block6117n170 := block6117n85 + (block6202n85 <<< 898535)
theorem block6117n170eq : catRows 10571 (row 11 31 31 P) 170 6117 = block6117n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 6117 block6117n85 block6202n85 block6117n85eq block6202n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6287n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6287)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6287n85eq : catRows 10571 (row 11 31 31 P) 85 6287 = block6287n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6372n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6372)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6372n85eq : catRows 10571 (row 11 31 31 P) 85 6372 = block6372n85 := by decide +kernel
def block6287n170 := block6287n85 + (block6372n85 <<< 898535)
theorem block6287n170eq : catRows 10571 (row 11 31 31 P) 170 6287 = block6287n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 6287 block6287n85 block6372n85 block6287n85eq block6372n85eq
def block6117n340 := block6117n170 + (block6287n170 <<< 1797070)
theorem block6117n340eq : catRows 10571 (row 11 31 31 P) 340 6117 = block6117n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 6117 block6117n170 block6287n170 block6117n170eq block6287n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6457n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6457)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6457n85eq : catRows 10571 (row 11 31 31 P) 85 6457 = block6457n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6542n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6542)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6542n85eq : catRows 10571 (row 11 31 31 P) 85 6542 = block6542n85 := by decide +kernel
def block6457n170 := block6457n85 + (block6542n85 <<< 898535)
theorem block6457n170eq : catRows 10571 (row 11 31 31 P) 170 6457 = block6457n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 6457 block6457n85 block6542n85 block6457n85eq block6542n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6627n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6627)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6627n85eq : catRows 10571 (row 11 31 31 P) 85 6627 = block6627n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6712n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6712)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6712n85eq : catRows 10571 (row 11 31 31 P) 85 6712 = block6712n85 := by decide +kernel
def block6627n170 := block6627n85 + (block6712n85 <<< 898535)
theorem block6627n170eq : catRows 10571 (row 11 31 31 P) 170 6627 = block6627n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 6627 block6627n85 block6712n85 block6627n85eq block6712n85eq
def block6457n340 := block6457n170 + (block6627n170 <<< 1797070)
theorem block6457n340eq : catRows 10571 (row 11 31 31 P) 340 6457 = block6457n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 6457 block6457n170 block6627n170 block6457n170eq block6627n170eq
def block6117n680 := block6117n340 + (block6457n340 <<< 3594140)
theorem block6117n680eq : catRows 10571 (row 11 31 31 P) 680 6117 = block6117n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 6117 block6117n340 block6457n340 block6117n340eq block6457n340eq
def block5438n1359 := block5438n679 + (block6117n680 <<< 7177709)
theorem block5438n1359eq : catRows 10571 (row 11 31 31 P) 1359 5438 = block5438n1359 :=
  PivotSteps.join 10571 (row 11 31 31 P) 679 680 5438 block5438n679 block6117n680 block5438n679eq block6117n680eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6797n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6797)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6797n85eq : catRows 10571 (row 11 31 31 P) 85 6797 = block6797n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6882n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6882)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6882n85eq : catRows 10571 (row 11 31 31 P) 85 6882 = block6882n85 := by decide +kernel
def block6797n170 := block6797n85 + (block6882n85 <<< 898535)
theorem block6797n170eq : catRows 10571 (row 11 31 31 P) 170 6797 = block6797n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 6797 block6797n85 block6882n85 block6797n85eq block6882n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6967n85 := eval% (catRows 10571 (row 11 31 31 P) 85 6967)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6967n85eq : catRows 10571 (row 11 31 31 P) 85 6967 = block6967n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7052n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7052)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7052n85eq : catRows 10571 (row 11 31 31 P) 85 7052 = block7052n85 := by decide +kernel
def block6967n170 := block6967n85 + (block7052n85 <<< 898535)
theorem block6967n170eq : catRows 10571 (row 11 31 31 P) 170 6967 = block6967n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 6967 block6967n85 block7052n85 block6967n85eq block7052n85eq
def block6797n340 := block6797n170 + (block6967n170 <<< 1797070)
theorem block6797n340eq : catRows 10571 (row 11 31 31 P) 340 6797 = block6797n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 6797 block6797n170 block6967n170 block6797n170eq block6967n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7137n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7137n85eq : catRows 10571 (row 11 31 31 P) 85 7137 = block7137n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7222n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7222)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7222n85eq : catRows 10571 (row 11 31 31 P) 85 7222 = block7222n85 := by decide +kernel
def block7137n170 := block7137n85 + (block7222n85 <<< 898535)
theorem block7137n170eq : catRows 10571 (row 11 31 31 P) 170 7137 = block7137n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 7137 block7137n85 block7222n85 block7137n85eq block7222n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7307n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7307)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7307n85eq : catRows 10571 (row 11 31 31 P) 85 7307 = block7307n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7392n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7392)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7392n85eq : catRows 10571 (row 11 31 31 P) 85 7392 = block7392n85 := by decide +kernel
def block7307n170 := block7307n85 + (block7392n85 <<< 898535)
theorem block7307n170eq : catRows 10571 (row 11 31 31 P) 170 7307 = block7307n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 7307 block7307n85 block7392n85 block7307n85eq block7392n85eq
def block7137n340 := block7137n170 + (block7307n170 <<< 1797070)
theorem block7137n340eq : catRows 10571 (row 11 31 31 P) 340 7137 = block7137n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 7137 block7137n170 block7307n170 block7137n170eq block7307n170eq
def block6797n680 := block6797n340 + (block7137n340 <<< 3594140)
theorem block6797n680eq : catRows 10571 (row 11 31 31 P) 680 6797 = block6797n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 6797 block6797n340 block7137n340 block6797n340eq block7137n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7477n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7477)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7477n85eq : catRows 10571 (row 11 31 31 P) 85 7477 = block7477n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7562n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7562)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7562n85eq : catRows 10571 (row 11 31 31 P) 85 7562 = block7562n85 := by decide +kernel
def block7477n170 := block7477n85 + (block7562n85 <<< 898535)
theorem block7477n170eq : catRows 10571 (row 11 31 31 P) 170 7477 = block7477n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 7477 block7477n85 block7562n85 block7477n85eq block7562n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7647n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7647)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7647n85eq : catRows 10571 (row 11 31 31 P) 85 7647 = block7647n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7732n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7732)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7732n85eq : catRows 10571 (row 11 31 31 P) 85 7732 = block7732n85 := by decide +kernel
def block7647n170 := block7647n85 + (block7732n85 <<< 898535)
theorem block7647n170eq : catRows 10571 (row 11 31 31 P) 170 7647 = block7647n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 7647 block7647n85 block7732n85 block7647n85eq block7732n85eq
def block7477n340 := block7477n170 + (block7647n170 <<< 1797070)
theorem block7477n340eq : catRows 10571 (row 11 31 31 P) 340 7477 = block7477n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 7477 block7477n170 block7647n170 block7477n170eq block7647n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7817n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7817)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7817n85eq : catRows 10571 (row 11 31 31 P) 85 7817 = block7817n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7902n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7902)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7902n85eq : catRows 10571 (row 11 31 31 P) 85 7902 = block7902n85 := by decide +kernel
def block7817n170 := block7817n85 + (block7902n85 <<< 898535)
theorem block7817n170eq : catRows 10571 (row 11 31 31 P) 170 7817 = block7817n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 7817 block7817n85 block7902n85 block7817n85eq block7902n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7987n85 := eval% (catRows 10571 (row 11 31 31 P) 85 7987)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7987n85eq : catRows 10571 (row 11 31 31 P) 85 7987 = block7987n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8072n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8072)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8072n85eq : catRows 10571 (row 11 31 31 P) 85 8072 = block8072n85 := by decide +kernel
def block7987n170 := block7987n85 + (block8072n85 <<< 898535)
theorem block7987n170eq : catRows 10571 (row 11 31 31 P) 170 7987 = block7987n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 7987 block7987n85 block8072n85 block7987n85eq block8072n85eq
def block7817n340 := block7817n170 + (block7987n170 <<< 1797070)
theorem block7817n340eq : catRows 10571 (row 11 31 31 P) 340 7817 = block7817n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 7817 block7817n170 block7987n170 block7817n170eq block7987n170eq
def block7477n680 := block7477n340 + (block7817n340 <<< 3594140)
theorem block7477n680eq : catRows 10571 (row 11 31 31 P) 680 7477 = block7477n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 7477 block7477n340 block7817n340 block7477n340eq block7817n340eq
def block6797n1360 := block6797n680 + (block7477n680 <<< 7188280)
theorem block6797n1360eq : catRows 10571 (row 11 31 31 P) 1360 6797 = block6797n1360 :=
  PivotSteps.join 10571 (row 11 31 31 P) 680 680 6797 block6797n680 block7477n680 block6797n680eq block7477n680eq
def block5438n2719 := block5438n1359 + (block6797n1360 <<< 14365989)
theorem block5438n2719eq : catRows 10571 (row 11 31 31 P) 2719 5438 = block5438n2719 :=
  PivotSteps.join 10571 (row 11 31 31 P) 1359 1360 5438 block5438n1359 block6797n1360 block5438n1359eq block6797n1360eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8157n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8157)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8157n85eq : catRows 10571 (row 11 31 31 P) 85 8157 = block8157n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8242n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8242)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8242n85eq : catRows 10571 (row 11 31 31 P) 85 8242 = block8242n85 := by decide +kernel
def block8157n170 := block8157n85 + (block8242n85 <<< 898535)
theorem block8157n170eq : catRows 10571 (row 11 31 31 P) 170 8157 = block8157n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 8157 block8157n85 block8242n85 block8157n85eq block8242n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8327n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8327n85eq : catRows 10571 (row 11 31 31 P) 85 8327 = block8327n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8412n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8412)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8412n85eq : catRows 10571 (row 11 31 31 P) 85 8412 = block8412n85 := by decide +kernel
def block8327n170 := block8327n85 + (block8412n85 <<< 898535)
theorem block8327n170eq : catRows 10571 (row 11 31 31 P) 170 8327 = block8327n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 8327 block8327n85 block8412n85 block8327n85eq block8412n85eq
def block8157n340 := block8157n170 + (block8327n170 <<< 1797070)
theorem block8157n340eq : catRows 10571 (row 11 31 31 P) 340 8157 = block8157n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 8157 block8157n170 block8327n170 block8157n170eq block8327n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8497n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8497)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8497n85eq : catRows 10571 (row 11 31 31 P) 85 8497 = block8497n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8582n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8582)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8582n85eq : catRows 10571 (row 11 31 31 P) 85 8582 = block8582n85 := by decide +kernel
def block8497n170 := block8497n85 + (block8582n85 <<< 898535)
theorem block8497n170eq : catRows 10571 (row 11 31 31 P) 170 8497 = block8497n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 8497 block8497n85 block8582n85 block8497n85eq block8582n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8667n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8667)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8667n85eq : catRows 10571 (row 11 31 31 P) 85 8667 = block8667n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8752n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8752)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8752n85eq : catRows 10571 (row 11 31 31 P) 85 8752 = block8752n85 := by decide +kernel
def block8667n170 := block8667n85 + (block8752n85 <<< 898535)
theorem block8667n170eq : catRows 10571 (row 11 31 31 P) 170 8667 = block8667n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 8667 block8667n85 block8752n85 block8667n85eq block8752n85eq
def block8497n340 := block8497n170 + (block8667n170 <<< 1797070)
theorem block8497n340eq : catRows 10571 (row 11 31 31 P) 340 8497 = block8497n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 8497 block8497n170 block8667n170 block8497n170eq block8667n170eq
def block8157n680 := block8157n340 + (block8497n340 <<< 3594140)
theorem block8157n680eq : catRows 10571 (row 11 31 31 P) 680 8157 = block8157n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 8157 block8157n340 block8497n340 block8157n340eq block8497n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8837n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8837)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8837n85eq : catRows 10571 (row 11 31 31 P) 85 8837 = block8837n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8922n85 := eval% (catRows 10571 (row 11 31 31 P) 85 8922)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8922n85eq : catRows 10571 (row 11 31 31 P) 85 8922 = block8922n85 := by decide +kernel
def block8837n170 := block8837n85 + (block8922n85 <<< 898535)
theorem block8837n170eq : catRows 10571 (row 11 31 31 P) 170 8837 = block8837n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 8837 block8837n85 block8922n85 block8837n85eq block8922n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9007n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9007)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9007n85eq : catRows 10571 (row 11 31 31 P) 85 9007 = block9007n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9092n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9092)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9092n85eq : catRows 10571 (row 11 31 31 P) 85 9092 = block9092n85 := by decide +kernel
def block9007n170 := block9007n85 + (block9092n85 <<< 898535)
theorem block9007n170eq : catRows 10571 (row 11 31 31 P) 170 9007 = block9007n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 9007 block9007n85 block9092n85 block9007n85eq block9092n85eq
def block8837n340 := block8837n170 + (block9007n170 <<< 1797070)
theorem block8837n340eq : catRows 10571 (row 11 31 31 P) 340 8837 = block8837n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 8837 block8837n170 block9007n170 block8837n170eq block9007n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9177n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9177)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9177n85eq : catRows 10571 (row 11 31 31 P) 85 9177 = block9177n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9262n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9262)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9262n85eq : catRows 10571 (row 11 31 31 P) 85 9262 = block9262n85 := by decide +kernel
def block9177n170 := block9177n85 + (block9262n85 <<< 898535)
theorem block9177n170eq : catRows 10571 (row 11 31 31 P) 170 9177 = block9177n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 9177 block9177n85 block9262n85 block9177n85eq block9262n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9347n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9347n85eq : catRows 10571 (row 11 31 31 P) 85 9347 = block9347n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9432n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9432n85eq : catRows 10571 (row 11 31 31 P) 85 9432 = block9432n85 := by decide +kernel
def block9347n170 := block9347n85 + (block9432n85 <<< 898535)
theorem block9347n170eq : catRows 10571 (row 11 31 31 P) 170 9347 = block9347n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 9347 block9347n85 block9432n85 block9347n85eq block9432n85eq
def block9177n340 := block9177n170 + (block9347n170 <<< 1797070)
theorem block9177n340eq : catRows 10571 (row 11 31 31 P) 340 9177 = block9177n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 9177 block9177n170 block9347n170 block9177n170eq block9347n170eq
def block8837n680 := block8837n340 + (block9177n340 <<< 3594140)
theorem block8837n680eq : catRows 10571 (row 11 31 31 P) 680 8837 = block8837n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 8837 block8837n340 block9177n340 block8837n340eq block9177n340eq
def block8157n1360 := block8157n680 + (block8837n680 <<< 7188280)
theorem block8157n1360eq : catRows 10571 (row 11 31 31 P) 1360 8157 = block8157n1360 :=
  PivotSteps.join 10571 (row 11 31 31 P) 680 680 8157 block8157n680 block8837n680 block8157n680eq block8837n680eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9517n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9517)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9517n85eq : catRows 10571 (row 11 31 31 P) 85 9517 = block9517n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9602n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9602n85eq : catRows 10571 (row 11 31 31 P) 85 9602 = block9602n85 := by decide +kernel
def block9517n170 := block9517n85 + (block9602n85 <<< 898535)
theorem block9517n170eq : catRows 10571 (row 11 31 31 P) 170 9517 = block9517n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 9517 block9517n85 block9602n85 block9517n85eq block9602n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9687n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9687)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9687n85eq : catRows 10571 (row 11 31 31 P) 85 9687 = block9687n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9772n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9772)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9772n85eq : catRows 10571 (row 11 31 31 P) 85 9772 = block9772n85 := by decide +kernel
def block9687n170 := block9687n85 + (block9772n85 <<< 898535)
theorem block9687n170eq : catRows 10571 (row 11 31 31 P) 170 9687 = block9687n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 9687 block9687n85 block9772n85 block9687n85eq block9772n85eq
def block9517n340 := block9517n170 + (block9687n170 <<< 1797070)
theorem block9517n340eq : catRows 10571 (row 11 31 31 P) 340 9517 = block9517n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 9517 block9517n170 block9687n170 block9517n170eq block9687n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9857n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9857)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9857n85eq : catRows 10571 (row 11 31 31 P) 85 9857 = block9857n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9942n85 := eval% (catRows 10571 (row 11 31 31 P) 85 9942)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9942n85eq : catRows 10571 (row 11 31 31 P) 85 9942 = block9942n85 := by decide +kernel
def block9857n170 := block9857n85 + (block9942n85 <<< 898535)
theorem block9857n170eq : catRows 10571 (row 11 31 31 P) 170 9857 = block9857n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 9857 block9857n85 block9942n85 block9857n85eq block9942n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10027n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10027)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10027n85eq : catRows 10571 (row 11 31 31 P) 85 10027 = block10027n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10112n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10112)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10112n85eq : catRows 10571 (row 11 31 31 P) 85 10112 = block10112n85 := by decide +kernel
def block10027n170 := block10027n85 + (block10112n85 <<< 898535)
theorem block10027n170eq : catRows 10571 (row 11 31 31 P) 170 10027 = block10027n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 10027 block10027n85 block10112n85 block10027n85eq block10112n85eq
def block9857n340 := block9857n170 + (block10027n170 <<< 1797070)
theorem block9857n340eq : catRows 10571 (row 11 31 31 P) 340 9857 = block9857n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 9857 block9857n170 block10027n170 block9857n170eq block10027n170eq
def block9517n680 := block9517n340 + (block9857n340 <<< 3594140)
theorem block9517n680eq : catRows 10571 (row 11 31 31 P) 680 9517 = block9517n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 9517 block9517n340 block9857n340 block9517n340eq block9857n340eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10197n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10197)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10197n85eq : catRows 10571 (row 11 31 31 P) 85 10197 = block10197n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10282n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10282)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10282n85eq : catRows 10571 (row 11 31 31 P) 85 10282 = block10282n85 := by decide +kernel
def block10197n170 := block10197n85 + (block10282n85 <<< 898535)
theorem block10197n170eq : catRows 10571 (row 11 31 31 P) 170 10197 = block10197n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 10197 block10197n85 block10282n85 block10197n85eq block10282n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10367n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10367)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10367n85eq : catRows 10571 (row 11 31 31 P) 85 10367 = block10367n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10452n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10452n85eq : catRows 10571 (row 11 31 31 P) 85 10452 = block10452n85 := by decide +kernel
def block10367n170 := block10367n85 + (block10452n85 <<< 898535)
theorem block10367n170eq : catRows 10571 (row 11 31 31 P) 170 10367 = block10367n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 10367 block10367n85 block10452n85 block10367n85eq block10452n85eq
def block10197n340 := block10197n170 + (block10367n170 <<< 1797070)
theorem block10197n340eq : catRows 10571 (row 11 31 31 P) 340 10197 = block10197n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 10197 block10197n170 block10367n170 block10197n170eq block10367n170eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10537n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10537n85eq : catRows 10571 (row 11 31 31 P) 85 10537 = block10537n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10622n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10622)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10622n85eq : catRows 10571 (row 11 31 31 P) 85 10622 = block10622n85 := by decide +kernel
def block10537n170 := block10537n85 + (block10622n85 <<< 898535)
theorem block10537n170eq : catRows 10571 (row 11 31 31 P) 170 10537 = block10537n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 10537 block10537n85 block10622n85 block10537n85eq block10622n85eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10707n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10707)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10707n85eq : catRows 10571 (row 11 31 31 P) 85 10707 = block10707n85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10792n85 := eval% (catRows 10571 (row 11 31 31 P) 85 10792)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10792n85eq : catRows 10571 (row 11 31 31 P) 85 10792 = block10792n85 := by decide +kernel
def block10707n170 := block10707n85 + (block10792n85 <<< 898535)
theorem block10707n170eq : catRows 10571 (row 11 31 31 P) 170 10707 = block10707n170 :=
  PivotSteps.join 10571 (row 11 31 31 P) 85 85 10707 block10707n85 block10792n85 block10707n85eq block10792n85eq
def block10537n340 := block10537n170 + (block10707n170 <<< 1797070)
theorem block10537n340eq : catRows 10571 (row 11 31 31 P) 340 10537 = block10537n340 :=
  PivotSteps.join 10571 (row 11 31 31 P) 170 170 10537 block10537n170 block10707n170 block10537n170eq block10707n170eq
def block10197n680 := block10197n340 + (block10537n340 <<< 3594140)
theorem block10197n680eq : catRows 10571 (row 11 31 31 P) 680 10197 = block10197n680 :=
  PivotSteps.join 10571 (row 11 31 31 P) 340 340 10197 block10197n340 block10537n340 block10197n340eq block10537n340eq
def block9517n1360 := block9517n680 + (block10197n680 <<< 7188280)
theorem block9517n1360eq : catRows 10571 (row 11 31 31 P) 1360 9517 = block9517n1360 :=
  PivotSteps.join 10571 (row 11 31 31 P) 680 680 9517 block9517n680 block10197n680 block9517n680eq block10197n680eq
def block8157n2720 := block8157n1360 + (block9517n1360 <<< 14376560)
theorem block8157n2720eq : catRows 10571 (row 11 31 31 P) 2720 8157 = block8157n2720 :=
  PivotSteps.join 10571 (row 11 31 31 P) 1360 1360 8157 block8157n1360 block9517n1360 block8157n1360eq block9517n1360eq
def block5438n5439 := block5438n2719 + (block8157n2720 <<< 28742549)
theorem block5438n5439eq : catRows 10571 (row 11 31 31 P) 5439 5438 = block5438n5439 :=
  PivotSteps.join 10571 (row 11 31 31 P) 2719 2720 5438 block5438n2719 block8157n2720 block5438n2719eq block8157n2720eq
def block0n10877 := block0n5438 + (block5438n5439 <<< 57485098)
theorem block0n10877eq : catRows 10571 (row 11 31 31 P) 10877 0 = block0n10877 :=
  PivotSteps.join 10571 (row 11 31 31 P) 5438 5439 0 block0n5438 block5438n5439 block0n5438eq block5438n5439eq
def initialWord := block0n10877
theorem initialEq : catRows 10571 (row 11 31 31 P) 10877 0 = initialWord := block0n10877eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 10571 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 10571 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 10571 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 10571 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 10571 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 10571 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 10571 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 10571 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 10571 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 10571 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 10571 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 10571 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 10571 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 10571 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 10571 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 10571 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 10571 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 10571 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 10571 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 10571 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 10571 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 10571 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 10571 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 10571 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 10571 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 10571 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 10571 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 10571 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 10571 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 10571 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 10571 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 10571 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 10571 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 10571 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 10571 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 10571 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 10571 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 10571 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 10571 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 10571 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 10571 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 10571 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 10571 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 10571 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 10571 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 10571 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 10571 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 10571 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 10571 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 10571 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 10571 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 10571 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 10571 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 10571 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 10571 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 10571 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 10571 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 10571 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 10571 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 10571 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 10571 mask 11 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 10571 mask 11 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 10571 mask 11 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 10571 mask 11 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 10571 mask 11 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 10571 mask 11 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 10571 mask 11 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 10571 mask 11 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 10571 mask 11 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 10571 mask 11 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 10571 mask 11 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 10571 mask 11 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 10571 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 10571 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 10571 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 10571 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 10571 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 10571 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 10571 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 10571 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 10571 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 10571 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 10571 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 10571 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 10571 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 10571 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 10571 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 10571 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 10571 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 10571 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 10571 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 10571 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 10571 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 10571 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 10571 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 10571 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 10571 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 10571 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 10571 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 10571 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 10571 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 10571 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 10571 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 10571 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 10571 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 10571 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 10571 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 10571 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 10571 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 10571 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 10571 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 10571 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 10571 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 10571 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 10571 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 10571 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 10571 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 10571 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 10571 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 10571 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 10571 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 10571 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 10571 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 10571 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 10571 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 10571 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 10571 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 10571 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 10571 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 10571 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 10571 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 10571 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 10571 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 10571 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 10571 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 10571 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 10571 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 10571 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 10571 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 10571 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 10571 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 10571 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 10571 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 10571 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 10571 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 10571 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 10571 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 10571 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 10571 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 10571 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 10571 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 10571 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 10571 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 10571 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 10571 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 10571 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 10571 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 10571 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 10571 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 10571 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 10571 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 10571 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 10571 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 10571 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 10571 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 10571 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 10571 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 10571 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 10571 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 10571 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 10571 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 10571 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 10571 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 10571 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 10571 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 10571 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 10571 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 10571 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 10571 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 10571 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 10571 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 10571 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 10571 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 10571 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 10571 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 10571 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 10571 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 10571 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 10571 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 10571 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 10571 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 10571 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 10571 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 10571 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 10571 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 10571 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 10571 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 10571 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 10571 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 10571 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 10571 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 10571 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 10571 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 10571 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 10571 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 10571 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 10571 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 10571 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 10571 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 10571 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 10571 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 10571 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 10571 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 10571 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 10571 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 10571 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 10571 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 10571 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 10571 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 10571 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 10571 mask 12 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 10571 mask 12 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 10571 mask 12 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 10571 mask 12 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 10571 mask 12 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 10571 mask 12 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 10571 mask 12 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 10571 mask 12 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 10571 mask 12 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 10571 mask 12 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 10571 mask 12 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 10571 mask 12 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 10571 mask 12 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 10571 mask 12 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 10571 mask 12 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 10571 mask 12 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 10571 mask 12 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 10571 mask 12 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 10571 mask 12 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 10571 mask 12 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 10571 mask 12 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 10571 mask 12 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 10571 mask 12 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 10571 mask 12 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 10571 mask 12 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 10571 mask 12 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 10571 mask 12 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 10571 mask 12 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 10571 mask 12 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 10571 mask 12 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 10571 mask 12 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 10571 mask 12 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 10571 mask 12 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 10571 mask 12 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 10571 mask 12 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 10571 mask 12 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 10571 mask 12 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 10571 mask 12 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 10571 mask 12 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 10571 mask 12 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 10571 mask 12 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 10571 mask 12 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 10571 mask 12 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 10571 mask 12 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 10571 mask 12 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 10571 mask 12 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 10571 mask 12 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 10571 mask 12 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 10571 mask 12 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 10571 mask 12 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 10571 mask 12 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 10571 mask 12 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 10571 mask 12 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 10571 mask 12 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 10571 mask 12 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 10571 mask 12 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 10571 mask 12 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 10571 mask 12 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 10571 mask 12 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 10571 mask 12 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 10571 mask 12 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 10571 mask 12 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 10571 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 10571 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 10571 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 10571 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 10571 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 10571 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 10571 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 10571 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 10571 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 10571 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 10571 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 10571 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 10571 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 10571 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 10571 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 10571 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 10571 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 10571 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 10571 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 10571 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 10571 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 10571 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 10571 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 10571 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 10571 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 10571 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 10571 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 10571 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 10571 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 10571 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 10571 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 10571 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 10571 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 10571 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 10571 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 10571 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 10571 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 10571 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 10571 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 10571 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 10571 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 10571 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 10571 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 10571 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 10571 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 10571 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 10571 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 10571 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 10571 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 10571 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 10571 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 10571 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 10571 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 10571 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 10571 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 10571 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 10571 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 10571 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 10571 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 10571 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 10571 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 10571 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 10571 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 10571 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 10571 mask 13 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 10571 mask 13 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 10571 mask 13 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 10571 mask 13 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 10571 mask 13 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 10571 mask 13 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 10571 mask 13 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 10571 mask 13 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 10571 mask 13 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 10571 mask 13 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 10571 mask 13 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 10571 mask 13 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 10571 mask 13 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 10571 mask 13 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 10571 mask 13 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 10571 mask 13 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 10571 mask 13 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 10571 mask 13 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 10571 mask 13 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 10571 mask 13 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 10571 mask 13 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 10571 mask 13 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 10571 mask 13 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 10571 mask 13 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 10571 mask 13 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 10571 mask 13 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 10571 mask 13 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 10571 mask 13 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 10571 mask 13 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 10571 mask 13 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 10571 mask 13 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 10571 mask 13 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 10571 mask 13 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 10571 mask 13 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 10571 mask 13 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 10571 mask 13 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 10571 mask 13 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 10571 mask 13 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 10571 mask 13 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 10571 mask 13 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 10571 mask 13 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 10571 mask 13 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 10571 mask 13 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 10571 mask 13 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 10571 mask 13 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 10571 mask 13 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 10571 mask 13 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 10571 mask 13 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 10571 mask 13 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 10571 mask 13 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 10571 mask 13 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 10571 mask 13 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 10571 mask 13 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 10571 mask 13 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 10571 mask 13 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 10571 mask 13 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 10571 mask 13 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 10571 mask 13 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 10571 mask 13 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 10571 mask 13 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 10571 mask 13 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 10571 mask 13 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 10571 mask 13 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 10571 mask 13 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 10571 mask 13 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 10571 mask 13 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 10571 mask 13 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 10571 mask 13 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 10571 mask 13 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 10571 mask 13 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 10571 mask 13 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 10571 mask 13 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 10571 mask 13 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 10571 mask 13 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 10571 mask 13 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 10571 mask 13 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 10571 mask 13 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 10571 mask 13 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 10571 mask 13 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 10571 mask 13 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 10571 mask 13 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 10571 mask 13 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 10571 mask 13 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 10571 mask 13 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 10571 mask 13 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 10571 mask 13 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 10571 mask 13 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 10571 mask 13 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 10571 mask 13 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 10571 mask 13 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 10571 mask 13 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 10571 mask 13 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 10571 mask 13 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 10571 mask 13 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 10571 mask 13 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 10571 mask 13 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 10571 mask 13 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 10571 mask 13 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 10571 mask 14 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 10571 mask 14 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 10571 mask 14 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 10571 mask 14 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 10571 mask 14 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 10571 mask 14 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 10571 mask 14 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 10571 mask 14 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 10571 mask 14 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 10571 mask 14 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 10571 mask 14 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 10571 mask 14 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 10571 mask 14 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 10571 mask 14 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 10571 mask 14 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 10571 mask 14 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 10571 mask 14 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 10571 mask 14 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 10571 mask 14 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 10571 mask 14 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 10571 mask 14 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 10571 mask 14 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 10571 mask 14 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 10571 mask 14 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 10571 mask 14 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 10571 mask 14 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 10571 mask 14 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 10571 mask 14 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 10571 mask 14 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 10571 mask 14 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 10571 mask 14 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 10571 mask 14 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 10571 mask 14 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 10571 mask 14 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 10571 mask 14 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 10571 mask 14 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 10571 mask 14 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 10571 mask 14 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 10571 mask 14 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 10571 mask 14 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 10571 mask 14 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 10571 mask 14 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 10571 mask 14 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 10571 mask 14 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 10571 mask 14 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 10571 mask 14 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 10571 mask 14 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 10571 mask 14 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 10571 mask 14 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 10571 mask 14 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 10571 mask 14 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 10571 mask 14 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 10571 mask 14 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 10571 mask 14 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 10571 mask 14 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 10571 mask 14 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 10571 mask 14 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 10571 mask 14 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 10571 mask 14 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 10571 mask 14 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 10571 mask 14 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 10571 mask 14 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 10571 mask 14 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 10571 mask 14 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 10571 mask 14 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 10571 mask 14 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 10571 mask 14 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 10571 mask 14 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 10571 mask 14 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 10571 mask 14 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 10571 mask 14 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 10571 mask 14 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 10571 mask 14 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 10571 mask 14 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 10571 mask 14 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 10571 mask 14 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 10571 mask 14 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 10571 mask 14 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 10571 mask 15 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 10571 mask 15 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 10571 mask 15 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 10571 mask 15 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 10571 mask 15 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 10571 mask 15 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 10571 mask 15 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 10571 mask 15 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 10571 mask 15 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 10571 mask 15 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 10571 mask 15 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 10571 mask 15 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 10571 mask 15 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 10571 mask 15 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 10571 mask 15 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 10571 mask 15 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 10571 mask 15 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 10571 mask 15 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 10571 mask 15 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 10571 mask 15 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 10571 mask 15 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 10571 mask 15 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 10571 mask 15 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 10571 mask 15 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 10571 mask 15 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 10571 mask 15 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 10571 mask 15 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 10571 mask 15 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 10571 mask 15 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 10571 mask 15 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 10571 mask 15 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 10571 mask 15 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 10571 mask 15 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 10571 mask 15 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 10571 mask 15 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 10571 mask 15 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 10571 mask 15 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 10571 mask 15 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 10571 mask 15 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 10571 mask 15 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 10571 mask 15 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 10571 mask 15 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 10571 mask 15 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 10571 mask 15 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 10571 mask 15 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 10571 mask 15 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 10571 mask 15 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 10571 mask 15 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 10571 mask 15 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 10571 mask 15 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 10571 mask 15 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 10571 mask 15 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 10571 mask 15 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 10571 mask 15 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 10571 mask 15 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 10571 mask 15 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 10571 mask 15 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 10571 mask 15 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 10571 mask 15 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 10571 mask 15 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 10571 mask 15 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 10571 mask 15 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 10571 mask 15 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 10571 mask 15 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 10571 mask 15 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 10571 mask 15 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 10571 mask 16 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 10571 mask 16 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 10571 mask 16 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 10571 mask 16 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 10571 mask 16 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 10571 mask 16 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 10571 mask 16 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 10571 mask 16 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 10571 mask 16 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 10571 mask 16 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 10571 mask 16 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 10571 mask 16 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 10571 mask 16 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 10571 mask 16 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 10571 mask 16 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 10571 mask 16 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 10571 mask 16 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 10571 mask 16 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 10571 mask 16 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 10571 mask 16 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 10571 mask 16 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 10571 mask 16 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 10571 mask 16 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 10571 mask 16 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 10571 mask 16 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 10571 mask 16 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 10571 mask 16 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 10571 mask 16 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 10571 mask 16 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 10571 mask 16 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 10571 mask 16 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 10571 mask 16 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 10571 mask 16 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 10571 mask 16 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 10571 mask 16 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 10571 mask 16 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 10571 mask 16 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 10571 mask 16 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 10571 mask 16 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 10571 mask 16 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 10571 mask 16 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 10571 mask 16 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 10571 mask 16 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 10571 mask 16 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 10571 mask 16 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 10571 mask 16 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 10571 mask 16 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 10571 mask 16 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 10571 mask 16 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 10571 mask 16 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 10571 mask 16 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 10571 mask 16 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 10571 mask 17 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 10571 mask 17 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 10571 mask 17 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 10571 mask 17 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 10571 mask 17 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 10571 mask 17 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 10571 mask 17 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 10571 mask 17 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 10571 mask 17 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 10571 mask 17 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 10571 mask 17 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 10571 mask 17 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 10571 mask 17 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 10571 mask 17 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 10571 mask 17 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 10571 mask 17 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 10571 mask 17 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 10571 mask 17 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 10571 mask 17 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 10571 mask 17 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 10571 mask 17 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 10571 mask 17 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 10571 mask 17 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 10571 mask 17 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 10571 mask 17 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 10571 mask 17 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 10571 mask 17 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 10571 mask 17 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 10571 mask 17 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 10571 mask 17 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 10571 mask 17 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 10571 mask 17 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 10571 mask 17 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 10571 mask 17 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 10571 mask 17 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 10571 mask 17 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 10571 mask 17 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 10571 mask 17 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 10571 mask 17 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 10571 mask 17 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 10571 mask 17 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 10571 mask 17 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 10571 mask 17 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 10571 mask 17 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 10571 mask 17 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 10571 mask 17 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 10571 mask 18 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 10571 mask 18 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 10571 mask 18 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 10571 mask 18 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 10571 mask 18 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 10571 mask 18 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 10571 mask 18 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 10571 mask 18 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 10571 mask 18 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 10571 mask 18 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 10571 mask 18 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 10571 mask 18 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 10571 mask 18 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 10571 mask 18 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 10571 mask 18 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 10571 mask 18 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 10571 mask 18 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 10571 mask 18 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 10571 mask 18 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 10571 mask 18 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 10571 mask 18 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 10571 mask 18 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 10571 mask 18 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 10571 mask 18 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 10571 mask 18 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 10571 mask 18 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 10571 mask 18 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 10571 mask 18 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 10571 mask 18 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 10571 mask 18 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 10571 mask 18 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 10571 mask 18 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 10571 mask 18 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 10571 mask 18 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 10571 mask 18 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 10571 mask 18 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 10571 mask 18 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 10571 mask 18 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 10571 mask 19 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 10571 mask 19 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 10571 mask 19 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 10571 mask 19 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 10571 mask 19 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 10571 mask 19 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 10571 mask 19 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 10571 mask 19 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 10571 mask 19 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 10571 mask 19 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 10571 mask 19 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 10571 mask 19 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 10571 mask 19 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 10571 mask 19 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 10571 mask 19 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 10571 mask 19 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 10571 mask 19 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 10571 mask 19 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 10571 mask 19 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 10571 mask 19 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 10571 mask 19 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 10571 mask 19 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 10571 mask 19 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 10571 mask 19 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 10571 mask 19 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 10571 mask 19 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 10571 mask 19 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 10571 mask 19 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 10571 mask 19 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 10571 mask 19 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 10571 mask 19 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 10571 mask 19 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 10571 mask 20 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 10571 mask 20 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 10571 mask 20 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 10571 mask 20 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 10571 mask 20 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 10571 mask 20 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 10571 mask 20 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 10571 mask 20 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 10571 mask 20 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 10571 mask 20 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 10571 mask 20 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 10571 mask 20 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 10571 mask 20 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 10571 mask 20 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 10571 mask 20 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 10571 mask 20 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 10571 mask 20 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 10571 mask 20 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 10571 mask 20 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 10571 mask 20 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 10571 mask 20 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 10571 mask 20 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 10571 mask 20 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 10571 mask 20 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 10571 mask 20 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 10571 mask 20 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 10571 mask 20 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 10571 mask 20 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 10571 mask 21 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 10571 mask 21 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 10571 mask 21 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 10571 mask 21 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 10571 mask 21 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 10571 mask 21 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 10571 mask 21 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 10571 mask 21 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 10571 mask 21 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 10571 mask 21 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 10571 mask 21 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 10571 mask 21 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 10571 mask 21 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 10571 mask 21 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 10571 mask 21 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 10571 mask 21 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 10571 mask 21 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 10571 mask 21 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 10571 mask 21 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 10571 mask 21 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 10571 mask 21 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 10571 mask 21 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 10571 mask 21 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 10571 mask 21 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 10571 mask 22 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 10571 mask 22 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 10571 mask 22 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 10571 mask 22 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 10571 mask 22 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 10571 mask 22 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 10571 mask 22 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 10571 mask 22 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 10571 mask 22 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 10571 mask 22 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 10571 mask 22 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 10571 mask 22 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 10571 mask 22 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 10571 mask 22 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 10571 mask 22 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 10571 mask 22 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 10571 mask 22 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 10571 mask 22 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 10571 mask 22 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 10571 mask 22 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 10571 mask 23 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 10571 mask 23 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 10571 mask 23 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 10571 mask 23 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 10571 mask 23 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 10571 mask 23 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 10571 mask 23 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 10571 mask 23 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 10571 mask 23 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 10571 mask 23 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 10571 mask 23 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 10571 mask 23 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 10571 mask 23 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 10571 mask 23 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 10571 mask 23 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 10571 mask 23 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 10571 mask 23 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 10571 mask 23 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 10571 mask 24 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 10571 mask 24 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 10571 mask 24 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 10571 mask 24 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 10571 mask 24 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 10571 mask 24 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 10571 mask 24 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 10571 mask 24 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 10571 mask 24 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 10571 mask 24 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 10571 mask 24 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 10571 mask 24 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 10571 mask 24 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 10571 mask 24 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 10571 mask 24 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 10571 mask 24 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 10571 mask 25 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 10571 mask 25 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 10571 mask 25 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 10571 mask 25 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 10571 mask 25 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 10571 mask 25 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 10571 mask 25 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 10571 mask 25 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 10571 mask 25 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 10571 mask 25 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 10571 mask 25 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 10571 mask 25 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 10571 mask 25 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 10571 mask 25 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 10571 mask 25 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 10571 mask 25 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 10571 mask 26 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 10571 mask 26 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 10571 mask 26 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 10571 mask 26 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 10571 mask 26 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 10571 mask 26 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 10571 mask 26 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 10571 mask 26 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 10571 mask 26 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 10571 mask 26 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 10571 mask 26 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 10571 mask 26 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 10571 mask 27 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 10571 mask 27 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 10571 mask 27 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 10571 mask 27 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 10571 mask 27 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 10571 mask 27 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 10571 mask 27 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 10571 mask 27 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 10571 mask 27 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 10571 mask 27 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 10571 mask 27 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 10571 mask 27 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 10571 mask 28 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 10571 mask 28 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 10571 mask 28 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 10571 mask 28 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 10571 mask 28 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 10571 mask 28 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 10571 mask 28 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 10571 mask 28 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 10571 mask 28 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 10571 mask 28 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 10571 mask 29 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 10571 mask 29 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 10571 mask 29 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 10571 mask 29 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 10571 mask 29 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 10571 mask 29 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 10571 mask 29 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 10571 mask 29 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 10571 mask 29 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 10571 mask 29 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 10571 mask 30 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 10571 mask 30 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 10571 mask 30 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 10571 mask 30 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 10571 mask 30 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 10571 mask 30 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 10571 mask 30 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 10571 mask 30 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 10571 mask 31 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 10571 mask 31 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 10571 mask 31 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 10571 mask 31 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 10571 mask 31 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 10571 mask 31 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 10571 mask 31 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 10571 mask 31 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 10571 mask 32 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 10571 mask 32 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 10571 mask 32 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 10571 mask 32 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 10571 mask 32 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 10571 mask 32 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 10571 mask 33 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 10571 mask 33 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 10571 mask 33 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 10571 mask 33 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 10571 mask 33 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 10571 mask 33 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 10571 mask 34 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 10571 mask 34 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 10571 mask 34 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 10571 mask 34 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 10571 mask 34 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 10571 mask 34 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 10571 mask 35 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 10571 mask 35 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 10571 mask 35 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 10571 mask 35 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 10571 mask 35 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 10571 mask 35 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 10571 mask 36 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 10571 mask 36 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 10571 mask 36 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 10571 mask 36 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 10571 mask 37 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 10571 mask 37 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 10571 mask 37 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 10571 mask 37 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 10571 mask 38 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 10571 mask 38 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 10571 mask 38 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 10571 mask 38 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 10571 mask 39 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 10571 mask 39 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 10571 mask 39 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 10571 mask 39 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 10571 mask 40 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 10571 mask 40 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 10571 mask 40 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 10571 mask 40 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 10571 mask 41 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 10571 mask 41 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 10571 mask 41 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 10571 mask 41 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 10571 mask 42 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 10571 mask 42 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 10571 mask 43 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 10571 mask 43 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 10571 mask 43 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 10571 mask 43 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 10571 mask 44 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 10571 mask 44 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 10571 mask 45 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 10571 mask 45 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 10571 mask 46 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 10571 mask 46 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 10571 mask 46 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 10571 mask 46 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 10571 mask 47 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 10571 mask 47 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 10571 mask 48 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 10571 mask 48 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 10571 mask 49 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 10571 mask 49 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 10571 mask 50 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 10571 mask 50 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 10571 mask 51 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 10571 mask 51 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 10571 mask 53 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 10571 mask 53 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 10571 mask 54 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 10571 mask 54 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 10571 mask 55 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 10571 mask 55 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 10571 mask 57 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 10571 mask 57 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 10571 mask 59 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 10571 mask 59 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 10571 mask 60 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 10571 mask 60 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 10571 mask 62 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 10571 mask 62 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 10571 mask 65 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 10571 mask 65 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 10571 mask 67 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 10571 mask 67 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 10571 mask 70 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 10571 mask 70 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 10571 mask 73 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 10571 mask 73 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 10571 mask 76 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 10571 mask 76 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 10571 mask 81 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 10571 mask 81 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 10571 mask 85 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 10571 mask 85 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 10571 mask 91 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 10571 mask 91 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 10571 mask 98 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 10571 mask 98 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 10571 mask 107 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 10571 mask 107 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 10571 mask 119 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 10571 mask 119 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 10571 mask 136 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 10571 mask 136 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 10571 mask 161 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 10571 mask 161 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 10571 mask 208 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 10571 mask 208 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 10571 mask 333 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 10571 mask 333 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 10571 mask 16 z527 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 31 31 149 P 10869 ops=true :=
  PivotSteps.verify_of_pass 11 31 31 149 P 10869 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 10571 mask 10 10859 z0 z1 step0 (PivotSteps.append 10571 mask 10 10849 z1 z2 step1 (PivotSteps.append 10571 mask 10 10839 z2 z3 step2 (PivotSteps.append 10571 mask 10 10829 z3 z4 step3 (PivotSteps.append 10571 mask 10 10819 z4 z5 step4 (PivotSteps.append 10571 mask 10 10809 z5 z6 step5 (PivotSteps.append 10571 mask 10 10799 z6 z7 step6 (PivotSteps.append 10571 mask 10 10789 z7 z8 step7 (PivotSteps.append 10571 mask 10 10779 z8 z9 step8 (PivotSteps.append 10571 mask 10 10769 z9 z10 step9 (PivotSteps.append 10571 mask 10 10759 z10 z11 step10 (PivotSteps.append 10571 mask 10 10749 z11 z12 step11 (PivotSteps.append 10571 mask 10 10739 z12 z13 step12 (PivotSteps.append 10571 mask 10 10729 z13 z14 step13 (PivotSteps.append 10571 mask 10 10719 z14 z15 step14 (PivotSteps.append 10571 mask 10 10709 z15 z16 step15 (PivotSteps.append 10571 mask 10 10699 z16 z17 step16 (PivotSteps.append 10571 mask 10 10689 z17 z18 step17 (PivotSteps.append 10571 mask 10 10679 z18 z19 step18 (PivotSteps.append 10571 mask 10 10669 z19 z20 step19 (PivotSteps.append 10571 mask 10 10659 z20 z21 step20 (PivotSteps.append 10571 mask 10 10649 z21 z22 step21 (PivotSteps.append 10571 mask 10 10639 z22 z23 step22 (PivotSteps.append 10571 mask 10 10629 z23 z24 step23 (PivotSteps.append 10571 mask 10 10619 z24 z25 step24 (PivotSteps.append 10571 mask 10 10609 z25 z26 step25 (PivotSteps.append 10571 mask 10 10599 z26 z27 step26 (PivotSteps.append 10571 mask 10 10589 z27 z28 step27 (PivotSteps.append 10571 mask 10 10579 z28 z29 step28 (PivotSteps.append 10571 mask 10 10569 z29 z30 step29 (PivotSteps.append 10571 mask 11 10558 z30 z31 step30 (PivotSteps.append 10571 mask 11 10547 z31 z32 step31 (PivotSteps.append 10571 mask 11 10536 z32 z33 step32 (PivotSteps.append 10571 mask 11 10525 z33 z34 step33 (PivotSteps.append 10571 mask 11 10514 z34 z35 step34 (PivotSteps.append 10571 mask 11 10503 z35 z36 step35 (PivotSteps.append 10571 mask 11 10492 z36 z37 step36 (PivotSteps.append 10571 mask 11 10481 z37 z38 step37 (PivotSteps.append 10571 mask 11 10470 z38 z39 step38 (PivotSteps.append 10571 mask 11 10459 z39 z40 step39 (PivotSteps.append 10571 mask 11 10448 z40 z41 step40 (PivotSteps.append 10571 mask 11 10437 z41 z42 step41 (PivotSteps.append 10571 mask 11 10426 z42 z43 step42 (PivotSteps.append 10571 mask 11 10415 z43 z44 step43 (PivotSteps.append 10571 mask 11 10404 z44 z45 step44 (PivotSteps.append 10571 mask 11 10393 z45 z46 step45 (PivotSteps.append 10571 mask 11 10382 z46 z47 step46 (PivotSteps.append 10571 mask 11 10371 z47 z48 step47 (PivotSteps.append 10571 mask 11 10360 z48 z49 step48 (PivotSteps.append 10571 mask 11 10349 z49 z50 step49 (PivotSteps.append 10571 mask 11 10338 z50 z51 step50 (PivotSteps.append 10571 mask 11 10327 z51 z52 step51 (PivotSteps.append 10571 mask 11 10316 z52 z53 step52 (PivotSteps.append 10571 mask 11 10305 z53 z54 step53 (PivotSteps.append 10571 mask 11 10294 z54 z55 step54 (PivotSteps.append 10571 mask 11 10283 z55 z56 step55 (PivotSteps.append 10571 mask 11 10272 z56 z57 step56 (PivotSteps.append 10571 mask 11 10261 z57 z58 step57 (PivotSteps.append 10571 mask 11 10250 z58 z59 step58 (PivotSteps.append 10571 mask 11 10239 z59 z60 step59 (PivotSteps.append 10571 mask 11 10228 z60 z61 step60 (PivotSteps.append 10571 mask 11 10217 z61 z62 step61 (PivotSteps.append 10571 mask 11 10206 z62 z63 step62 (PivotSteps.append 10571 mask 11 10195 z63 z64 step63 (PivotSteps.append 10571 mask 11 10184 z64 z65 step64 (PivotSteps.append 10571 mask 11 10173 z65 z66 step65 (PivotSteps.append 10571 mask 11 10162 z66 z67 step66 (PivotSteps.append 10571 mask 11 10151 z67 z68 step67 (PivotSteps.append 10571 mask 11 10140 z68 z69 step68 (PivotSteps.append 10571 mask 11 10129 z69 z70 step69 (PivotSteps.append 10571 mask 11 10118 z70 z71 step70 (PivotSteps.append 10571 mask 11 10107 z71 z72 step71 (PivotSteps.append 10571 mask 11 10096 z72 z73 step72 (PivotSteps.append 10571 mask 11 10085 z73 z74 step73 (PivotSteps.append 10571 mask 11 10074 z74 z75 step74 (PivotSteps.append 10571 mask 11 10063 z75 z76 step75 (PivotSteps.append 10571 mask 11 10052 z76 z77 step76 (PivotSteps.append 10571 mask 11 10041 z77 z78 step77 (PivotSteps.append 10571 mask 11 10030 z78 z79 step78 (PivotSteps.append 10571 mask 11 10019 z79 z80 step79 (PivotSteps.append 10571 mask 11 10008 z80 z81 step80 (PivotSteps.append 10571 mask 11 9997 z81 z82 step81 (PivotSteps.append 10571 mask 11 9986 z82 z83 step82 (PivotSteps.append 10571 mask 11 9975 z83 z84 step83 (PivotSteps.append 10571 mask 11 9964 z84 z85 step84 (PivotSteps.append 10571 mask 11 9953 z85 z86 step85 (PivotSteps.append 10571 mask 11 9942 z86 z87 step86 (PivotSteps.append 10571 mask 11 9931 z87 z88 step87 (PivotSteps.append 10571 mask 11 9920 z88 z89 step88 (PivotSteps.append 10571 mask 11 9909 z89 z90 step89 (PivotSteps.append 10571 mask 11 9898 z90 z91 step90 (PivotSteps.append 10571 mask 11 9887 z91 z92 step91 (PivotSteps.append 10571 mask 11 9876 z92 z93 step92 (PivotSteps.append 10571 mask 11 9865 z93 z94 step93 (PivotSteps.append 10571 mask 11 9854 z94 z95 step94 (PivotSteps.append 10571 mask 11 9843 z95 z96 step95 (PivotSteps.append 10571 mask 11 9832 z96 z97 step96 (PivotSteps.append 10571 mask 11 9821 z97 z98 step97 (PivotSteps.append 10571 mask 11 9810 z98 z99 step98 (PivotSteps.append 10571 mask 11 9799 z99 z100 step99 (PivotSteps.append 10571 mask 11 9788 z100 z101 step100 (PivotSteps.append 10571 mask 11 9777 z101 z102 step101 (PivotSteps.append 10571 mask 11 9766 z102 z103 step102 (PivotSteps.append 10571 mask 11 9755 z103 z104 step103 (PivotSteps.append 10571 mask 11 9744 z104 z105 step104 (PivotSteps.append 10571 mask 11 9733 z105 z106 step105 (PivotSteps.append 10571 mask 11 9722 z106 z107 step106 (PivotSteps.append 10571 mask 11 9711 z107 z108 step107 (PivotSteps.append 10571 mask 11 9700 z108 z109 step108 (PivotSteps.append 10571 mask 11 9689 z109 z110 step109 (PivotSteps.append 10571 mask 12 9677 z110 z111 step110 (PivotSteps.append 10571 mask 12 9665 z111 z112 step111 (PivotSteps.append 10571 mask 12 9653 z112 z113 step112 (PivotSteps.append 10571 mask 12 9641 z113 z114 step113 (PivotSteps.append 10571 mask 12 9629 z114 z115 step114 (PivotSteps.append 10571 mask 12 9617 z115 z116 step115 (PivotSteps.append 10571 mask 12 9605 z116 z117 step116 (PivotSteps.append 10571 mask 12 9593 z117 z118 step117 (PivotSteps.append 10571 mask 12 9581 z118 z119 step118 (PivotSteps.append 10571 mask 12 9569 z119 z120 step119 (PivotSteps.append 10571 mask 12 9557 z120 z121 step120 (PivotSteps.append 10571 mask 12 9545 z121 z122 step121 (PivotSteps.append 10571 mask 12 9533 z122 z123 step122 (PivotSteps.append 10571 mask 12 9521 z123 z124 step123 (PivotSteps.append 10571 mask 12 9509 z124 z125 step124 (PivotSteps.append 10571 mask 12 9497 z125 z126 step125 (PivotSteps.append 10571 mask 12 9485 z126 z127 step126 (PivotSteps.append 10571 mask 12 9473 z127 z128 step127 (PivotSteps.append 10571 mask 12 9461 z128 z129 step128 (PivotSteps.append 10571 mask 12 9449 z129 z130 step129 (PivotSteps.append 10571 mask 12 9437 z130 z131 step130 (PivotSteps.append 10571 mask 12 9425 z131 z132 step131 (PivotSteps.append 10571 mask 12 9413 z132 z133 step132 (PivotSteps.append 10571 mask 12 9401 z133 z134 step133 (PivotSteps.append 10571 mask 12 9389 z134 z135 step134 (PivotSteps.append 10571 mask 12 9377 z135 z136 step135 (PivotSteps.append 10571 mask 12 9365 z136 z137 step136 (PivotSteps.append 10571 mask 12 9353 z137 z138 step137 (PivotSteps.append 10571 mask 12 9341 z138 z139 step138 (PivotSteps.append 10571 mask 12 9329 z139 z140 step139 (PivotSteps.append 10571 mask 12 9317 z140 z141 step140 (PivotSteps.append 10571 mask 12 9305 z141 z142 step141 (PivotSteps.append 10571 mask 12 9293 z142 z143 step142 (PivotSteps.append 10571 mask 12 9281 z143 z144 step143 (PivotSteps.append 10571 mask 12 9269 z144 z145 step144 (PivotSteps.append 10571 mask 12 9257 z145 z146 step145 (PivotSteps.append 10571 mask 12 9245 z146 z147 step146 (PivotSteps.append 10571 mask 12 9233 z147 z148 step147 (PivotSteps.append 10571 mask 12 9221 z148 z149 step148 (PivotSteps.append 10571 mask 12 9209 z149 z150 step149 (PivotSteps.append 10571 mask 12 9197 z150 z151 step150 (PivotSteps.append 10571 mask 12 9185 z151 z152 step151 (PivotSteps.append 10571 mask 12 9173 z152 z153 step152 (PivotSteps.append 10571 mask 12 9161 z153 z154 step153 (PivotSteps.append 10571 mask 12 9149 z154 z155 step154 (PivotSteps.append 10571 mask 12 9137 z155 z156 step155 (PivotSteps.append 10571 mask 12 9125 z156 z157 step156 (PivotSteps.append 10571 mask 12 9113 z157 z158 step157 (PivotSteps.append 10571 mask 12 9101 z158 z159 step158 (PivotSteps.append 10571 mask 12 9089 z159 z160 step159 (PivotSteps.append 10571 mask 12 9077 z160 z161 step160 (PivotSteps.append 10571 mask 12 9065 z161 z162 step161 (PivotSteps.append 10571 mask 12 9053 z162 z163 step162 (PivotSteps.append 10571 mask 12 9041 z163 z164 step163 (PivotSteps.append 10571 mask 12 9029 z164 z165 step164 (PivotSteps.append 10571 mask 12 9017 z165 z166 step165 (PivotSteps.append 10571 mask 12 9005 z166 z167 step166 (PivotSteps.append 10571 mask 12 8993 z167 z168 step167 (PivotSteps.append 10571 mask 12 8981 z168 z169 step168 (PivotSteps.append 10571 mask 12 8969 z169 z170 step169 (PivotSteps.append 10571 mask 12 8957 z170 z171 step170 (PivotSteps.append 10571 mask 12 8945 z171 z172 step171 (PivotSteps.append 10571 mask 12 8933 z172 z173 step172 (PivotSteps.append 10571 mask 13 8920 z173 z174 step173 (PivotSteps.append 10571 mask 13 8907 z174 z175 step174 (PivotSteps.append 10571 mask 13 8894 z175 z176 step175 (PivotSteps.append 10571 mask 13 8881 z176 z177 step176 (PivotSteps.append 10571 mask 13 8868 z177 z178 step177 (PivotSteps.append 10571 mask 13 8855 z178 z179 step178 (PivotSteps.append 10571 mask 13 8842 z179 z180 step179 (PivotSteps.append 10571 mask 13 8829 z180 z181 step180 (PivotSteps.append 10571 mask 13 8816 z181 z182 step181 (PivotSteps.append 10571 mask 13 8803 z182 z183 step182 (PivotSteps.append 10571 mask 13 8790 z183 z184 step183 (PivotSteps.append 10571 mask 13 8777 z184 z185 step184 (PivotSteps.append 10571 mask 13 8764 z185 z186 step185 (PivotSteps.append 10571 mask 13 8751 z186 z187 step186 (PivotSteps.append 10571 mask 13 8738 z187 z188 step187 (PivotSteps.append 10571 mask 13 8725 z188 z189 step188 (PivotSteps.append 10571 mask 13 8712 z189 z190 step189 (PivotSteps.append 10571 mask 13 8699 z190 z191 step190 (PivotSteps.append 10571 mask 13 8686 z191 z192 step191 (PivotSteps.append 10571 mask 13 8673 z192 z193 step192 (PivotSteps.append 10571 mask 13 8660 z193 z194 step193 (PivotSteps.append 10571 mask 13 8647 z194 z195 step194 (PivotSteps.append 10571 mask 13 8634 z195 z196 step195 (PivotSteps.append 10571 mask 13 8621 z196 z197 step196 (PivotSteps.append 10571 mask 13 8608 z197 z198 step197 (PivotSteps.append 10571 mask 13 8595 z198 z199 step198 (PivotSteps.append 10571 mask 13 8582 z199 z200 step199 (PivotSteps.append 10571 mask 13 8569 z200 z201 step200 (PivotSteps.append 10571 mask 13 8556 z201 z202 step201 (PivotSteps.append 10571 mask 13 8543 z202 z203 step202 (PivotSteps.append 10571 mask 13 8530 z203 z204 step203 (PivotSteps.append 10571 mask 13 8517 z204 z205 step204 (PivotSteps.append 10571 mask 13 8504 z205 z206 step205 (PivotSteps.append 10571 mask 13 8491 z206 z207 step206 (PivotSteps.append 10571 mask 13 8478 z207 z208 step207 (PivotSteps.append 10571 mask 13 8465 z208 z209 step208 (PivotSteps.append 10571 mask 13 8452 z209 z210 step209 (PivotSteps.append 10571 mask 13 8439 z210 z211 step210 (PivotSteps.append 10571 mask 13 8426 z211 z212 step211 (PivotSteps.append 10571 mask 13 8413 z212 z213 step212 (PivotSteps.append 10571 mask 13 8400 z213 z214 step213 (PivotSteps.append 10571 mask 13 8387 z214 z215 step214 (PivotSteps.append 10571 mask 13 8374 z215 z216 step215 (PivotSteps.append 10571 mask 13 8361 z216 z217 step216 (PivotSteps.append 10571 mask 13 8348 z217 z218 step217 (PivotSteps.append 10571 mask 13 8335 z218 z219 step218 (PivotSteps.append 10571 mask 13 8322 z219 z220 step219 (PivotSteps.append 10571 mask 13 8309 z220 z221 step220 (PivotSteps.append 10571 mask 13 8296 z221 z222 step221 (PivotSteps.append 10571 mask 14 8282 z222 z223 step222 (PivotSteps.append 10571 mask 14 8268 z223 z224 step223 (PivotSteps.append 10571 mask 14 8254 z224 z225 step224 (PivotSteps.append 10571 mask 14 8240 z225 z226 step225 (PivotSteps.append 10571 mask 14 8226 z226 z227 step226 (PivotSteps.append 10571 mask 14 8212 z227 z228 step227 (PivotSteps.append 10571 mask 14 8198 z228 z229 step228 (PivotSteps.append 10571 mask 14 8184 z229 z230 step229 (PivotSteps.append 10571 mask 14 8170 z230 z231 step230 (PivotSteps.append 10571 mask 14 8156 z231 z232 step231 (PivotSteps.append 10571 mask 14 8142 z232 z233 step232 (PivotSteps.append 10571 mask 14 8128 z233 z234 step233 (PivotSteps.append 10571 mask 14 8114 z234 z235 step234 (PivotSteps.append 10571 mask 14 8100 z235 z236 step235 (PivotSteps.append 10571 mask 14 8086 z236 z237 step236 (PivotSteps.append 10571 mask 14 8072 z237 z238 step237 (PivotSteps.append 10571 mask 14 8058 z238 z239 step238 (PivotSteps.append 10571 mask 14 8044 z239 z240 step239 (PivotSteps.append 10571 mask 14 8030 z240 z241 step240 (PivotSteps.append 10571 mask 14 8016 z241 z242 step241 (PivotSteps.append 10571 mask 14 8002 z242 z243 step242 (PivotSteps.append 10571 mask 14 7988 z243 z244 step243 (PivotSteps.append 10571 mask 14 7974 z244 z245 step244 (PivotSteps.append 10571 mask 14 7960 z245 z246 step245 (PivotSteps.append 10571 mask 14 7946 z246 z247 step246 (PivotSteps.append 10571 mask 14 7932 z247 z248 step247 (PivotSteps.append 10571 mask 14 7918 z248 z249 step248 (PivotSteps.append 10571 mask 14 7904 z249 z250 step249 (PivotSteps.append 10571 mask 14 7890 z250 z251 step250 (PivotSteps.append 10571 mask 14 7876 z251 z252 step251 (PivotSteps.append 10571 mask 14 7862 z252 z253 step252 (PivotSteps.append 10571 mask 14 7848 z253 z254 step253 (PivotSteps.append 10571 mask 14 7834 z254 z255 step254 (PivotSteps.append 10571 mask 14 7820 z255 z256 step255 (PivotSteps.append 10571 mask 14 7806 z256 z257 step256 (PivotSteps.append 10571 mask 14 7792 z257 z258 step257 (PivotSteps.append 10571 mask 14 7778 z258 z259 step258 (PivotSteps.append 10571 mask 14 7764 z259 z260 step259 (PivotSteps.append 10571 mask 14 7750 z260 z261 step260 (PivotSteps.append 10571 mask 15 7735 z261 z262 step261 (PivotSteps.append 10571 mask 15 7720 z262 z263 step262 (PivotSteps.append 10571 mask 15 7705 z263 z264 step263 (PivotSteps.append 10571 mask 15 7690 z264 z265 step264 (PivotSteps.append 10571 mask 15 7675 z265 z266 step265 (PivotSteps.append 10571 mask 15 7660 z266 z267 step266 (PivotSteps.append 10571 mask 15 7645 z267 z268 step267 (PivotSteps.append 10571 mask 15 7630 z268 z269 step268 (PivotSteps.append 10571 mask 15 7615 z269 z270 step269 (PivotSteps.append 10571 mask 15 7600 z270 z271 step270 (PivotSteps.append 10571 mask 15 7585 z271 z272 step271 (PivotSteps.append 10571 mask 15 7570 z272 z273 step272 (PivotSteps.append 10571 mask 15 7555 z273 z274 step273 (PivotSteps.append 10571 mask 15 7540 z274 z275 step274 (PivotSteps.append 10571 mask 15 7525 z275 z276 step275 (PivotSteps.append 10571 mask 15 7510 z276 z277 step276 (PivotSteps.append 10571 mask 15 7495 z277 z278 step277 (PivotSteps.append 10571 mask 15 7480 z278 z279 step278 (PivotSteps.append 10571 mask 15 7465 z279 z280 step279 (PivotSteps.append 10571 mask 15 7450 z280 z281 step280 (PivotSteps.append 10571 mask 15 7435 z281 z282 step281 (PivotSteps.append 10571 mask 15 7420 z282 z283 step282 (PivotSteps.append 10571 mask 15 7405 z283 z284 step283 (PivotSteps.append 10571 mask 15 7390 z284 z285 step284 (PivotSteps.append 10571 mask 15 7375 z285 z286 step285 (PivotSteps.append 10571 mask 15 7360 z286 z287 step286 (PivotSteps.append 10571 mask 15 7345 z287 z288 step287 (PivotSteps.append 10571 mask 15 7330 z288 z289 step288 (PivotSteps.append 10571 mask 15 7315 z289 z290 step289 (PivotSteps.append 10571 mask 15 7300 z290 z291 step290 (PivotSteps.append 10571 mask 15 7285 z291 z292 step291 (PivotSteps.append 10571 mask 15 7270 z292 z293 step292 (PivotSteps.append 10571 mask 15 7255 z293 z294 step293 (PivotSteps.append 10571 mask 16 7239 z294 z295 step294 (PivotSteps.append 10571 mask 16 7223 z295 z296 step295 (PivotSteps.append 10571 mask 16 7207 z296 z297 step296 (PivotSteps.append 10571 mask 16 7191 z297 z298 step297 (PivotSteps.append 10571 mask 16 7175 z298 z299 step298 (PivotSteps.append 10571 mask 16 7159 z299 z300 step299 (PivotSteps.append 10571 mask 16 7143 z300 z301 step300 (PivotSteps.append 10571 mask 16 7127 z301 z302 step301 (PivotSteps.append 10571 mask 16 7111 z302 z303 step302 (PivotSteps.append 10571 mask 16 7095 z303 z304 step303 (PivotSteps.append 10571 mask 16 7079 z304 z305 step304 (PivotSteps.append 10571 mask 16 7063 z305 z306 step305 (PivotSteps.append 10571 mask 16 7047 z306 z307 step306 (PivotSteps.append 10571 mask 16 7031 z307 z308 step307 (PivotSteps.append 10571 mask 16 7015 z308 z309 step308 (PivotSteps.append 10571 mask 16 6999 z309 z310 step309 (PivotSteps.append 10571 mask 16 6983 z310 z311 step310 (PivotSteps.append 10571 mask 16 6967 z311 z312 step311 (PivotSteps.append 10571 mask 16 6951 z312 z313 step312 (PivotSteps.append 10571 mask 16 6935 z313 z314 step313 (PivotSteps.append 10571 mask 16 6919 z314 z315 step314 (PivotSteps.append 10571 mask 16 6903 z315 z316 step315 (PivotSteps.append 10571 mask 16 6887 z316 z317 step316 (PivotSteps.append 10571 mask 16 6871 z317 z318 step317 (PivotSteps.append 10571 mask 16 6855 z318 z319 step318 (PivotSteps.append 10571 mask 16 6839 z319 z320 step319 (PivotSteps.append 10571 mask 17 6822 z320 z321 step320 (PivotSteps.append 10571 mask 17 6805 z321 z322 step321 (PivotSteps.append 10571 mask 17 6788 z322 z323 step322 (PivotSteps.append 10571 mask 17 6771 z323 z324 step323 (PivotSteps.append 10571 mask 17 6754 z324 z325 step324 (PivotSteps.append 10571 mask 17 6737 z325 z326 step325 (PivotSteps.append 10571 mask 17 6720 z326 z327 step326 (PivotSteps.append 10571 mask 17 6703 z327 z328 step327 (PivotSteps.append 10571 mask 17 6686 z328 z329 step328 (PivotSteps.append 10571 mask 17 6669 z329 z330 step329 (PivotSteps.append 10571 mask 17 6652 z330 z331 step330 (PivotSteps.append 10571 mask 17 6635 z331 z332 step331 (PivotSteps.append 10571 mask 17 6618 z332 z333 step332 (PivotSteps.append 10571 mask 17 6601 z333 z334 step333 (PivotSteps.append 10571 mask 17 6584 z334 z335 step334 (PivotSteps.append 10571 mask 17 6567 z335 z336 step335 (PivotSteps.append 10571 mask 17 6550 z336 z337 step336 (PivotSteps.append 10571 mask 17 6533 z337 z338 step337 (PivotSteps.append 10571 mask 17 6516 z338 z339 step338 (PivotSteps.append 10571 mask 17 6499 z339 z340 step339 (PivotSteps.append 10571 mask 17 6482 z340 z341 step340 (PivotSteps.append 10571 mask 17 6465 z341 z342 step341 (PivotSteps.append 10571 mask 17 6448 z342 z343 step342 (PivotSteps.append 10571 mask 18 6430 z343 z344 step343 (PivotSteps.append 10571 mask 18 6412 z344 z345 step344 (PivotSteps.append 10571 mask 18 6394 z345 z346 step345 (PivotSteps.append 10571 mask 18 6376 z346 z347 step346 (PivotSteps.append 10571 mask 18 6358 z347 z348 step347 (PivotSteps.append 10571 mask 18 6340 z348 z349 step348 (PivotSteps.append 10571 mask 18 6322 z349 z350 step349 (PivotSteps.append 10571 mask 18 6304 z350 z351 step350 (PivotSteps.append 10571 mask 18 6286 z351 z352 step351 (PivotSteps.append 10571 mask 18 6268 z352 z353 step352 (PivotSteps.append 10571 mask 18 6250 z353 z354 step353 (PivotSteps.append 10571 mask 18 6232 z354 z355 step354 (PivotSteps.append 10571 mask 18 6214 z355 z356 step355 (PivotSteps.append 10571 mask 18 6196 z356 z357 step356 (PivotSteps.append 10571 mask 18 6178 z357 z358 step357 (PivotSteps.append 10571 mask 18 6160 z358 z359 step358 (PivotSteps.append 10571 mask 18 6142 z359 z360 step359 (PivotSteps.append 10571 mask 18 6124 z360 z361 step360 (PivotSteps.append 10571 mask 18 6106 z361 z362 step361 (PivotSteps.append 10571 mask 19 6087 z362 z363 step362 (PivotSteps.append 10571 mask 19 6068 z363 z364 step363 (PivotSteps.append 10571 mask 19 6049 z364 z365 step364 (PivotSteps.append 10571 mask 19 6030 z365 z366 step365 (PivotSteps.append 10571 mask 19 6011 z366 z367 step366 (PivotSteps.append 10571 mask 19 5992 z367 z368 step367 (PivotSteps.append 10571 mask 19 5973 z368 z369 step368 (PivotSteps.append 10571 mask 19 5954 z369 z370 step369 (PivotSteps.append 10571 mask 19 5935 z370 z371 step370 (PivotSteps.append 10571 mask 19 5916 z371 z372 step371 (PivotSteps.append 10571 mask 19 5897 z372 z373 step372 (PivotSteps.append 10571 mask 19 5878 z373 z374 step373 (PivotSteps.append 10571 mask 19 5859 z374 z375 step374 (PivotSteps.append 10571 mask 19 5840 z375 z376 step375 (PivotSteps.append 10571 mask 19 5821 z376 z377 step376 (PivotSteps.append 10571 mask 19 5802 z377 z378 step377 (PivotSteps.append 10571 mask 20 5782 z378 z379 step378 (PivotSteps.append 10571 mask 20 5762 z379 z380 step379 (PivotSteps.append 10571 mask 20 5742 z380 z381 step380 (PivotSteps.append 10571 mask 20 5722 z381 z382 step381 (PivotSteps.append 10571 mask 20 5702 z382 z383 step382 (PivotSteps.append 10571 mask 20 5682 z383 z384 step383 (PivotSteps.append 10571 mask 20 5662 z384 z385 step384 (PivotSteps.append 10571 mask 20 5642 z385 z386 step385 (PivotSteps.append 10571 mask 20 5622 z386 z387 step386 (PivotSteps.append 10571 mask 20 5602 z387 z388 step387 (PivotSteps.append 10571 mask 20 5582 z388 z389 step388 (PivotSteps.append 10571 mask 20 5562 z389 z390 step389 (PivotSteps.append 10571 mask 20 5542 z390 z391 step390 (PivotSteps.append 10571 mask 20 5522 z391 z392 step391 (PivotSteps.append 10571 mask 21 5501 z392 z393 step392 (PivotSteps.append 10571 mask 21 5480 z393 z394 step393 (PivotSteps.append 10571 mask 21 5459 z394 z395 step394 (PivotSteps.append 10571 mask 21 5438 z395 z396 step395 (PivotSteps.append 10571 mask 21 5417 z396 z397 step396 (PivotSteps.append 10571 mask 21 5396 z397 z398 step397 (PivotSteps.append 10571 mask 21 5375 z398 z399 step398 (PivotSteps.append 10571 mask 21 5354 z399 z400 step399 (PivotSteps.append 10571 mask 21 5333 z400 z401 step400 (PivotSteps.append 10571 mask 21 5312 z401 z402 step401 (PivotSteps.append 10571 mask 21 5291 z402 z403 step402 (PivotSteps.append 10571 mask 21 5270 z403 z404 step403 (PivotSteps.append 10571 mask 22 5248 z404 z405 step404 (PivotSteps.append 10571 mask 22 5226 z405 z406 step405 (PivotSteps.append 10571 mask 22 5204 z406 z407 step406 (PivotSteps.append 10571 mask 22 5182 z407 z408 step407 (PivotSteps.append 10571 mask 22 5160 z408 z409 step408 (PivotSteps.append 10571 mask 22 5138 z409 z410 step409 (PivotSteps.append 10571 mask 22 5116 z410 z411 step410 (PivotSteps.append 10571 mask 22 5094 z411 z412 step411 (PivotSteps.append 10571 mask 22 5072 z412 z413 step412 (PivotSteps.append 10571 mask 22 5050 z413 z414 step413 (PivotSteps.append 10571 mask 23 5027 z414 z415 step414 (PivotSteps.append 10571 mask 23 5004 z415 z416 step415 (PivotSteps.append 10571 mask 23 4981 z416 z417 step416 (PivotSteps.append 10571 mask 23 4958 z417 z418 step417 (PivotSteps.append 10571 mask 23 4935 z418 z419 step418 (PivotSteps.append 10571 mask 23 4912 z419 z420 step419 (PivotSteps.append 10571 mask 23 4889 z420 z421 step420 (PivotSteps.append 10571 mask 23 4866 z421 z422 step421 (PivotSteps.append 10571 mask 23 4843 z422 z423 step422 (PivotSteps.append 10571 mask 24 4819 z423 z424 step423 (PivotSteps.append 10571 mask 24 4795 z424 z425 step424 (PivotSteps.append 10571 mask 24 4771 z425 z426 step425 (PivotSteps.append 10571 mask 24 4747 z426 z427 step426 (PivotSteps.append 10571 mask 24 4723 z427 z428 step427 (PivotSteps.append 10571 mask 24 4699 z428 z429 step428 (PivotSteps.append 10571 mask 24 4675 z429 z430 step429 (PivotSteps.append 10571 mask 24 4651 z430 z431 step430 (PivotSteps.append 10571 mask 25 4626 z431 z432 step431 (PivotSteps.append 10571 mask 25 4601 z432 z433 step432 (PivotSteps.append 10571 mask 25 4576 z433 z434 step433 (PivotSteps.append 10571 mask 25 4551 z434 z435 step434 (PivotSteps.append 10571 mask 25 4526 z435 z436 step435 (PivotSteps.append 10571 mask 25 4501 z436 z437 step436 (PivotSteps.append 10571 mask 25 4476 z437 z438 step437 (PivotSteps.append 10571 mask 25 4451 z438 z439 step438 (PivotSteps.append 10571 mask 26 4425 z439 z440 step439 (PivotSteps.append 10571 mask 26 4399 z440 z441 step440 (PivotSteps.append 10571 mask 26 4373 z441 z442 step441 (PivotSteps.append 10571 mask 26 4347 z442 z443 step442 (PivotSteps.append 10571 mask 26 4321 z443 z444 step443 (PivotSteps.append 10571 mask 26 4295 z444 z445 step444 (PivotSteps.append 10571 mask 27 4268 z445 z446 step445 (PivotSteps.append 10571 mask 27 4241 z446 z447 step446 (PivotSteps.append 10571 mask 27 4214 z447 z448 step447 (PivotSteps.append 10571 mask 27 4187 z448 z449 step448 (PivotSteps.append 10571 mask 27 4160 z449 z450 step449 (PivotSteps.append 10571 mask 27 4133 z450 z451 step450 (PivotSteps.append 10571 mask 28 4105 z451 z452 step451 (PivotSteps.append 10571 mask 28 4077 z452 z453 step452 (PivotSteps.append 10571 mask 28 4049 z453 z454 step453 (PivotSteps.append 10571 mask 28 4021 z454 z455 step454 (PivotSteps.append 10571 mask 28 3993 z455 z456 step455 (PivotSteps.append 10571 mask 29 3964 z456 z457 step456 (PivotSteps.append 10571 mask 29 3935 z457 z458 step457 (PivotSteps.append 10571 mask 29 3906 z458 z459 step458 (PivotSteps.append 10571 mask 29 3877 z459 z460 step459 (PivotSteps.append 10571 mask 29 3848 z460 z461 step460 (PivotSteps.append 10571 mask 30 3818 z461 z462 step461 (PivotSteps.append 10571 mask 30 3788 z462 z463 step462 (PivotSteps.append 10571 mask 30 3758 z463 z464 step463 (PivotSteps.append 10571 mask 30 3728 z464 z465 step464 (PivotSteps.append 10571 mask 31 3697 z465 z466 step465 (PivotSteps.append 10571 mask 31 3666 z466 z467 step466 (PivotSteps.append 10571 mask 31 3635 z467 z468 step467 (PivotSteps.append 10571 mask 31 3604 z468 z469 step468 (PivotSteps.append 10571 mask 32 3572 z469 z470 step469 (PivotSteps.append 10571 mask 32 3540 z470 z471 step470 (PivotSteps.append 10571 mask 32 3508 z471 z472 step471 (PivotSteps.append 10571 mask 33 3475 z472 z473 step472 (PivotSteps.append 10571 mask 33 3442 z473 z474 step473 (PivotSteps.append 10571 mask 33 3409 z474 z475 step474 (PivotSteps.append 10571 mask 34 3375 z475 z476 step475 (PivotSteps.append 10571 mask 34 3341 z476 z477 step476 (PivotSteps.append 10571 mask 34 3307 z477 z478 step477 (PivotSteps.append 10571 mask 35 3272 z478 z479 step478 (PivotSteps.append 10571 mask 35 3237 z479 z480 step479 (PivotSteps.append 10571 mask 35 3202 z480 z481 step480 (PivotSteps.append 10571 mask 36 3166 z481 z482 step481 (PivotSteps.append 10571 mask 36 3130 z482 z483 step482 (PivotSteps.append 10571 mask 37 3093 z483 z484 step483 (PivotSteps.append 10571 mask 37 3056 z484 z485 step484 (PivotSteps.append 10571 mask 38 3018 z485 z486 step485 (PivotSteps.append 10571 mask 38 2980 z486 z487 step486 (PivotSteps.append 10571 mask 39 2941 z487 z488 step487 (PivotSteps.append 10571 mask 39 2902 z488 z489 step488 (PivotSteps.append 10571 mask 40 2862 z489 z490 step489 (PivotSteps.append 10571 mask 40 2822 z490 z491 step490 (PivotSteps.append 10571 mask 41 2781 z491 z492 step491 (PivotSteps.append 10571 mask 41 2740 z492 z493 step492 (PivotSteps.append 10571 mask 42 2698 z493 z494 step493 (PivotSteps.append 10571 mask 43 2655 z494 z495 step494 (PivotSteps.append 10571 mask 43 2612 z495 z496 step495 (PivotSteps.append 10571 mask 44 2568 z496 z497 step496 (PivotSteps.append 10571 mask 45 2523 z497 z498 step497 (PivotSteps.append 10571 mask 46 2477 z498 z499 step498 (PivotSteps.append 10571 mask 46 2431 z499 z500 step499 (PivotSteps.append 10571 mask 47 2384 z500 z501 step500 (PivotSteps.append 10571 mask 48 2336 z501 z502 step501 (PivotSteps.append 10571 mask 49 2287 z502 z503 step502 (PivotSteps.append 10571 mask 50 2237 z503 z504 step503 (PivotSteps.append 10571 mask 51 2186 z504 z505 step504 (PivotSteps.append 10571 mask 53 2133 z505 z506 step505 (PivotSteps.append 10571 mask 54 2079 z506 z507 step506 (PivotSteps.append 10571 mask 55 2024 z507 z508 step507 (PivotSteps.append 10571 mask 57 1967 z508 z509 step508 (PivotSteps.append 10571 mask 59 1908 z509 z510 step509 (PivotSteps.append 10571 mask 60 1848 z510 z511 step510 (PivotSteps.append 10571 mask 62 1786 z511 z512 step511 (PivotSteps.append 10571 mask 65 1721 z512 z513 step512 (PivotSteps.append 10571 mask 67 1654 z513 z514 step513 (PivotSteps.append 10571 mask 70 1584 z514 z515 step514 (PivotSteps.append 10571 mask 73 1511 z515 z516 step515 (PivotSteps.append 10571 mask 76 1435 z516 z517 step516 (PivotSteps.append 10571 mask 81 1354 z517 z518 step517 (PivotSteps.append 10571 mask 85 1269 z518 z519 step518 (PivotSteps.append 10571 mask 91 1178 z519 z520 step519 (PivotSteps.append 10571 mask 98 1080 z520 z521 step520 (PivotSteps.append 10571 mask 107 973 z521 z522 step521 (PivotSteps.append 10571 mask 119 854 z522 z523 step522 (PivotSteps.append 10571 mask 136 718 z523 z524 step523 (PivotSteps.append 10571 mask 161 557 z524 z525 step524 (PivotSteps.append 10571 mask 208 349 z525 z526 step525 (PivotSteps.append 10571 mask 333 16 z526 z527 step526 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex10571

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness10571 : BoundedSquare 11 31 :=
  LiftTwo.bounded 11 31 Ex10571.P 10869 Ex10571.ops (by decide) (by decide) Ex10571.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness10571
