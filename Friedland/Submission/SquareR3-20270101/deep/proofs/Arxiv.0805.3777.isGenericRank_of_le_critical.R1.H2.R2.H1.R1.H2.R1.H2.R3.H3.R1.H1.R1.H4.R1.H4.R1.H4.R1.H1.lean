import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
namespace Friedland.Binary.Ex12960
def P : Array Point := #[(233,38998902240,51180978438),(380,17480411538,24092754854),(986,7373788947,10456348950),(385,4441138406,17854540688),(130,7143444738,29607565664),(198,37642296086,26408728872),(722,23739504182,54665460598),(45,52199556687,4574693780),(88,38381811808,15180405191),(141,49341611981,17532679585),(254,65062453954,12562909438),(831,6891031313,48691867528),(519,814668763,5149355819),(215,12509585731,4060977348),(411,27233497168,34605313101),(658,41481684449,50622333092),(32,47763252907,56597723250),(471,22760796850,35093042957),(500,65822239831,24221894822),(465,1572147494,61398289242),(400,58608464364,48285103618),(507,15028174701,32213981538),(587,60390100487,39131264647),(197,2651112581,63214470085),(919,68216557682,64780877899),(851,55271519694,60720068564),(413,67897027981,11809477014),(92,42161281760,22442897106),(497,9328551944,26706260568),(240,65874157195,9336816998),(778,31916038414,52119544728),(21,4814449014,1891570659),(718,39515672516,63113860874),(274,31026771585,40580394634),(533,33549614352,41523065733),(418,11983862728,27003927595),(486,5931726789,63627284990),(924,39120537487,40529783406),(934,33161276364,63078252422),(389,11372708200,63296187858),(744,33154340121,48842551623),(117,49454326276,66846809896),(679,47633026092,33114303179),(265,34052764937,25205254331),(100,28191563720,58989246023),(834,24981511454,37708412564),(65,14840556234,17985031458),(396,13103628305,44092611291),(636,30274909974,34126186069),(850,4773407114,12167732436),(387,48151804330,59437899584),(111,47264403870,31253947234),(677,41234462681,67152969850),(60,3893619971,36535474981),(347,24288952284,63517517271),(241,29331469628,19378274564),(708,6562190862,16350541357),(89,68627796191,36801510742),(510,54756395340,53217467352),(926,36937587541,56413479552),(666,50763384366,45048875372),(530,15328625477,6338713776),(1021,15038953052,27020493803),(213,35751775396,137681060),(596,48894384414,25206917349),(828,45182172116,66600358696),(146,842566953,22746523338),(622,39898348128,48855618189),(66,61402925529,38773429954),(553,47587698295,12853143365),(39,61508355582,50810591752),(501,68320097633,4357130410),(719,14615267752,12145011400),(199,19895751752,40582780572),(152,34701709672,12660987507),(881,66226175939,67722233641),(593,24671266946,29384704104),(468,67889602566,45372465570),(747,59016135617,66910024439),(599,35737685240,8062354536),(903,44247487804,66025318428),(456,67994721267,2157654205),(293,53072347238,42897663097),(571,21025030124,46023677507),(366,58632244964,66008148738),(876,13354335145,25701480889),(900,23558804361,64880969354),(437,66050568319,44323177602),(139,58346999399,30503401320),(163,21125464330,12211982017),(783,18061409821,15660214362),(616,40359904610,23522775680),(979,57481582914,23950401881),(545,46896604723,25480685515),(707,62378631960,54775331971),(322,50210888124,23319642278),(951,57362663055,46139452883),(939,41558183902,2878639785),(660,23987962425,11744610612),(864,28660713594,51233813736),(1002,30906067846,62977122322),(516,37893165407,24269593550),(639,58013496689,261756675),(203,17531968062,17005128532),(317,4996968071,23664944946),(154,49384572658,23551858243),(365,20901047524,36404134359),(542,30016447788,17923444461),(292,7645313284,43548791140),(523,58517014415,52684045906),(673,20723053169,51637262478),(74,21417852612,49138216410),(958,52716849879,39890860389),(878,37904463466,20119686980),(520,18333523262,57785772365),(927,64404194731,18453148411),(559,28484967824,57565808328),(226,22525117271,32200272883),(353,65480125556,45769494074),(250,52604827625,30447428625),(13,49412374836,46806922615),(303,14851718380,23359414508),(352,56840588263,39238013463),(906,42137624626,51413783843),(990,58090488516,21939370716),(35,22314000988,41737127427),(434,53672696241,32929265631),(261,51993790175,31618403098),(386,26249235132,28230545902),(306,43311411717,35232468303),(855,52272791573,49492147605),(723,66858657116,11124340055),(427,61965963176,11948610103),(180,51733473722,58000217293),(674,12498845377,4443141971),(406,38749577673,53894101712),(120,43771056611,54396856508),(171,5431561330,14222330735),(680,30474664657,43582494876),(873,57809126426,18901216237),(27,63003802493,64200018538),(207,61341735347,16317283396),(785,6726413499,8401313695),(165,39197330540,59944102),(308,57370329289,49147752494),(887,47161824928,16445516593),(14,21758191258,22833805668),(816,3395639073,64544351152),(933,63718433297,47268214351),(390,56195157515,47316001423),(351,43539400196,39205097312),(857,24930589104,44248509133),(175,60107821343,1334015045),(583,56156591755,56024386325),(447,48235628617,22391429914),(238,38813882993,57194968666),(143,24869016256,26171251520),(420,18134767541,61136772163),(578,24670526019,3636937186),(457,25628981174,68159032886),(417,34643676309,7222152836),(428,8160949130,36577127601)]
def ops : ℕ := 0x400500080080024007000c004004000a0018011002c00c003400e004800f004c014005401a0078017005801d006001c006401b008401f0080022008c02400a3fff009402600a402700ac02a00b003000b402f00c402e00c803500d003600cc03800dc03900e803d00f003b010003e0104042010c03f011c04601100450120049013004d012c04e012804f0140051014ffff01480540154056016c0570164058017405c017805a0180066017c06201840630190065019c06801a806901bc06b01b406c01b807001c4073fffc07401c807701e407a01ec07501d807c01fc07801f407e020008102100870208085022c0860224088020c08a023008e0244092023408f0250090024c09702640950270098025809a026c09e027409ffffc0a102800a2028c0ab02900a502980a702a00a902b00ad02a80af02c40b002b80b302c80b602d00bb02d40b702e00b902e80bc02f40bf030c0c002f80c1030bfff031c0c403140c603200c903280cc03340cb03380cf03400d1034c0d403480d603540d703600da03800d9036c0dc03740de038c0e1037c0e503880e603900e803b40ea039c0ee03bc0ec03a40f203ac0f003c40f3fffc0f603dc0f503ec0f403e40fa03fc0f803f80fc03f4101040010304081040420105041c106042410f042c10c043410a043811004501120447fff04541130458117046011a046c119047411c047811f048812304901200484126049c12904a012a049412b04b412c04b813304c013104bc13504d813204dc13404e013904ec13a04f013f04f413efffc1400504142050c147051014505201490528146052c14c053c14d05381500544152054c1540554156055c158056415b056815c057415e058815f05801610593fff0594166058c16705a416a05a016b05b016d05c417005b816f05d017205cc17705e817805d417605e418505ec17e05f017d060817f06041800610189060c186062c1870628188063418c063818f064ffff0648191065019606401970660195066419a067419b067019e067c1a1068c1a006881a506a81a406981a706a41ab06a01ac06b81ad06bc1b206c01b106cffff06d01b506e01b606e81b906ec1be06f01b707141bd06fc1c007041c7070c1c607101ca072c1cd07201c907081ce07441cc074c1cf07501d507401d2075c1d607641d807681dc07741de076c1dffffc1e207801e507841e607a01e407a41ea078c1e707b41ee07ac1ef07b01f007d41f307c41f207d01f707d81fa07ec1fe07e01fd07e41fc080c2000808201fffc1ff081c20508102090818208083020a083420e084420b083c210086c212084c2160850218085c215086421c0868221087421e089021f088022508a0226089c22a088822908ac22e08b022308c022d08bffff08c823408cc23108e023708d423608fc23a08e423c08ec23d08f82410900244091c2430908245091824b0920249095024c092824f093824d0964250fffc2520944253095c2550960256096825c096c25d098425e097c26309802620994266099026809a426a099c26b09b026e09bc26d09c827309c027409c427709d427609e427809e827f09ec27d0a0827cfffc2830a0028409f82810a182890a1c2850a2c28a0a3028d0a2028f0a442900a482930a502950a382990a5c2960a6029b0a8029a0a7029d0a7829f0a842a2fffc2a30a942a40aa02a70ab02ab0a982a90ab42aa0ab82af0ac02b20ac42b40acc2b50adc2b90ad82bb0ae02ba0af42bc0b042be0afc2c00b0c2c40b082c50b242cb0b182c80b302ca0b342d00b1c2ce0b3c2d10b482d40b4ffff0b642d50b602da0b582db0b5c2dc0b742df0b802e20b842de0b8c2e50b902e60ba02e70bac2e90bb42ee0ba82ef0bc02ec0bc42f6fffc2f20bcc2f40bd42f70be42fb0be82f80bf42fe0c042fc0c003030bfc3060c083050c103070c2030b0c3030a0c2430d0c483100c383130c443140c3c3150c583180c5c31b0c6431d0c6831c0c7831ffffc3210c883200c8c3250c983270ca032a0c9032b0ca432c0cb432f0cc032e0cd03310ccc3360cc83350cec3380cdc33a0ce433d0cf033f0d0c33e0d043460d03fff0d083450d103470d283480d3034b0d2434d0d3834f0d403510d483530d543560d503570d6035a0d6435b0d7035d0d8435e0d8c35f0d883660d943600d903670da43680da836b0db836c0db436ffffc3700dc83710dd83740dd43780dcc3770de837c0df43790dfc3820dec3800df83840e043830e183870e1438a0e2438d0e3038f0e403880e2c3920e50391fffc3930e383950e603960e683970e6439b0e7439e0e803a20e7c39c0e843a30e903a50e983a70ea43ab0ea03aa0eb03ae0eb43b10ec03af0ec83b30ed83b40ed43b70ee03b90ee83bb0ef03be0ef43c0fffc3bf0f043c30f083c50f103c80f183c70f243cc0f2c3ca0f343ce0f403cf0f483d40f443d30f583d70f643d50f603db0f703dd0f683df0f843e20f8c3e0fffc3e40f943de0fa03e60fac3e70fa83e90fb03ef0fb83f00fb43f30fc43f20fd43f60fdc3f90ff03f40fe83fb0fe03fe10043ff0ff4403100040410084061020405101c409103440e102c40a103c40cfffc4101044418104c4121050416105441a105c419106c41e107c41d1070421108c42010944221090429109842710a842d10a042c10ac42f10c042e10c8437fffc43110e443310d443d10e043a10f043b110043e110444310fc4421114444113044711204461128449113c44b113444e114845a1140451114c455115845411604571170459117445e118445f1180462fffc467118c466119046a1194511144851014505131454518145851a145c51b146451c147451e148051f14885251498521149c523149052b14a852814a452c14b853114b452ffffc53214d053014d453314d853714e053914f453a150453e14fc54014f053b150c54215105451518548151c549152854b153054d154454e154c550153c5521558554155c5551564469156bfff156c558157055d158055e158855f159c5611590569158c56815ac56515b056a15b456e159857115bc57415d457215cc57915c057715d857d15e057a15f3fff15f858015ec58116105821618589161c58315fc585162c588163458e162858c164458f1640592164c5981658594165c595166459a166c59c167c59e16805a116905a5168c5a716745a2169846816a05a9fffc5b016b05aa16b45ae16c45b316ac5b216d05b616d45af16e05bb16dc5ba16e45bc16f85bd16fc5c1170c5c017205c617085c417145c917285ccfffc5c7172c5cd17385d217405d4173c5d1174c5d717685d817545db17585d917705dd17785e117805e2177c5e317905e5179c5e817985ec17a45ea17b85eb17bc5f117c05f417cc5ed17d85f517c846ffffc5f817e45fa17f05f718085fb17fc5fd18145fe1800606180c6011810607182c608182460c1828611183c60d184861518386141840616184c617186861dfffc61f18646181878620188861b187062118946241898623189c62818b462b18a462c18c462a18b863018bc63318d463418c863a18d863818e464118ec63718f464018f863f18f0642190c645191c46b19106461920649192864d1930655192c64ffffc652195064e194c650195c6591970651196065a1974656196c65e1980662197c663198466419946691998668fffc66b199c66a19b066d19b866f19c067119c867319dc67419d467619e467c19e067a19ec67d19fc6811a0068319f86821a186851a1068b1a1c6891a2068a1a3468c1a3868f1a406911a506921a5446c1a646971a5bfff1a4c69a1a6c6981a7c6a71a7069d1a8469e1a886a01a906a31a946a61aa86ab1aa46a81ac46ad1abc6b01acc6b21ad06ac1ab86b51ad86b81adc6ba1af7fff1ae46bb1af06be1afc6c01b086c31b146c11b246c41b1c6c61b306c81b346ca1b2c6ce1b3c6d21b4c6d11b646d61b406dc1b546da1b5c6d81b506db1b846dd1b886df1b786e01b8c46d1b906e7fffc6e61b946e81ba46ea1bb46eb1bb86f01bb06f21bbc6f11bd86f31bd46f41bdc6f81bf86f91be86fb1bf06fd1bfc7091c007021c1c7041c04705fffc7061c2070a1c2c7031c3470c1c387101c3c7131c447151c487141c587171c687191c6071b1c7071e1c807211c7c7221c747231c907251c987281cb07291ca872d1cac7271cb872f1cc47321ccc470fffc7301cd07351cdc7391ce073a1cd873b1cf073f1cf47411d0073e1d087431d147441d1874a1d1c7481d2474b1d3074d1d3c7511d407521d387531d50755fffc7581d587571d6875b1d7075d1d647601da075f1d787611d887641d8c7671d9876a1da47651dac76e1dc876d1db07731dbc7711dd07751dd87791dc07771de87781df077d1dec77e1e087811e0046e1e13fff1e0c7851dfc7861e1c7881e2c7891e2878d1e3c7901e3078e1e447941e487931e5c7951e6079a1e587991e6c79d1e7879f1e807a31e707a11e887a5fffc7a41e987a81e9c7a91ea87ab1eb47ae1eb07b31ebc7b11ec87b41ec07b51ee07b61edc7bc1ee87bd1ee47bb1ef87c21efc7c01f0c7c41f187ca1f047c71f247cd1f207d01f147cb1f307d11f38473fffc7d41f4c7cf1f487d51f5c7d81f587d91f687dd1f6c7dc1f787df1f807e11f887e31fa07e51f987e41fa47e71fac7ea1fb07ed1fbc7ee1fc07f11fc87f31fd3fff1fd47f61fe87f71fe07fb1fe47fd1ff08001ffc802200c7fe20048042014806202480a202080d201c80b203080e204880f20608102044814204c8152068817205881b208c82120788192070475208881dfffc81f20948202090829209c82a209882820ac82e20b482c20c483020bc83420c883520e883320e483d20d883b20dc83c20e084120f8840210c84220fc8442127fff211c8482114846212884b213884f2134850213085321488512158857215085a2154858216485b217485f217886421948662170863218486021a4862219c86821ac86d21b086a21bc471fffc86e21c087621c487321c887721d487921e087421e887c21ec87d21f887f22008862208881221c885220c889221088b222088a223888c2234890223c891fffc892224c89422588972254898226489a227089b228489d22788a0227c8a322888a522a08a722908aa22988ab22b08ad22c08af22a48b322c48ae22d88b422c88b722f88b922d48bc22e08ba230c476fffc8bd23008bf22ec8c223048c423148c623208c7232c8c923288cd23388cf23308d123408d2234c8d823548d923508da23588de237c8e2236c8dc23748e0fffc8e3235c8e123948e423988e8239c8e923a88ec23ac8ee23b48ef23c48f023c88f423d88f323dc8f523e88f923e08fd24048fe23f08fb23fc9002408905240c9042418907242490c242090e2440477242c90f242bfff244490d244891324509172460915245891c2468919246c91d247c91e2480922248c9212490926249492a249c92824b092b24c893124b492924c092ffffc93324d092e24d493824dc93a24ec93924d893c24f4941250093e24fc94725209422534949252894b251494c253c94e25409512548953255495725509562560959256895b257495e2570472fffc961257c9602588963259096525a8967259896825b096d25c496e25a4a2025c8973288c9762884a242888a252898a2728a0a2a28a496f28aca2e28b4a2ffffca3228b0a3028c4a3328d4a3428d8a3928e8a3828eca3c28dca3e28f4a3f2904a402908a44290ca482914a49291ca46292ca532930a4a2938a4f2934a522940a512958a542954a59295ca5b25c04792968a5cfffca602974a582978a612988a642994a67297ca6629a0a6a29a4a6329b0a6b29b4a6e29bca7029c4a7429c8a7329d4a7629e0a7929dca7a29f0a7dfffca7b2a00a8229fca7e2a04a842a0ca862a24a852a28a872a20a8b2a34a8f2a38a8c2a50a902a4ca952a48a962a5ca912a60a9b2a68a992a78a9f2a80a9c2a84a9d2a8caa22a90aa52aa0aa625e047a11e0aa7fffcaa92aa8aab2ab0ab02ac4aae2ab4aaf2accab42aecab22ad8ab52ae4aba2af8ab72ae0abc2af4abf2b00ac12b08ac32b14ac42b18ac72b20ac9fffc4832b2caca2b34acc2b38acf2b44ad32b48ad42b58ad52b40ad82b64ad72b78ada2b7cadb2b70ae32b74ae62b80ae12b88ae42ba0ae92b94aeb2b9caec2ba8aee2bb4af12bbcaf02bc8af625e4482fffcaf52bd0af32bdcaf92becafa2be0afc2c00aff2bf8afd2c04b032c14b022c10b072c18b092c20b0b2c28b102c30b122c4cb0d2c44b0f2c38b142c58b19fffcb1c2c54b1b2c5cb1a2c60b1d2c78b1f2c80b212c88b232c90b262c94b2a2c9cb282ca4b2d2cacb2e2cbcb2c2cc0b322cd0b312cccb362cd4b382ce4b372cecb3a2cf0b3f2cf8b3d2d00b4125d4474fffcb432d08b452d10b4b2d34b472d38b462d24b482d3cb512d28b4c2d40b532d48b552d5cb5d2d50b562d60b592d68b5b2d78b5f2d70b612d88b602d90b63fffcb652d98b672da4b6a2dacb682db0b6d2dbcb702db8b712dc8b732ddcb752dd0b762de0b7a2decb812df0b7d2df8b792dfcb802e0cb822e10b872e14b862e30b882e2cb892e28b8e2e3cb9025e848011effff25d0b8d2e44b932e48b942e54b972e58ba02e68b982e7cb9b2e64b9c2e78b9d2e88ba12e90ba72e8cba52ea0ba62ea4baa2ebcbae2eacbad2eb0bb4121bfff2ec49772ec0bb22eccbb72ee0bb62ef0bb52ee4bbe2eecbba2ef4bbf2f08bc12f30bc02f14bc42f0cbc72f20bc62f24bca2f34bce2f3cbd02f2cbd12f4cbd22f50bd72f54bd82f68bd625ec4842f67fff2f7cbde2f70bdb2f84bdd2f88be32f80be52f98be72f90be82facbe92fa8bee2fb4bec2fbcbf42fc4bf02fc8bf52fccbf62fe4bf72fe0bfb2ff4c04fffcbfc2ff8bff3000bfa301cc023014c083004c033018c0c3024c0a302cc0d3044c163040c0e304cc0f3050c123054c173064c183068c1b3074c1e3084c1f3070c233080c223094c263090c2825f048130b7fff30a8c2c309cc2b30b8c2f30c4c3230a4c3030ccc3630d4c3430dcc3930e0c3c30ecc3a30f8c3f30f4c423104c433110c463100c473114c4a3120c49fffcc4b3130c51313cc4e314cc503148c4d3150c553160c573158c593170c5b3168c5d3180c5f3178c623184c633194c663190c6731a0c6a31acc6c31c8c6e31a4c6d31bcc7131ccc7031d0c7525f8485fffc97d31d8c7731e0c7931f0c7a31ecc8031f8c7d3208c7f3204c863214c84321cc833220c8b3230c893240c8e3234c8a323cc913248c943254c98324cc9725fffff3258c9a3278c99326cc9c3274c9f3280ca13294ca3329cca23298ca932acca83290caa32b0cad32bccb032c4cb332b8cb432d4cb632dccb232e4cb832eccba32f0cbf3308cbe32f4cc02600487330ffff3304cc43314cc63320cca3324cce3330cc7332cccd3344cd0334ccd73358cd2333ccd43354cd83374cd9336ccde3370cda3380ce4337cce13394ce2fffcce7338cce633a0ceb33a4cee33a8cf033c4ced33b0cf233cccef33d0cf533d8cf933dccfa33eccfe33e0cfc33fcd0433f4d013400d02340cd083424d053418d073428d0d342cd0f3440d182604488fffcd0c3458d0e3444d12344cd143454d173468d193470d1b3484d1d3480d243478d263488d28349cd23347cd2b34a4d2a3494d2c34b4d2f34b8d3034c4d32fffcd3534ccd3434dcd3634e0d3934e8d3b34f0d3d34fcd413500d3e3514d423518d433510d473524d4c3520d4b3528d4d353cd4e3544d503548d55355cd533550d563564d5c3574d5b3568d58261048afffcd5e1224d603584d5f3588d65358cd6635b4d6435a8d6935a0d6c359cd6b35b8d7035bcd7235d4d7335c4d7635dcd7835e4d7a35d0d7b35f0d7d35f8d7ffffcd8b1230d833608d803604d863610d85361cd883628d8c3634d8e363cd893648d903644d933658d953650d973660d9c3668d9b3678da03688d993674da13694da33690d9f36a4da6369cda8262448d36b3fff36a8dad36b8dab36c4daf36c0db336d8db236dcdb436e0db536e4dba36f0dc036ecdbd36f8dbf371cdc13708dc33720dc43718dc9372cdca3714dd03734dcffffcdd23730dd13738dd4374cdd53758dd73760dd9376cdda3770ddd377cdde3780de23784de337a8de43794de73798de837a4dee37acdf137b0def37c0ded37ccdf637c8df537d0df8261c48bfffcdf737f4df937f0dfa37f8dfb380cdff3800e023804e043814e0a3818e073820e0b3830e093834e103844e0f3838e12384ce14385ce163854e183864e1efffce1b3868e1f3874e213880e1c3888e233898e24389ce2b3894e2c38a0e2938b4e2e38bce2a38cce3138d0e3238d8e3838c0e3538ece3738e8e3c38e4e3e38f4e403904e433910e3f3908e45260848f391bfff3920e49391ce4a392ce4c3934e4e393ce50394ce593948e553960e5a3970e5d3978e5b397ce623990e61398ce6839a4e60399ce713998e6539ace6afffce6c39b4e6e39bce7039d0e7239f4e7e39d4e7339dce7639fce7839f0e803a04e823a10e833a18e893a14e883a2ce8a3a30e873a3ce8e3a44e903a54f303cc8f313a64f373cccf3a3cd0e8d260c491fffcf383cd4f393cf8f3b3cf0f3d3cd8f3f3d04f433d00f443d20f453d08f4d3d18f4b3d30f493d1cf4e3d3cf503d48f553d28f513d4cf543d58f573d60f5bfffcf5a3d78f5c3d74f5f3d8cf593d80f613d98f643da8f653d88f683da4f673dacf6c3dbcf6d3db8f703dd4f713dccf723de0f763ddcf793dd0f7a3decf7c3e04f7e3df4f833e14f823dfce9626144903e03fff3e10f863e1cf893e28f883e2cf8d3e30f933e40f913e38f8f3e48f953e50f963e60f973e64f9a3e74f9b3e70f9e3e7cfa03e90fa13e98fa53e88fa33e9ffff3ea0fa93eb0fab3eb4faf3eb8faa3ec4fb03ed4fb23eccfb43ee0fb93edcfb63ef0fba3f0cfbe3eecfbf3ef4fc03f10fc23f14fc13f18fca3f1cfc93f20fcb3f34fcc3f4cfd03f3ce92261848efffcfce3a4cfd13f48fd53f50fd63f60fdb3f64fda3f70fd73f74fdf3f80fe13f8cfe23f94fe63f9cfde3fa0fe43fa4fed3fa8ff03facff13fc8fec3fd0fef3a5ffff3fccff83fb8ff53fd8ff73ff0ff93fe8ffb3ffcffd4000ffe400500a400900340150044019009401d00e402100b404100d404500c4049013403d01440590154065018405d01a406ce9826284951253fff407101d407901f409102240a898b4081021408d025409902740a102940b502e40ad02c40bd03040d103240c503940d503740d903840e903b40cd03cfffc49640f499140f903f410104241050444121047410d0454119049413104a412d051413504e414104f4149053415d0544159058416d055416505c416905d417d060418505e419d0624194e9a2640498fffd06341a099241ad066419106941a906c41b506f41b907241c507041cd07441dd07541d907b41e1079420507a420107d41f107e41fd082420d08542190842637fff422108a421d089423d08b424108d4239093423109842450964249094425509a425d099426d09d427909c42810a1428d09f42950a642890a842910a942ad0ac429d0b042a90ad42bce9c264c49342bbfff42c899442e10b442d50b142d90b342f10ba42ed0b942dd0bd42f90bf43010c143090c343110c543190c743210cb43290cd43310d043390c9433d0d2fffd0d426550d143550d3435d0d843590d943710da436d0dd437d0de43810e143890e6438d0e443950e743a50ea43ad0e843b10ed43c10ef43cd0f143c90f443d90ee43e50f543dd0f843e8e9b26584a4fffd0fb43f50fe43f10ff440110144091034411106441d10544211094429110443110b444510d44391124451116443d113445d1184455119446911c447511ffffd11b4479122448d1204485125449112744a112644a912c44a512b44b512e44bd13344c113644c913944c513544e913b44dd13444f113f44f514144e114345011444521142451913e4514ea5265c492fffd14d4529149452d151453114e451d153453d15045511524555157455915a456515b457d15d4571160456116145791634589164459516645a916745a116945b3fff45ad16d45c516f45d516e45c117245e117345e517445d917745e917b45f517f45f918045f1181460d1824619184461d185462118d462918b463118946391904645194463d1934658ea026644a6fffce9d3a89192465d19a46551984675199467919c466d19f46851a546891a646811a846911a3469d1a946a91ab46b11ad46b91af46c11b246cd1b146d11b63a87fff3aa51b546dd1b846f51b946e91be47051bb46fd1bc47011c547091c4471d1c847191c3472d1ca47311cd47251cf47551ce47411d2474d1d747511d147651d847691d647711db4778ea726744a8fffd1dd477d1e047851e2478d1e547a11e447a51e6479d1ee47b11ea47ad1ed47cd1ef47c51f447c91f547d91f747c11fa47ed1f847e51fd48051fc47f9203fffd20747fd20548092094801208482920c481120e482d20d4845206484920f484d2104851215485d2164879219486121a486d2214875223488121c489522248a5224487d226489d22848b4ea326604a5fffd22a125d22b48b123148b922f48cd23048d523748c923648d123b48e123948f123a490523e490d23f490124248f524449152464921249492d247493124a12a524e4937fff493d252494525449412534959255496125a4965257497125b497d25d498925e4981261498d26649a526449a126a499526749b126e49ad26d49bd27049c527449cd27249d4ea4266c49949dbfff49f127949e127749f928249f527a49fd2804a0527b4a0d2864a112874a2d2854a212894a2928c4a392904a452984a352934a3d2924a592944a692954a6ffff4a652974a8929c4a7529f4a792a64a852a04a8d2a54a9d2a84aa92a94aad2ac4a912ad4ab92af4ac52b04ac92b54acd2b44add2b94ad92b84ae92bd4aed2bc4af92c14b112c04afceaa26784a7fffc99f4b092c34b152c64b1d2c84b252cd4b292cb4b312ce4b3d2d04b492d34b452d44b552d64b612da4b6d2d74b712dd4b792d94b812df4b8d2e24b952e62673fff4b852e94bb12e44b9d2ea4bc12eb4bb92ef4ba12f14bb52f44bcd2f64bc92f74bd52fa4be52f84bed2fe4bf12fd4c013014c0d2ff4c093054c1130b4c193084c1d3094c3530c4c28ea826684ad4c3bfff268530f4c413124c453134c5931e4c553144c5d3184c7531c4c6531b4c693204c7d3224c853254c8d3244c9d3264ca132a4ca532e4cb532f4cc132cfffd32b26813314ccd3344cd53324cd93374ce133c4ce933b4cf533e4cfd3404d053394d0d3444d1d3424d153464d213494d2d34e4d2934d4d5134f4d413534d453524d313574d553564d60eac268c4ab4d67fff4d8935b4d8d35a4d7535f4d8135c4da13674da536b4da936d4db936c4dc536f4dc93704dd13754dd93734de537c4de93774df93784dfd37b4df53804e053824e13fff4e0d3884e153904e1938c4e3538a4e3d38e4e453934e593924e5d3984e553944e71441510939a511d440510d4455125446511144a512144b513144e513545051454524e6cea6269c49a4e6539dfffd3a2514d4545155458513d459515d45b515945a51754645171460518d45f518546251a146e519546a519946751a546c51ad46f51c146d51c54724e7ffff51d54734e814764d7947451dd47b51f547851e547a51f147e51fd4845201481521548652214875225483522948c522d48d5239491524148f524d4925255494525d496526149a4e78eab26884aa52789b4526549c526d49f52754a0fffd4a152894a552914a352a54a752a14ab52b54ac52a94b052b94af52c94b152d54b452cd4b852d94b752e54ba52ed4bcfffc9b653014bd52f94bf530d4c153214c2531d4c4532d4c653314c553254cd534d4ce535d4cf53414d453554d153614d253594d953694db53794df53714e153754e753814e2538d4e64e84ead26944ae53a7fff53909b953a14ea53ad4ec53954ed53c14f553bd4f453c54f253d94f353e94fb53e14f954094f753f14fd53f94ff54055005415507540d5065411508fffd509542d50a543150d250d5115439515543d51454415185459513545d519546951b547551c5479525547d52054915235485526549d52a548952b54a552854b552c54b952f54c95354e8ceae26dc4acfffd53054cd53154e553454f553854dd53a54f953b54f154054fd541550954355115455519547552154c553d54a552d54d5541551552554e555955255515535557fff5561557557d559557155e557555b5585560558d5625591566559556b559d56855a556c55a956d55b957155c157355bd57555d157955c957a55d957755e157c55ed57f55f55804e94eaf26e04affffd3a4560d585561d5865611589560558a5609588562d58d563958c5641591564958f5651593565559a5659597566559b566159c567559e56815a1567d5a5568ffff4e995a656a55a756a15a456a95b056b15ae56ad5b256d95ad56c55b356d55b456bd5b756e55ba56ed5c056fd5be56f15bd56e15c157095c3571d5c457295c557355c857255cb4e9ceb026984b13acd5d1fffd3b057315cf57395d2574d5d457555d057615db57595d9578d5d757695dd57715de577d5e057855e657915ed57a15e2579d5e557ad5ee57a55ef3ac7fff4ea95f057b15f157c95f657cd5f557d15f757e15fc57e95f957f55fb57f960057fd6015821603580960558196075829604582d609583160d583d6105845612584d61458556164ec4eb826e84b04ecd61b585d618fffd61a58716195875620588961e587d6215895623589162658a162758a562a58b162b58b563158bd63358b963058d163858d563958e963cfffd3b258d963b58dd63d58f9642590563f590d64059216455919644591d649592964c5941651592d64d594964f595164e594d655595d659596965b597165859796635975660597d6614ed0eb226904b4fffd664599566259a166b599d66659a966e59a566c59b566f59c567259c167359d167559dd67659e167c59ed67f59f968159e56805a0d68459f56865a21689fffd6875a156825a3d68a5a356905a2d68c5a456925a396935a516975a556965a616995a7169b5a6969d5a8169f5a856a25a9d6a35a916a95a956a65aa96ab5ab56a85ab16ae5abd6b24ea4eb426ec4b85ac3fff5acd6b45ad56b95add6b85ad96ba5ac56be5b056bd5aed6bc5afd6c35b016c45b156c65b216cd5b1d6ca5b256cb5b456cc5b496d85b396d05b3d6d3fffd6d45b596da5b556d75b6d6dc5b656dd5b7d6e15b916de5b816eb5b896e55b8d6e75ba16e95bb16ea5bb96f05bc56ef5bb56f35bdd6f55bd16f25bd96fa5be56f85bed6ff5bf16fd4ed4eb526d44b2fffd7003b1d3b64ee17045bf97025c057055c0d7065c1d7085c2570c5c2d70d5c3970f5c457105c617125c4d7165c5171a5c6d7195c7171e5c557205c5d71ffffd3ba4ee4eb75c757215c8d7225c917255c9d7295c997285ca97305cb172b5cb572f5cc57335cc97345cd97355ce57385cf173a5cdd73e5ced73d5cfd7445d057405d0d7425d157464ef0eb926f04b75d23fff4edd74a5d1d74d5d2d7495d3174e5d3d7535d517505d457555d597585d5d7595d6975b5d7575f5d7975c5d857605d8d7665d897655d9176b5da5767fffd76c5da13bd5da97705db576e5dc57735dc976f5dd57745de17775de577a5ded77c5df577f5df97815e017835e097845e157865e217875e2578d5e2d7915e3978a5e4178c5e497934eecec426f44b55e3ffff4ef97955e517995e597975e6179b5e7979d5e7d79c5e817a15e8d7a25e997a45e957a75ea17ac5ea57ab5ec17aa5eb57af5eb97b25ec57b35ed57b6fffd7b45ee13bf5ee97b75efd7bc5f017b95eed7bd5f0d7c25f1d7c15f217c45f157cb5f197ce5f297cd5f417c95f5d7d15f3d7cc5f4d7d65f697d45f617d25f557df5f657dc5f6d7dd4f04ec526f84b9395ffff5f797e35f857e45fa57e65f817eb5fa97e85fb17ed5fbd7ee5fc17f15fcd7f75fc97f55fd17f85fd97fb5fe97f95ff57fe5ff18015ffd8006009803fffd80a601180560218073945809602d80d603d80e603181060458126059818604d815605d814606581c606981b607581e608181f608d8216091822609582660ad82860a582e60bd82d4f10ec627004b33b21831fffd82c60c183960c983360e983b60d983560d183760e183c60f583e60fd840610d84461099516125950611995265559546559959656d95365619576577fff3b2595e657195a657d960658596365919666589967659596a65a596865ad97465b196d65d596f65dd97665e996e65f997965ed97f65f197865f59816601982661598366118454f54ecb27084ba661d98cfffd986662598a6621998663598e662d98f664199166659936669992666d99d667999c667d9a366859a266819a566919a666a19a9669d9ab66b99aa66b7fff66bd9ac66c59b066c99b466cd9b566dd9b666f99bc66f59bf67019c367099c4671d9c567059c867259c667299cb67319cd67399d3673d9d067459d267559d467599e067618414f58eca26fc4b6675ffff3b393d461219da67859d9678d9e461559db67959e667a19e267a59ec67a99e767b99eb67b59f067bd9f267cd9f167d59f467dd9fb67e59f867d99fcfffcecc61293c067e99ff611d9fd67f9a046815a076825a0a6819a0b6835a086839a106831a18683da116865a136849a166855a176851a1b6869a1c6875a1e688da1f6885a2068898564f60ecd27044bbfffd85868a1a2a68b1a2968ada2f68c1a2e68c9a2d68d9a3168d1a3368d5a3768e5a3868e9a3b68f1a4068f5a3f6915a3e6905a47690da426911a466935a52fffda4e612da506945a4f694da4c6951a556959a57696da5a6961a596979a5c697da606989a5d6985a636991a6569a1a676999a6b69c1a6a69a5a7169d1a7269cda7569e1a7669ed8574f64ecf270c4c9fffd859616da7769e49c469f1a7a6151a7f69f5a7e6a01a836a05a846a19a826a15a8a6a1da886a25a8b6a35a8f6a31a946a55a8e6a59a986a5da9b6a71a99271bfff616985c6175a9d6a69a9e6a7daa06a85aa36a89aa46aa1aaa6a9daa56aa5aa66aadaad6ab9aac6ac1ab26ac5ab36ae1aaf6ae5abb6ae9abd6af1ac16af9abf6b11ac06b1585e4f68ed127604c86187fff6b09ac66b0dac86b1daca6b25acc6b41ad16b2dace6b35acf6b49ad36b51ad66b55adc6b7dad76b79ae06b75ae36b85ae46b89ae66b9dae56ba1aea617daebfffdae96bb5af36bd1aee6bb1af06bc5af26bd9aef6bddb006bedaf86bd5afa6c05af96c09b046c0db056c1db066c21b0f6c25b0a6c41b0c6c2db0d6c45b126c4db146c398634f5ced327144bcfffd8626c55b176c59b186c65b1a6c71b1d6c95b1f6c6db246c99b276cadb296ca1b1e6ca9b2c6cb9b306cbdb2d6cd5b316cc9b346ccdb366ce9b376cedb39fffd8606cf5b3c6cf9b386cfdb416d0db406d21b496d29b426d2db4e6d31b4d6d3db506d45b556d49b536d61b546d5db5c6d59b5a6d79b596d75b5b6d89b5f6d81b616d99b656d8d8644f6ced027644cbfffdb646199b6f6db1b6d6d9db706dd1b726db9b716dd5b736de5b7b6dd9b786dddb7c6e05b7a6df5b846df9b7f6e45b806e0db856e09b866e1db906e29b886197fff6e25b8b6e49b946e55b9a6e59b936e5db986e6db996e75b9c6e7db9e6e81ba16e8dba56e91ba66e89ba76ea5bac6ea9bab6ed1bae6ea1bad6ed5bb66eddbaf6ee5bbc6ee186b4f78ed227744cafffdbbb6ee9bbd6ef9bbf6f01bc16f15bc26f11bc36f19bc76f21bc96f2dbd06f31bcd6f39bd36f3dbca6f45bd26f6dbdc6f69bdd6f61bd96f79bdf6f81be2fffdbe16f91be66f95beb6f8dbe76fb9bea6fa1bed6fb1be96fc9bf16fbdbf46fc1bf36fd5bf66ff1bfe6fddbff7009c017001bfd7011c07700dc057019c097031c0d7021c0a70398694f88ed627204ce613186761a1c0ffffdc107045c12702dc137059c177051c187055c1a7065c1b7081c227095c237099c217091c29709dc2870a9c2c70adc2e70bdc3270c1c2dfffd86e70c5c3470cd86f70d984f70d5c3770e9c3870edc3970f1c3d70f9c45711dc447119c3f7121c4a7131c4b7139c49713dc517135c50714dc547175c527155c567161c57716d86d4f70ed527684ccfffd87861e5c5c716587a7179c5a7181c62718dc5f71a1c6171a5c6b71a9c6c71b9c6f71b5c7271c5c7071ddc7471d9c7371e5c7a71d5c7871edc7e71f1c8cfffd87d61f187b7209c7f7201c8e7241c91723dc8d7249c94724dc957259c9a725dc99726dc987271c9d7279ca07289ca3727dca472a1ca572c5cb37299cb272d1ca77991e6072d587e4f74ed7276c4cd62009c93b53fff72e1cb97989e677985e637995e6679a5e6879a9e6b79b1e6e79bde7179b5e7079c9e7379d1e7679e1e7a79ede8479d5e7979dde887a1de85fffcee9271dcbb6209cb07a29e867a25e8b7a31e8f7a49e8e7a5de8d7a4de917a55e997a59ea97a41e947a61e9b7a69e9c7a75e9e7aa1e9f7aadeaa7ab1eae7ab5eb17abdeb472d98814f7cee827704cffffc9e172f1cb772f9eb672e9eb27acdeb57addeb07ae1eb97af9ebc7b09eba7afdebb7b01ebd7b35ec17b3decc7b41ec37b39ed27b45ed57b59ed37b51ed7fffc9de7351cbf7301cbd7b69ed87b6ded97b75edc7b79ee07b7dee17b95ee37b91ee27b99ef07b9def17bcdef27bd1ef87bd5ef97bddef67be9eff7bedefc7bf5f067c05f0373598834f80eeb27804d2fffceea277dcc17361cd57365f00735df027379efe7c21f047c15f077c25f0a7c59f0b7c5df187c51f157c69f197c6df1c7c75f207c79f1f7c89f217c8df24fffc9e47369cc47374e79736dcdc7389f257c99f287c9df2d7cadf297cb9f2a7cbdf2c7cedf387ce5f3a7cf9f3f7cf5f3c7d01f437d05f457d09f447d19f477d29f4c7d25f4e738d8844fe8eee27984d06217fff3bb5ce07d49ce47d21f4b7d41f4f7d4df517d35f5c7d7df627d79f617d81f657d75f637da1f647d99f677da9f6b7db1f6d7db9f697dc5f6f7dcdf723bb3fff7399f7661fdce17dc1f777dd5f747e01f817e0df827e1df847e19f897e31f887e15f8b7e39f907e35f917e29f8f7e4df987e55f927e51f997e5df967e99f9a7e6dfa4737d8874fe4eef27944d1fffdce573a5cea7e95fa87ea5fa77ea9fad7eb1fae7ec1fab7ed5fb37ec9fb47ec5faf7ed9fb77ee1fb97efdfbb7ee9fc87ef1fbe7ef5fca7f25fcb7f31fd2fffdce773a1ced7f3dfcd7f41fce7f45fd57f51fd37f61fd77f59fd97f69fdb7f75fdc7f79fdf7f81fe17f8dfe27fb1fee7fb5ff37fc1ff1b6d2d90b645fefb649ff47fd5ff273b98884fe0ef0278c4d37fd93fbfffd88c7fe5ff77fe1ffd7fe9ffc6219fff7fedffe8002001800a004800e005801a010801e01180560128052013805a01a8072017806e0188066021fffe01f622d889807601e4d96022808e0208096028809a024809e02980ae02a80d203580da03780ea03880e603b80f203e80f603f8102041810e0428dd2372b6520448dc204573e988a5004f0c27884d4fffc4d572a49e96249cc273e60476235cfb811a049813a048812e04a813e04d8132058816605c816a05d817a3778dc63738dd63768de23988de637a8e5a394137bfff6239cc32631cfc817e0626241cfd7286060816e061818e064819606781a206981ae06a819a06e81b23958e6a37e8e6e3978e7239e8e663a28e7637bb6560738eea06d73e189c4ff0ef227a04d812fdcfffffd3e1623e07081c607281f207e81f608181fe080820a0848216086820e08782220898ee637d8e7ed968ee23bb8ef6db5b6dadb88efadbab66adbe135989efffd3c5740608a822e08c8e0237c823a3818dfe3838e1a38a8e0a3848e163a08e1e3a18e923bf8f7a3a38ef23dc8f02dd8b76adfdb7fadddb6eed97b7723a58f8208d740189d4f8ced927284be4ea047d3a53fff4eadcc7613606f731608f8242091825a0928e9a3a782560938f0a3ae8ea63aa8ea23c38eae3c18f163c78f123c68f263ca8f223cd8f3a3cbfffdc843b6d3e411f1d024d85895825209782820a1828a3cf828e0a882963dd8f8e3cc8f923e98f4a3df8f963e18faa3e28f9a3e78fae3e88fba3ec8fbe3f18fb63f08fce0a4740d89f4ff4ef327b04d7fffcef163993e9721dc867215cca720dcc87205ccb7325cc671f5cce7335ceb73bdcf173b1cf073f9cf27415d06741dd097411d0c742dd087435d0e743dd0afffcef54f99d126285d137471d1f7481d1573cdccf72a9c897195c417075bf96f55bb16e35b696d15b216bf5ad96ad5a9169b5a496895a0167759b96655971b77a4008fda0ae74518a24ffcf12279c4f274860a6fffdd24829dd1d82a60aa90064038fca405902240b900a404903a409901e406902a40c903e410904add99036411b78addfb7f2e02905ae20b802e03fffdd1e748a0ab82b20af748e41382b64269092414905641a905e425909e42a90a242990ae42e90ce42d90c242fb88a42c90cae24b922e21b806de0b6f2d98b89e43590c60b074a18a04ff8ef427ac4edfffc9fc62958a363a1d257499d2782c60b282d20b582ce0b682de0c582e20ba831e0c482e60bb831a0c883260ca83320cf83460ce83360cb83420d283620d6fffd8e4273986a62920d374b5d2974b20d483720d5835e0d9836e0da83760de837e0bd8266075814602d8025fe57f05f9d7de5f557cc5f0d7ba5ec57a85e7db89643490da0e974a98e5500cef727b84eefffd8a675060e883b5d4090de0ea90e243a90e643b90fa448912644c912a44f91424529136459912e453913ae269152e04b912e45b6e6e499156e46b9aae4afffd8ea72b60eb83b9d3083be451916245b915e45c916a45e917645691b646c917e47491ba46f91c247191ca475b9b2e4b91cee68b91ee23b7feddbb6ded93b9a647691de0f075098e95000ef927f44ec83b3fff61cd86c83ca0f183ce0f783da47883f20f591ea47d91e648191fe48691f247e920247b924e482920e490924a4919252495925a49a9272497927e49863ae0fa83e58a884060f4fffe0fb83fa0f8926e0fd926649d927a4a092924a1928a4a692964aa928e4b4929e4b692d64a8921246090f24188fd23d08eb2388b9b64b792e2103750d8704d98e562518436fffc9fe73320ff840a4b984024bb92ea4bd92f24be930a4bf93024c5930e4c493064c6931e4d993224d8936ae2a932ee28ba32e6eb9aee72ba36e6fba3eeb0fffdd2b84389aa843e4dc84424df93764db93824e293864e593924de938e4e7939a4e893a64eba2024ea93b2882baceeb1ba42e70b932e29b816de1b6f6d99bada88193b610c75118e75018f0d27fc4ef63c7fff751610d844a11193f64fc93fa4ff93be5019402502941650694125039426508942e50ca20e50e941ee06b93ae8eba4ee91bad2e95baeaeb2badeeb9fffd8ed751a113845250f845e50a944250d944e521948e5209492525948a52794a252694a652ba21a884bad6885bb52ebbba4ae73b936e2bb81ede3b6fed9bbae288794aa115751d8f05070f1028004f063b18a97445d2f2809d2e74c6116fffe462846e4f094c64f294b652c94be52e94c253294d653394d253694de54795125459522546952654a953254d952e54ffffdd492731d4a629dd34953a118609dd4d954211c954e551954a554955a5579562559956e555956a53a944a4ee932a4ab921e46390fe41b8fde3d38ebe38bbb5a8a5957e11e75218ee5078f0e280c4f18467fff752e11a957211d847e56895a656a95ae56c95b656e95c257195be8a6a2928a8a222573a29e8aeb93ee96bb56ed8bb5eed9bb6eedfbbe2efbbbe6efa84c2121fffdd4e84d257284c657595de57495da57895ee57a95e657ca22657ea2ae8c9a2b28a9a32a8cbbc82efebb72ebcba52e71b942e2cb822de4b702d9cbc128cd95fe13375458ef4faced827344bd3b721359637fff84c98f2963258e964e590964a58f965659796625949646596967e8cca3228cea33ee74bbf2edebb6aefdbc72eddbc76f00bc7ef1ebbfef4184e8ef6fffe59d84de59a61c659996725a0966e59e968e5a296c65b096ca8aa96da8d1a35a8eda22af22bc8ef01bb82ebdba5ee75b946e2db826de5b706d9dbc968d096ce13675318f34f94eda273c4c0fffdd52754d3e784e613b84e213d96d25b596e25ba96f25b996de5bba2b65bfa3c28d2a3b28eebb86e98bc86f24bc0ef46bc9ef42bd02f43bd12f48bd16f88fffe13c4faa13e74ca140754213f96fa5c297025bd970e8af97125d5a22e8ef97528f1a34ef8ca44ef47bca6f06bb8aebeba6ae76b94ae2eb82ade6b70ad9ebe26958975a14175518f45074f1128044f3fffc9a84f09d64971a144975e5c1976e5d9976291097825da9776911a4528f3a456916a44af28ba66f4cbc16f02bc9af49bdaef6abd2af68bd9ef66bd96f64fffd40797709ad759e5df85565e1977a5e2a2365e5978e5e4a3568f2a46e917bfde918a2c6f8aa466f4ebcb2f08bb92ec0ba72e78b952e30b832de8b712da0bda691e97e6143753d90c507cf1328184f4fffcf184eb140262b1d5785621427556145855a154856a157979a4c985664cc933e4ce97e2934a46a5fca4de936a4e291da4ee93aa506939a4fe93ca4d6942fffdd693b753c74fa1d65624e146857a15b857215f85765fa858a161979e5fb97f65ff97fa600a2ce93ea23e91fa50e8d7a57695aa4f6921a3de8d9a2d688ebdb297d980a16575b19095080f0f28104f6fffcefe136590875a1d668415d6a849e1268496124848e12284a61208522160851e163852e164859a169859e16b85e616c85ea17885ee17c85f617e85fe183fffc4dc63d4ef8755a18175add6d86021848676182867a18585aa14984a210483820bc8262074814202c8021fe47f01f9c7de1f547cc1f0c7ba1ec47a81e7cbd2e95f98161a475b990a5084f1528144f54f21d73fffd8ab868619c97aa19f97a2601980e5eba572959a582606a56e962a586f6da596f2abd36f6ebdbef71be46f90be3ef8bbe36f8ebe4af93beb6f94509190b75bffff868a604868e1a6a2c260b981e60c98228d4a23291ca50295ebeb2966a58ef97bdc2f4fbcaef07bb8eebfba6ee77b94ee2fb82ede7b70ed9fbe5a97e98721a075c98aa4f2cebb26a449b62b7fff136dd355011d33745e186945e5168696514983a61d944661e982661f988a62198926239896620989a62998aa640989e641990e666990a664991264813e3fff75c1d7164b942298ae1a776261ab9ab262d98b264699aa64598c260d97a65c5968657d957a53b946a4f3934a4ae922a466910a41e8fea3d68eca38ebe629649ab61af774590e5020efd27b44ddfffdd7586a664998ba16d99a664798a264a992e688999e6689bd668b9a2668aa24668ca3ee8b2a3e68f8a5fe8f6a3d68f4a5f29a0a686980a6069eaa68a9a5971ffff85a1dd386a25a7958a5ef982a5839aba62f9a3a66b999664c99b264da2568b9a376925a40696da5169a8a7169a4a61a967a51a922a3fa8daa2da892bfd29e89a361ad75d19125014efc27bc4dffffd8ae74418af74ddd16756dd5c75d9d7774e1d7a7621d787601d8c762dd8d7629d8f7645d8e7651d907649d937659d9876cdd9576c5d9976bddae76b5dac64b590f76c9db0fffdd9775edd5974d9d1973d5cd172adc8a7199c427079bfa6f59bb26e39b6a6d19b226bf9ada6ad9a9269b9a4a6899a0267799ba6659972bebe9cb9abe1aa76d18b34eb4e9e262047efffc9d075e61ac87061c2983e63198de982a3f6633a3ea983a726969a7a69cca832f72bec2fb3bebafb1bed6fdabf66fd8bf5efd6bf56fd4bf4efd2bf46fd0fffe1c0272e9a3870e64e75f61c4a71e66ea69a6509a42a0da7aea57a9eea0fbfd6b9bbecaf95bdcef50bcbaf0abb9aec2ba7ae7ab95ae32b83adeab71ada2bf72a9f9ac61ca76d592c5094f14281c4fb508ffff62c1d587569d5e838614c853614a862616e863e16f863618c862e18a86ba188861e1b087161b1871e1c687221c9872e1cd87321e487961e687ae1e8fffd40976d9dd462ca1e987a9db7879e1ed87b21ce86da19285c214e84aa106838a0be826a076814a02e8029fe67f09f9e7de9f567cc9f0e7ba9ec67a89e7ebfea9ee9ace1ef757592f50a0f1628204f7fffca0a3c6990d509991064c219373da18e86421ee87ce1f0a61e53893da96aa69e53ea6aa9c4a7229caa7b29f2a7b69f0a7be9f3a7c69f5addea0ea8cea10fffd9133b7c9ab4fb18b5873e1f163ea1f287e1df498caa1288261f999c664fa95aa54a956a58a96aa34a8529f4a7369a9a622968a512920a3f28d8a2d2890bfdaa7c99c220a75f193250a8f1b282c4fa12757e7fffe208882e66d99be67399d6949a73e9c6a73a9d0a7469d2a74ef52a756fb7bddafb4bee6fb6beeefdfbf76ff8bf7aff9c106ffbbf8b03ebffeffe14059158833fff883a65199de6799a3e9f7a6129f8a8c6a59a972a78a9faa7dbff2fdbbee2f99bdd2f51bcb6f09bb96ec1ba76e79b956e31b836de9b716da1c0f2a9d9ad227477557e54f0ceba26b049c75fbfff994a20d88426539a4a6729a46985a62698aa63a98da62e98ca646f9abdd6fbcbef6fbabff7004c002fe0c00b003c07f01ec00701cc06f01ac0670187743fff9a529ae884667b884e6b0a97a674a84e9f69bd2ae4a8c2a5fc0f6a79c016fe1befaf9bbddef53bcbef0bbb9eec3ba7ee7bb95ee33b83edebb71eda3c076a9c9a4e22c760d911502ceff27c04e0fffd3c962d18b84fb61d062c61d1734a1d287521d88756580a7e6582961a9d4a876a1aa86ea1ea856a18a85ea16a9fea80a886a82a846a81ac2ea7aaa82b0864cd914fffd3ca4eb9894874e1f5883e21589d5db89bdaa85add222d9a5a6b5ab9aac2aa7aa86a976a32a892a00a75a9aca652970a532928a4128e0a2f2898c0feb0a9aca21477498f64fb8ee027444c1757ffff63e58f7758617285c619186de21b86d61b486ce1b286e21f6885a1d7885e1b9884a21c886222e88be231886623588ce23688c2238894e232894625064c5dd6fffd87588de23488e9db988e621a87de1da86ea19485ce14f84ae107838e0bf826e077814e02f802dfe77f0df9f7dedf577ccdf0f7badec77a8de7fc082ac09ada254775d8f84fbcede27544c5fffd91689662559952655995a657a8d6a36a8eaa38a8dea3ba8f2a39befefe3c08f022c093025c103042c11f043c12f044c11b0aec123045c2af0aac2a70a864e3fff89de25799eaa3e9a566b89a6e9dcaba2a5baddaac1aa8aae5c127021c01afe4bf02f9cbde2f54bcc2f0cbba2ec4ba82e7cb962e34b842decb722da4c2b6b0e9b4227677d59175030efb27c84e2fffddd8646ddd986561bb87761dc876e1de87661f4877e1d687ee1fa87f223b887621e894a258887e24088f6256896a25b897629989e227b89ea32a8a6e27c64dbfff77dddbc897229a89e625e88f222387fe1e086f219885d215084b210883920c0827207881520308031fe87f11fa07df1f587cd1f107bb1ec87a91e80c2beb989bde32877759195028efa27a84da62dbfff972e65b9a6225f9ae66bb9a5e6d29af29b89b466d5a6d66d39b529b2a6c69b0a6be9fda6b6a19a6aea3fa90aa40a906ac3a922ac4acbeb09ac32b2c972bfff8af669a62e6612969a5ee98da6789bf26ba9b62b78adea65a9b5ab11abaaac9aa96a88a98aa43a87e9faa75e9b3a63e96ba51e923a3fe8dba2de893c09ab2d9bee2c176ed91f503cf0027c44e174ebfff88fa6bd89f629c9ade676ab1aa45a8f6a83ab22ac5ab1f008c0af02ac0a7027c12b04ec133090c23f04fc23708cc22f08ac227088c21f086c217084fffe32977daa848a7a6c09bea260ab9e6d9aa86acaac370acade6b31c14302fc01efe7bf0ef9fbdeef57bccef0fbbaeec7ba8ee7fb96ee37b84edefb72eda7c23ab759c622be74ed93550acf1d28344fdfffddba76f61fe865e19688fe22089862468906242890e2628996264898e27e89a627f8a762828a022bc8c3e29f8a862a08a962c08c263088a8a3068c16304fffe32c77e1dda8afe2a38a0626b891222188021e386fe19b85de15384be10b839e0c3827e07b815e033803dfeb7f1dfa37dfdf5b7cddf137bbdecb7a9de83c2d6ae99a7230b76f993a50b0f1c28304fcfffddbf770a6da8c1e6bf9b72a61a982a63a996a64c02ea66a99f028c247092c253093c2c30b3c3670b1c2d30b2c2df0d4c34f0d2c3470d0c33f0cec3370cc758bfff77e6aa48a626f89bf66dbabb2b10aa1eacbadf30b9c256b30c14b02cc02afe6bf0af9ebdeaf56bccaf0ebbaaec6ba8ae7eb96ae36b84adeeb72ada6c35eb7d9b5e30a770191a5034f0227cc4e3fffcee163ed8fc74e6222640626688922688932a69899e5c8aa265ceaa2aad0aa2eaebabbaaf0ab36b2eabbeb32ad66b34ab3ab56ad56b54ad4eb52ad46b5064dd918fffceb662ddd9a87f62458cae2848b0a6139c02b58ad722a6acceb0fabb6acfaa8ea8da9aaa46a8729fea76a9b6a64a96ea52a926a40a8dea2ea896c2e2b5b9be631078018fd4fc4ee7275c4c7fffddc38a15dc69bfa67f9b769fbab32ad5ab4aad1c1df076ab5b074c1cf072c137070c1bf06ec1b706cc1af06ac1a7068c19f066c197064c18f062c18706077effff9b05dde8b1aaa69b7ab129c76ad8acdab7bc35b0bcc25aaf2c14702dc026fe5bf06f9dbde6f55bcc6f0dbba6ec5ba86e7db966e35b846dedb726da5c1c6b7e9c6632f771191c5040f0127e44e9fffd4128a92699aab269e9a76aa8aa9e9d9aaaaaadc26f09ac267098c25f0bac3570bbc2db0d8c37b0dac383142c507140c4ff13ec4f713cc4ef13ac4e7138fffd40e9afa2a7abc6aa99c6eb139c6ab37adfeb57c37f0c4c283075c163034c042fecbf22fa4be02f5cbce2f14bbc2eccbaa2e84b982e3cb862df4b742dacc50eb9a9b822c377e993950a4f1928244f9fffd89162658987609d7f8806202881e2038812ab49842ab2aac6616aabeaaeabceaf4aaaeb35ad82b5ead7eb9ead6ab99ae72b9daf06bc0aefebbeaef6bbc64f5dfd63fbfff89b5d9c61da30e8cb62868b1671c9c12ba0ae16b62acf6b19abd6ad3aacea8ea9aea47a88a9ffa76e9b7a64e96fa52e927a40e8dfa2ee897c372bc39e1a2a8776d8974f30ebc26c04a077f3fff7771dff78222c48b222ca8b262489692b20a88eb1eac765f2ac6eb1aad86b18ac5eb16ac56b14ad76b9fae86bc2ae8abc7af12be4af8ebc6af86bcd7619d9bfffdddf77162498cd62aa9c7e2878b3267eaf16ba5ae06b6bace6b23abeaadbaadea93a9b2a4ba89ea03a77e9bba65e973a53e92ba41e8e3a2fe89bc512be09e1231178098ff4fc0ee227484c2fffe6c29c0591e89be71eabdb07cabe6af7abeeafcc2f70bec3a30dbc49f126c497124c48f122c487120c47f11ec47711cc46f11ac467118c45f116c45711489bbfff9a7eaff9c0a72061deba8acf3148ae12bc9c3770c0c273078c14f02ec032fe8bf12fa0bdf2f58bcd2f10bbb2ec8ba92e80b972e38b852df0b732da8c4a6be59e16330771d924504cf0327d04e4fffe30d9b1e6ff9c0e7079c1a6e1ae3e7099c86b8cae2eb8aae2670aae1eb86aea6be9ae0eb82af8ab80ae8ebe6af9ebe8b02ebedb026c08b01ec06b016c0498ebfff8c4a5aa997a6c39a8e6829b8a7229c22beaaf2aba6ae22b64aceab1cabe2ad4aac2a8ca9a2a44a8829fca7629b4a64296ca522924a4028dca2e2894c51ac0a9e1e32e72b991d5058f0427d84e6fffe2cb64d26a69a8ab1face310cacfab3bacff030c2ff0e2c4170e1c40f102c407100c3ff0fec3f70fcc3ef0fac3e70f8c3df0f6c3d70f4c3cf0f2c3c70f0fffd9219b7ebf08aceb479c96a6faf5f145c4a2c11c39f0c3c27f07bc15f033c03efebbf1efa3bdfef5bbcdef13bbbeecbba9ee83b97ee3bb85edf3b73edabc41abb39e462cd780593b50b4f1e28384fe614d852614585062f3fff63758bd636d8da62f98d8635d8d663558d4634d8d263458d0633d8ce63358cc632d8ca63258c8631d8c663158c4630d8c263058c064f1923640bfff62e989661c984e60a98065f897be5e697765d4972e5c296e65b0969e59e965658c960e57a95c6568957e556953654494ee53294a6520945ec4aac0c9e2228377818d94f18ebd26b849efffdda28c526c6ad0a6caad13149c5deb41ad03108c38f12bc41314bc4b314cc51f14ac5af16ac5a7168c59f166c597164c58f162c587160c57f15ec57715c8c4ffff9e25de2ae92bc89b8ebecb03714dc4b7107c3930c1c277079c157031c036fe9bf16fa1bdf6f59bcd6f11bbb6ec9ba96e81b976e39b856df1b736da9c5b6b439c8e33476799205044f0727dc4e76269da3fffdda44e1e70576762259b96726889a5ec9cbe70b9cb672c9cae72a9ca67289c9e72e9d267249cca7469d167449d0e7429d067409cfe73e9cf673cfffd9267785d8577253899e2e30c8b427309c326e69b126a099f265898d261197b65c99696581957653994564f193364a9921646190f64198fd63d18eb6389c4bec0f9d36343780d93f50b8f1f283c4ff767ffff3b953d089a9de388a2247afee28a98d6b68ab5ebccad96b66ad8ebceb0e6c38b0dec10b0d6c12afaec0eb0c6c30b0bec2eb0b6c2cb0aec2ab0a6c283c85d1afffd3ce892dda08cc62a99d1e28cb052beeaf3ebaaae36b67ad16b21abf6ad9aad6a8fa9b6a49a896a01a7769b9a656971a536929a4168e1a2f6899c5b2c329e3631577f99004fd0ee427504c4893ffff3afa28989ce24a8a2228b8a3628e8ab22ab8abe2ae8b462d28b3e2ce8b562d48b5a2d78bb62ec8b1e2ea8ba62e88b9e2e68b962e48b8e2e28b862e0fffe3328c58ec08b622ad8a42270893a22a881a1e286fa19a85da15284ba10a839a0c2827a07a815a0328039fea7f19fa27df9f5a7cd9f127bb9eca7a99e82c5c2bf19e322f1781593e50bcf2228445023c5d905fffd3f789b228f8ac267db07e2b1aec6bb0aebebaeaeb6bacaeaec16b206c33ae9ec34b1f6c36b1eec43b1e6c78b1dec76b1d6c74b1cec72b1c6c70fffcf064fc98dc8b6a2b28bc23179e2ac3cb04ebefaf2ebb2ae3ab6aad1ab22abfaadaaadaa92a9baa4aa89aa02a77a9baa65a972a53a92aa41a8e2a2fa89ac426c7a9d223337811943509cf23284c503fffe3369d3a70eaf46c19b057154c42ec17c39714ec53f151c54f16ec5cf16fc7f7171c5cb1fac7e71f8c7df1f6c7d71f4c7cf1f2c7c71f0c7bf1eec7b71ecfffeb699c4a2ebb062bd09b9ebf2c5d3152c4bb10ac39b0c2c27b07ac153032c03afeabf1afa2bdfaf5abcdaf12bbbaecaba9ae82b97ae3ab85adf2b73adaac7f2c7c9e3e337770594150c8f252848505fffe74a8ce2bd2afd2bf5aa431e4c78f056c787150c77f1dec7771dcc76f1dac7671d8c75f1d6c7571d4c74f1d2c7471d0c73f1cec7371ccc72f1cac7271c8fffec80b06e2f2c7eea919d32bd3c5d7156c4cb10ec3ab0c6c28b07ec16b036c04afeebf2afa6be0af5ebceaf16bbcaecebaaae86b98ae3eb86adf6b74adaec79abf79e52339781d94050c0f202840500fffc98e7685da562ee6ee89ca2d39ba274f9a8670f9cce7769d467529dce7729dc67709dbe76e9db676c9dae76a9da67689d9e7669d967649d8e7629d867602855de6641de0bfffe2ef9e4e3189d2e7319c366e49b166a89a1265998f261897d25d096b2588959254094724f893524b0923246891124208ff23d88ed2390c7fac7f9dde2df77298bf4ebce9f263c47ffffe6e99bae33aaf571ffaf53208c93f1e2c80b204c80f24ac927200c91f246c917244c90f242c907240c8ff23ec8f723cc8ef23ac8e7238c8df236c8d7234fffe7569e42c3bc8071e58a46c7ec5db155c4c310dc3a70c5c28707dc167035c046fedbf26fa5be06f5dbce6f15bbc6ecdbaa6e85b986e3db866df5b746dadc92ebf39baa33b783994450d0f24285050474f7fff4fd5d3e8bba2d98a5e6ccb22ebd6afdabf8afeac1ab0eac82b29ec85b296ca4b28eca2b286ca0b27ec9eb276c9cb26ec9ab266c98b25ec96b256c9450c5de5fffe2b58bcdda68cf2c839d42c3db072bf9af6abb6ae4ab6ead2ab26ac0aadeaaeaa96a9caa4ea8aaa06a78a9bea66a976a54a92ea42a8e6a30a89ec922ca99e4a31978259044fd8ee627584c6fffd94250d631a8c72c1e889e6f0b2bec3eb106c40b0fec86b222c84b3beceeb3b6cecb3aeceab3a6ce8b39ece6b396ce4b38ece2b386ce0b37ecdeb376cdcfffd41988ad8de8c6e2b4b2cac8e9e56c46b08abfeaf6ebb7ae4eb6fad2eb27ac0eadfaaeea97a9cea4fa8aea07a78e9bfa66e977a54e92fa42e8e7a30e89fc5eacf09dea33f779194650d8f262858506fffce7a769e2b8affec6a8ada714b19ec42b196c47b18ec62b186c60b17ec5eb176c5cb16ec5ab166c58b15ec56b156c54b14ec52b146c50b13ec4eb136c4c7828f098cfa2f4b3c7fffb29ac899dd6c49b076c01af76bb9ae56b71ad36b29ac16ae1aaf6a99a9d6a51a8b6a09a7969c1a676979a556931a4368e9a3168a1c782c649e3a2b776a589b4e2ce7b25ac45b77a3fffb09631db08ecf48bda660b3dec8ab19acacb21ecaab606ca8b5fed7eb5f6d7cb5eed7ab5e6d78b5ded76b5d6d74b5ced72b5c6d70b5bed6eb5b6d6cfffdde78b722f7b3ce79bb2aec8cb1a2c44b082bfcaf62bb4ae42b6cad22b24ac02adcaae2a94a9c2a4ca8a2a04a7829bca662974a54292ca4228e4a30289cc936d839d4e340781994550dcf27285c507fffe342b366736b35ecd68c7acd4b34ecd2b346cd0b33ecceb336cccb32eccab326cc8b31ecc6b316cc4b30ecc2b306cc0b2fecbeb2f6cbcb2eecbab2e6cb8b60bfff8c8a2fab3ca754b2c6c8db1a6c45b086bfdaf66bb5ae46b6dad26b25ac06addaae6a95a9c6a4da8a6a05a7869bda666975a54692da4268e5a30689dc816cd59e5a33d783d9225050f0527d44e5fffddaa7735415772de127739dc877a9e117835e0c78bde2e78b5e2c78ade2a78a5e28789de267895e24788de227885e20787de1e7875e1c786de1a7865e18fffd4177841de9773ddab761dd6374fdd1b73ddcd372bdc8b719dc43707dbfb6f5dbb36e3db6b6d1db236bfdadb6adda9369bda4b689da03677d9bb665d973c932d849de231f78c194850ccf282860508fffe2f5b616738b60320ac5e7250c81f251ca57209ca4f292ca47290ca3f28eca3728cca2f28aca27288ca1f286ca17284ca0f282ca07280c9ff27ec9f727cfffe341c94acf5c81b1e79d56cadc5ef157c4cf10fc3af0c7c28f07fc16f037c04efefbf2efa7be0ef5fbceef17bbceecfbaaee87b98ee3fb86edf7b74edafca52d869e722f878c594750e4f292864509fffd927b516757b3ead42b506d40b4fed3eb4f6d3cb4eed3ab4e6d38b4ded36b4d6d34b4ced32b4c6d30b4bed2eb4b6d2cb4aed2ab4a6d28b49ed26b496d24b623fff9e5d8e0b3dacdbb2bac93b1aec4bb09ec03af7ebbbae5eb73ad3eb2bac1eae3aafea9ba9dea53a8bea0ba79e9c3a67e97ba55e933a43e8eba31e8a3c93ad479dd234578c99285060f0827e04e8785d90677ae780fffe7988b7a3209de67e69f967e49f8e7e29f867e09f7e7de9f767dc9f6e7da9f667d89f5e7d69f567d49f4e7d29f467d09f3e7ce9f367cc6525dedfffde338b6e2fb9e6677b9d667359c466ed9b266a59a0665d98e661597c65cd96a6585958653d94664f593464ad9226465910641d8fe63d58ec638dc94ed439f9e321784d9034fccee3274c4c39e6acb0b247fffc67f19ec4c719cc66f19ac667198c65f196c657194c64f192c647190c63f18ec63718cc62f18ac627188c61f186c617184c60f182c607180ca5e75ac952cf9c82f1e8fffec8fc5f3158c4d3110c3b30c8c293080c173038c052ff0bf32fa8be12f60bcf2f18bbd2ed0bab2e88b992e40b872df8b752db0c676cb39e7a29276058744d90e542510434fffec6d9e771c4c70f1c2c707178c6ff1bec6f71bcc6ef1bac6e71b8c6df1b6c6d71b4c6cf1b2c6c71b0c6bf1aec6b71acc6af1aac6a71a8c69f1a6c6971a4ca5ac6fc95bfffc8331ea9df71a0c5fb15ac4db112c3bb0cac29b082c17b03ac05aff2bf3afaabe1af62bcfaf1abbdaed2babae8ab99ae42b87adfab75adb2c702cf89e8a2f977b18e34f4cec326cc4a36495e16fffe75c8d1e7ea9e86344a14e852a146850a13e79fa13684ca12e84aa126848a11e846a116844a10e842a106840a0fe83ea0f683ca0ee83aa0e6838fffd9298c8de349fa22fc9e8277c9d627349c426ec9b226a49a0265c98e261497c25cc96a2584958253c94624f493424ac9222464910241c8fe23d48ec238cca62d8aa152346785594a50e0f2a286850a8c9ffff50ea8348c92832a0c6830a0be82ea0b682ca0ae82aa0a6828a09e826a096824a08e822a086820a07e81ea07681ca06e81aa066818a05e816a056814fffe8558a513cd9fa62fd9e9277e9d767399c566f19b366a99a1666198f661997d65d196b6589959654194764f993564b1923646991164218ff63d98ed6391ca66d87a0d632678dd94b50ecf2b286c50b8aee296fffe3488a4e36a8da63688d9e3668d963648d8e3628d863608d7e35e8d7635c8d6e35a8d663588d5e3568d563548d4e3528d463508d3e34e8d3634cfffe3498c963008b762b98a56271893622988161e186f619985d615184b610983960c1827607981560318035fe97f15fa17df5f597cd5f117bb5ec97a95e81ca6ed899e9636d78d594d50f4f2d287450d78d9e397977fff796de5a7965e58795de567955e54794de527945e50793de4e7935e4c792de4a7925e48791de467915e44790de427905e4078fde3e78f5e3cfffde387851df07731da87611d6074f1d1873d1cd072b1c887191c407071bf86f51bb06e31b686d11b206bf1ad86ad1a9069b1a486891a0067719b86651970ca6ad8ba15a36c797194c50f0f2c287050cffff1c6b2d7278c9df276c9d7274c9cf272c9c7270c9bf26ec9b726cc9af26ac9a7268c99f266c997264c98f262c987260c97f25ec97725cc96f25ac967258ca73fffc95ecb7c83f1ebc71f1a3c5ff15bc4df113c3bf0cbc29f083c17f03bc05eff3bf3efabbe1ef63bcfef1bbbdeed3babee8bb99ee43b87edfbb75edb3c9eecffa13a34b78ed92b506cf0b27ec4eb77cffff9f267c88aea7c69f167c49f0e7c29f067c09efe7be9ef67bc9eee7ba9ee67b89ede7b69ed67b49ece7b29ec67b09ebe7ae9eb67ac9eae7aa9ea67a8fffe857a0cddee9fae2fe9e8e77f9d6e7379c4e6ef9b2e6a79a0e65f98ee61797ce5cf96ae587958e53f946e4f7934e4af922e467910e41f8fee3d78ece38fca7ad8d9f1e36b797994e50f8f2e287850e8c0ffff9e067ec9fb680ea03680ca02e80aa026808a01e806a016804a00e802a0068009ffe7fe9ff67fc9fee7fa9fe67f89fde7f69fd67f49fce7f29fc67f08dba859a0dbfff9fba7ca9e9a7829d7a73a9c5a6f29b3a6aa9a1a66298fa61a97da5d296ba58a959a542947a4fa935a4b2923a46a911a4228ffa3da8eda392c68acfba03e2ff77bd8df4f3cebf26bc49fb48ffffb3f6810b47ed1eb476d1cb46ed1ab466d18b45ed16b456d14b44ed12b446d10b43ed0eb436d0cb42ed0ab426d08b41ed06b416d04b40ed02b406d00b632858b513fffb3f2cd8b2d2c90b1b2c48b092c00af72bb8ae52b70ad32b28ac12ae0aaf2a98a9d2a50a8b2a08a7929c0a672978a552930a4328e8a3128a0c83ad20a04a30277c98e24f48ec226c84a2c8cf232ffff230c8bf22ec8b722cc8af22ac8a7228c89f226c897224c88f222c887220c87f21ec87721cc86f21ac867218c85f216c857214c84f212c847210ca77279c957fffc8371e9c7171a1c5f7159c4d7111c3b70c9c297081c177039c056ff1bf36fa9be16f61bcf6f19bbd6ed1bab6e89b996e41b876df9b756db1c8c6d21a04630177c58e14f44ec126c44a1b5affffb5a6d68b59ed66b596d64b58ed62b586d60b57ed5eb576d5cb56ed5ab566d58b55ed56b556d54b54ed52b546d50b53ed4eb536d4cb52ed4ab526d48b63bfffb51ad22b3facdab2dac92b1bac4ab09ac02af7abbaae5ab72ad3ab2aac1aae2aafaa9aa9daa52a8baa0aa79a9c2a67a97aa55a932a43a8eaa31a8a2c9ead6aa16a34a78e992a5068f0a27e84eafffe87ea1f687ca1ee87aa1e6878a1de876a1d6874a1ce872a1c6870a1be86ea1b686ca1ae86aa1a6868a19e866a196864a18e862a186860a17e85ea17685cfffe85ba0de8139fbe7cb9e9e7839d7e73b9c5e6f39b3e6ab9a1e66398fe61b97de5d396be58b959e543947e4fb935e4b3923e46b911e4238ffe3db8ede393ca7ed8fa1fe36f797d94f50fcf2f287c50f
open Friedland.Binary.PivotSteps
def mask := geometric 12960 13284
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n103 := eval% (catRows 12960 (row 10 36 36 P) 103 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n103eq : catRows 12960 (row 10 36 36 P) 103 0 = block0n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block103n104 := eval% (catRows 12960 (row 10 36 36 P) 104 103)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block103n104eq : catRows 12960 (row 10 36 36 P) 104 103 = block103n104 := by decide +kernel
def block0n207 := block0n103 + (block103n104 <<< 1334880)
theorem block0n207eq : catRows 12960 (row 10 36 36 P) 207 0 = block0n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 0 block0n103 block103n104 block0n103eq block103n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block207n104 := eval% (catRows 12960 (row 10 36 36 P) 104 207)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block207n104eq : catRows 12960 (row 10 36 36 P) 104 207 = block207n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block311n104 := eval% (catRows 12960 (row 10 36 36 P) 104 311)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block311n104eq : catRows 12960 (row 10 36 36 P) 104 311 = block311n104 := by decide +kernel
def block207n208 := block207n104 + (block311n104 <<< 1347840)
theorem block207n208eq : catRows 12960 (row 10 36 36 P) 208 207 = block207n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 207 block207n104 block311n104 block207n104eq block311n104eq
def block0n415 := block0n207 + (block207n208 <<< 2682720)
theorem block0n415eq : catRows 12960 (row 10 36 36 P) 415 0 = block0n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 0 block0n207 block207n208 block0n207eq block207n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block415n103 := eval% (catRows 12960 (row 10 36 36 P) 103 415)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block415n103eq : catRows 12960 (row 10 36 36 P) 103 415 = block415n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block518n104 := eval% (catRows 12960 (row 10 36 36 P) 104 518)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block518n104eq : catRows 12960 (row 10 36 36 P) 104 518 = block518n104 := by decide +kernel
def block415n207 := block415n103 + (block518n104 <<< 1334880)
theorem block415n207eq : catRows 12960 (row 10 36 36 P) 207 415 = block415n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 415 block415n103 block518n104 block415n103eq block518n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block622n104 := eval% (catRows 12960 (row 10 36 36 P) 104 622)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block622n104eq : catRows 12960 (row 10 36 36 P) 104 622 = block622n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block726n104 := eval% (catRows 12960 (row 10 36 36 P) 104 726)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block726n104eq : catRows 12960 (row 10 36 36 P) 104 726 = block726n104 := by decide +kernel
def block622n208 := block622n104 + (block726n104 <<< 1347840)
theorem block622n208eq : catRows 12960 (row 10 36 36 P) 208 622 = block622n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 622 block622n104 block726n104 block622n104eq block726n104eq
def block415n415 := block415n207 + (block622n208 <<< 2682720)
theorem block415n415eq : catRows 12960 (row 10 36 36 P) 415 415 = block415n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 415 block415n207 block622n208 block415n207eq block622n208eq
def block0n830 := block0n415 + (block415n415 <<< 5378400)
theorem block0n830eq : catRows 12960 (row 10 36 36 P) 830 0 = block0n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 0 block0n415 block415n415 block0n415eq block415n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block830n103 := eval% (catRows 12960 (row 10 36 36 P) 103 830)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block830n103eq : catRows 12960 (row 10 36 36 P) 103 830 = block830n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block933n104 := eval% (catRows 12960 (row 10 36 36 P) 104 933)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block933n104eq : catRows 12960 (row 10 36 36 P) 104 933 = block933n104 := by decide +kernel
def block830n207 := block830n103 + (block933n104 <<< 1334880)
theorem block830n207eq : catRows 12960 (row 10 36 36 P) 207 830 = block830n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 830 block830n103 block933n104 block830n103eq block933n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1037n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1037)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1037n104eq : catRows 12960 (row 10 36 36 P) 104 1037 = block1037n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1141n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1141)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1141n104eq : catRows 12960 (row 10 36 36 P) 104 1141 = block1141n104 := by decide +kernel
def block1037n208 := block1037n104 + (block1141n104 <<< 1347840)
theorem block1037n208eq : catRows 12960 (row 10 36 36 P) 208 1037 = block1037n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 1037 block1037n104 block1141n104 block1037n104eq block1141n104eq
def block830n415 := block830n207 + (block1037n208 <<< 2682720)
theorem block830n415eq : catRows 12960 (row 10 36 36 P) 415 830 = block830n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 830 block830n207 block1037n208 block830n207eq block1037n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1245n103 := eval% (catRows 12960 (row 10 36 36 P) 103 1245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1245n103eq : catRows 12960 (row 10 36 36 P) 103 1245 = block1245n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1348n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1348)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1348n104eq : catRows 12960 (row 10 36 36 P) 104 1348 = block1348n104 := by decide +kernel
def block1245n207 := block1245n103 + (block1348n104 <<< 1334880)
theorem block1245n207eq : catRows 12960 (row 10 36 36 P) 207 1245 = block1245n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 1245 block1245n103 block1348n104 block1245n103eq block1348n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1452n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1452n104eq : catRows 12960 (row 10 36 36 P) 104 1452 = block1452n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1556n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1556)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1556n104eq : catRows 12960 (row 10 36 36 P) 104 1556 = block1556n104 := by decide +kernel
def block1452n208 := block1452n104 + (block1556n104 <<< 1347840)
theorem block1452n208eq : catRows 12960 (row 10 36 36 P) 208 1452 = block1452n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 1452 block1452n104 block1556n104 block1452n104eq block1556n104eq
def block1245n415 := block1245n207 + (block1452n208 <<< 2682720)
theorem block1245n415eq : catRows 12960 (row 10 36 36 P) 415 1245 = block1245n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 1245 block1245n207 block1452n208 block1245n207eq block1452n208eq
def block830n830 := block830n415 + (block1245n415 <<< 5378400)
theorem block830n830eq : catRows 12960 (row 10 36 36 P) 830 830 = block830n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 830 block830n415 block1245n415 block830n415eq block1245n415eq
def block0n1660 := block0n830 + (block830n830 <<< 10756800)
theorem block0n1660eq : catRows 12960 (row 10 36 36 P) 1660 0 = block0n1660 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 830 0 block0n830 block830n830 block0n830eq block830n830eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1660n103 := eval% (catRows 12960 (row 10 36 36 P) 103 1660)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1660n103eq : catRows 12960 (row 10 36 36 P) 103 1660 = block1660n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1763n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1763)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1763n104eq : catRows 12960 (row 10 36 36 P) 104 1763 = block1763n104 := by decide +kernel
def block1660n207 := block1660n103 + (block1763n104 <<< 1334880)
theorem block1660n207eq : catRows 12960 (row 10 36 36 P) 207 1660 = block1660n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 1660 block1660n103 block1763n104 block1660n103eq block1763n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1867n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1867)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1867n104eq : catRows 12960 (row 10 36 36 P) 104 1867 = block1867n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1971n104 := eval% (catRows 12960 (row 10 36 36 P) 104 1971)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1971n104eq : catRows 12960 (row 10 36 36 P) 104 1971 = block1971n104 := by decide +kernel
def block1867n208 := block1867n104 + (block1971n104 <<< 1347840)
theorem block1867n208eq : catRows 12960 (row 10 36 36 P) 208 1867 = block1867n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 1867 block1867n104 block1971n104 block1867n104eq block1971n104eq
def block1660n415 := block1660n207 + (block1867n208 <<< 2682720)
theorem block1660n415eq : catRows 12960 (row 10 36 36 P) 415 1660 = block1660n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 1660 block1660n207 block1867n208 block1660n207eq block1867n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2075n103 := eval% (catRows 12960 (row 10 36 36 P) 103 2075)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2075n103eq : catRows 12960 (row 10 36 36 P) 103 2075 = block2075n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2178n104 := eval% (catRows 12960 (row 10 36 36 P) 104 2178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2178n104eq : catRows 12960 (row 10 36 36 P) 104 2178 = block2178n104 := by decide +kernel
def block2075n207 := block2075n103 + (block2178n104 <<< 1334880)
theorem block2075n207eq : catRows 12960 (row 10 36 36 P) 207 2075 = block2075n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 2075 block2075n103 block2178n104 block2075n103eq block2178n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2282n104 := eval% (catRows 12960 (row 10 36 36 P) 104 2282)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2282n104eq : catRows 12960 (row 10 36 36 P) 104 2282 = block2282n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2386n104 := eval% (catRows 12960 (row 10 36 36 P) 104 2386)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2386n104eq : catRows 12960 (row 10 36 36 P) 104 2386 = block2386n104 := by decide +kernel
def block2282n208 := block2282n104 + (block2386n104 <<< 1347840)
theorem block2282n208eq : catRows 12960 (row 10 36 36 P) 208 2282 = block2282n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 2282 block2282n104 block2386n104 block2282n104eq block2386n104eq
def block2075n415 := block2075n207 + (block2282n208 <<< 2682720)
theorem block2075n415eq : catRows 12960 (row 10 36 36 P) 415 2075 = block2075n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 2075 block2075n207 block2282n208 block2075n207eq block2282n208eq
def block1660n830 := block1660n415 + (block2075n415 <<< 5378400)
theorem block1660n830eq : catRows 12960 (row 10 36 36 P) 830 1660 = block1660n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 1660 block1660n415 block2075n415 block1660n415eq block2075n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2490n103 := eval% (catRows 12960 (row 10 36 36 P) 103 2490)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2490n103eq : catRows 12960 (row 10 36 36 P) 103 2490 = block2490n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2593n104 := eval% (catRows 12960 (row 10 36 36 P) 104 2593)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2593n104eq : catRows 12960 (row 10 36 36 P) 104 2593 = block2593n104 := by decide +kernel
def block2490n207 := block2490n103 + (block2593n104 <<< 1334880)
theorem block2490n207eq : catRows 12960 (row 10 36 36 P) 207 2490 = block2490n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 2490 block2490n103 block2593n104 block2490n103eq block2593n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2697n104 := eval% (catRows 12960 (row 10 36 36 P) 104 2697)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2697n104eq : catRows 12960 (row 10 36 36 P) 104 2697 = block2697n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2801n104 := eval% (catRows 12960 (row 10 36 36 P) 104 2801)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2801n104eq : catRows 12960 (row 10 36 36 P) 104 2801 = block2801n104 := by decide +kernel
def block2697n208 := block2697n104 + (block2801n104 <<< 1347840)
theorem block2697n208eq : catRows 12960 (row 10 36 36 P) 208 2697 = block2697n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 2697 block2697n104 block2801n104 block2697n104eq block2801n104eq
def block2490n415 := block2490n207 + (block2697n208 <<< 2682720)
theorem block2490n415eq : catRows 12960 (row 10 36 36 P) 415 2490 = block2490n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 2490 block2490n207 block2697n208 block2490n207eq block2697n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2905n104 := eval% (catRows 12960 (row 10 36 36 P) 104 2905)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2905n104eq : catRows 12960 (row 10 36 36 P) 104 2905 = block2905n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3009n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3009)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3009n104eq : catRows 12960 (row 10 36 36 P) 104 3009 = block3009n104 := by decide +kernel
def block2905n208 := block2905n104 + (block3009n104 <<< 1347840)
theorem block2905n208eq : catRows 12960 (row 10 36 36 P) 208 2905 = block2905n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 2905 block2905n104 block3009n104 block2905n104eq block3009n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3113n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3113n104eq : catRows 12960 (row 10 36 36 P) 104 3113 = block3113n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3217n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3217)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3217n104eq : catRows 12960 (row 10 36 36 P) 104 3217 = block3217n104 := by decide +kernel
def block3113n208 := block3113n104 + (block3217n104 <<< 1347840)
theorem block3113n208eq : catRows 12960 (row 10 36 36 P) 208 3113 = block3113n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 3113 block3113n104 block3217n104 block3113n104eq block3217n104eq
def block2905n416 := block2905n208 + (block3113n208 <<< 2695680)
theorem block2905n416eq : catRows 12960 (row 10 36 36 P) 416 2905 = block2905n416 :=
  PivotSteps.join 12960 (row 10 36 36 P) 208 208 2905 block2905n208 block3113n208 block2905n208eq block3113n208eq
def block2490n831 := block2490n415 + (block2905n416 <<< 5378400)
theorem block2490n831eq : catRows 12960 (row 10 36 36 P) 831 2490 = block2490n831 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 416 2490 block2490n415 block2905n416 block2490n415eq block2905n416eq
def block1660n1661 := block1660n830 + (block2490n831 <<< 10756800)
theorem block1660n1661eq : catRows 12960 (row 10 36 36 P) 1661 1660 = block1660n1661 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 831 1660 block1660n830 block2490n831 block1660n830eq block2490n831eq
def block0n3321 := block0n1660 + (block1660n1661 <<< 21513600)
theorem block0n3321eq : catRows 12960 (row 10 36 36 P) 3321 0 = block0n3321 :=
  PivotSteps.join 12960 (row 10 36 36 P) 1660 1661 0 block0n1660 block1660n1661 block0n1660eq block1660n1661eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3321n103 := eval% (catRows 12960 (row 10 36 36 P) 103 3321)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3321n103eq : catRows 12960 (row 10 36 36 P) 103 3321 = block3321n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3424n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3424n104eq : catRows 12960 (row 10 36 36 P) 104 3424 = block3424n104 := by decide +kernel
def block3321n207 := block3321n103 + (block3424n104 <<< 1334880)
theorem block3321n207eq : catRows 12960 (row 10 36 36 P) 207 3321 = block3321n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 3321 block3321n103 block3424n104 block3321n103eq block3424n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3528n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3528)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3528n104eq : catRows 12960 (row 10 36 36 P) 104 3528 = block3528n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3632n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3632)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3632n104eq : catRows 12960 (row 10 36 36 P) 104 3632 = block3632n104 := by decide +kernel
def block3528n208 := block3528n104 + (block3632n104 <<< 1347840)
theorem block3528n208eq : catRows 12960 (row 10 36 36 P) 208 3528 = block3528n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 3528 block3528n104 block3632n104 block3528n104eq block3632n104eq
def block3321n415 := block3321n207 + (block3528n208 <<< 2682720)
theorem block3321n415eq : catRows 12960 (row 10 36 36 P) 415 3321 = block3321n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 3321 block3321n207 block3528n208 block3321n207eq block3528n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3736n103 := eval% (catRows 12960 (row 10 36 36 P) 103 3736)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3736n103eq : catRows 12960 (row 10 36 36 P) 103 3736 = block3736n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3839n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3839)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3839n104eq : catRows 12960 (row 10 36 36 P) 104 3839 = block3839n104 := by decide +kernel
def block3736n207 := block3736n103 + (block3839n104 <<< 1334880)
theorem block3736n207eq : catRows 12960 (row 10 36 36 P) 207 3736 = block3736n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 3736 block3736n103 block3839n104 block3736n103eq block3839n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3943n104 := eval% (catRows 12960 (row 10 36 36 P) 104 3943)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3943n104eq : catRows 12960 (row 10 36 36 P) 104 3943 = block3943n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4047n104 := eval% (catRows 12960 (row 10 36 36 P) 104 4047)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4047n104eq : catRows 12960 (row 10 36 36 P) 104 4047 = block4047n104 := by decide +kernel
def block3943n208 := block3943n104 + (block4047n104 <<< 1347840)
theorem block3943n208eq : catRows 12960 (row 10 36 36 P) 208 3943 = block3943n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 3943 block3943n104 block4047n104 block3943n104eq block4047n104eq
def block3736n415 := block3736n207 + (block3943n208 <<< 2682720)
theorem block3736n415eq : catRows 12960 (row 10 36 36 P) 415 3736 = block3736n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 3736 block3736n207 block3943n208 block3736n207eq block3943n208eq
def block3321n830 := block3321n415 + (block3736n415 <<< 5378400)
theorem block3321n830eq : catRows 12960 (row 10 36 36 P) 830 3321 = block3321n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 3321 block3321n415 block3736n415 block3321n415eq block3736n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4151n103 := eval% (catRows 12960 (row 10 36 36 P) 103 4151)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4151n103eq : catRows 12960 (row 10 36 36 P) 103 4151 = block4151n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4254n104 := eval% (catRows 12960 (row 10 36 36 P) 104 4254)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4254n104eq : catRows 12960 (row 10 36 36 P) 104 4254 = block4254n104 := by decide +kernel
def block4151n207 := block4151n103 + (block4254n104 <<< 1334880)
theorem block4151n207eq : catRows 12960 (row 10 36 36 P) 207 4151 = block4151n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 4151 block4151n103 block4254n104 block4151n103eq block4254n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4358n104 := eval% (catRows 12960 (row 10 36 36 P) 104 4358)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4358n104eq : catRows 12960 (row 10 36 36 P) 104 4358 = block4358n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4462n104 := eval% (catRows 12960 (row 10 36 36 P) 104 4462)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4462n104eq : catRows 12960 (row 10 36 36 P) 104 4462 = block4462n104 := by decide +kernel
def block4358n208 := block4358n104 + (block4462n104 <<< 1347840)
theorem block4358n208eq : catRows 12960 (row 10 36 36 P) 208 4358 = block4358n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 4358 block4358n104 block4462n104 block4358n104eq block4462n104eq
def block4151n415 := block4151n207 + (block4358n208 <<< 2682720)
theorem block4151n415eq : catRows 12960 (row 10 36 36 P) 415 4151 = block4151n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 4151 block4151n207 block4358n208 block4151n207eq block4358n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4566n103 := eval% (catRows 12960 (row 10 36 36 P) 103 4566)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4566n103eq : catRows 12960 (row 10 36 36 P) 103 4566 = block4566n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4669n104 := eval% (catRows 12960 (row 10 36 36 P) 104 4669)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4669n104eq : catRows 12960 (row 10 36 36 P) 104 4669 = block4669n104 := by decide +kernel
def block4566n207 := block4566n103 + (block4669n104 <<< 1334880)
theorem block4566n207eq : catRows 12960 (row 10 36 36 P) 207 4566 = block4566n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 4566 block4566n103 block4669n104 block4566n103eq block4669n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4773n104 := eval% (catRows 12960 (row 10 36 36 P) 104 4773)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4773n104eq : catRows 12960 (row 10 36 36 P) 104 4773 = block4773n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4877n104 := eval% (catRows 12960 (row 10 36 36 P) 104 4877)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4877n104eq : catRows 12960 (row 10 36 36 P) 104 4877 = block4877n104 := by decide +kernel
def block4773n208 := block4773n104 + (block4877n104 <<< 1347840)
theorem block4773n208eq : catRows 12960 (row 10 36 36 P) 208 4773 = block4773n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 4773 block4773n104 block4877n104 block4773n104eq block4877n104eq
def block4566n415 := block4566n207 + (block4773n208 <<< 2682720)
theorem block4566n415eq : catRows 12960 (row 10 36 36 P) 415 4566 = block4566n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 4566 block4566n207 block4773n208 block4566n207eq block4773n208eq
def block4151n830 := block4151n415 + (block4566n415 <<< 5378400)
theorem block4151n830eq : catRows 12960 (row 10 36 36 P) 830 4151 = block4151n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 4151 block4151n415 block4566n415 block4151n415eq block4566n415eq
def block3321n1660 := block3321n830 + (block4151n830 <<< 10756800)
theorem block3321n1660eq : catRows 12960 (row 10 36 36 P) 1660 3321 = block3321n1660 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 830 3321 block3321n830 block4151n830 block3321n830eq block4151n830eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4981n103 := eval% (catRows 12960 (row 10 36 36 P) 103 4981)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4981n103eq : catRows 12960 (row 10 36 36 P) 103 4981 = block4981n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5084n104 := eval% (catRows 12960 (row 10 36 36 P) 104 5084)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5084n104eq : catRows 12960 (row 10 36 36 P) 104 5084 = block5084n104 := by decide +kernel
def block4981n207 := block4981n103 + (block5084n104 <<< 1334880)
theorem block4981n207eq : catRows 12960 (row 10 36 36 P) 207 4981 = block4981n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 4981 block4981n103 block5084n104 block4981n103eq block5084n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5188n104 := eval% (catRows 12960 (row 10 36 36 P) 104 5188)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5188n104eq : catRows 12960 (row 10 36 36 P) 104 5188 = block5188n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5292n104 := eval% (catRows 12960 (row 10 36 36 P) 104 5292)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5292n104eq : catRows 12960 (row 10 36 36 P) 104 5292 = block5292n104 := by decide +kernel
def block5188n208 := block5188n104 + (block5292n104 <<< 1347840)
theorem block5188n208eq : catRows 12960 (row 10 36 36 P) 208 5188 = block5188n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 5188 block5188n104 block5292n104 block5188n104eq block5292n104eq
def block4981n415 := block4981n207 + (block5188n208 <<< 2682720)
theorem block4981n415eq : catRows 12960 (row 10 36 36 P) 415 4981 = block4981n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 4981 block4981n207 block5188n208 block4981n207eq block5188n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5396n103 := eval% (catRows 12960 (row 10 36 36 P) 103 5396)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5396n103eq : catRows 12960 (row 10 36 36 P) 103 5396 = block5396n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5499n104 := eval% (catRows 12960 (row 10 36 36 P) 104 5499)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5499n104eq : catRows 12960 (row 10 36 36 P) 104 5499 = block5499n104 := by decide +kernel
def block5396n207 := block5396n103 + (block5499n104 <<< 1334880)
theorem block5396n207eq : catRows 12960 (row 10 36 36 P) 207 5396 = block5396n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 5396 block5396n103 block5499n104 block5396n103eq block5499n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5603n104 := eval% (catRows 12960 (row 10 36 36 P) 104 5603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5603n104eq : catRows 12960 (row 10 36 36 P) 104 5603 = block5603n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5707n104 := eval% (catRows 12960 (row 10 36 36 P) 104 5707)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5707n104eq : catRows 12960 (row 10 36 36 P) 104 5707 = block5707n104 := by decide +kernel
def block5603n208 := block5603n104 + (block5707n104 <<< 1347840)
theorem block5603n208eq : catRows 12960 (row 10 36 36 P) 208 5603 = block5603n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 5603 block5603n104 block5707n104 block5603n104eq block5707n104eq
def block5396n415 := block5396n207 + (block5603n208 <<< 2682720)
theorem block5396n415eq : catRows 12960 (row 10 36 36 P) 415 5396 = block5396n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 5396 block5396n207 block5603n208 block5396n207eq block5603n208eq
def block4981n830 := block4981n415 + (block5396n415 <<< 5378400)
theorem block4981n830eq : catRows 12960 (row 10 36 36 P) 830 4981 = block4981n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 4981 block4981n415 block5396n415 block4981n415eq block5396n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5811n103 := eval% (catRows 12960 (row 10 36 36 P) 103 5811)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5811n103eq : catRows 12960 (row 10 36 36 P) 103 5811 = block5811n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5914n104 := eval% (catRows 12960 (row 10 36 36 P) 104 5914)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5914n104eq : catRows 12960 (row 10 36 36 P) 104 5914 = block5914n104 := by decide +kernel
def block5811n207 := block5811n103 + (block5914n104 <<< 1334880)
theorem block5811n207eq : catRows 12960 (row 10 36 36 P) 207 5811 = block5811n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 5811 block5811n103 block5914n104 block5811n103eq block5914n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6018n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6018)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6018n104eq : catRows 12960 (row 10 36 36 P) 104 6018 = block6018n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6122n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6122)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6122n104eq : catRows 12960 (row 10 36 36 P) 104 6122 = block6122n104 := by decide +kernel
def block6018n208 := block6018n104 + (block6122n104 <<< 1347840)
theorem block6018n208eq : catRows 12960 (row 10 36 36 P) 208 6018 = block6018n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 6018 block6018n104 block6122n104 block6018n104eq block6122n104eq
def block5811n415 := block5811n207 + (block6018n208 <<< 2682720)
theorem block5811n415eq : catRows 12960 (row 10 36 36 P) 415 5811 = block5811n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 5811 block5811n207 block6018n208 block5811n207eq block6018n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6226n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6226)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6226n104eq : catRows 12960 (row 10 36 36 P) 104 6226 = block6226n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6330n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6330)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6330n104eq : catRows 12960 (row 10 36 36 P) 104 6330 = block6330n104 := by decide +kernel
def block6226n208 := block6226n104 + (block6330n104 <<< 1347840)
theorem block6226n208eq : catRows 12960 (row 10 36 36 P) 208 6226 = block6226n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 6226 block6226n104 block6330n104 block6226n104eq block6330n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6434n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6434)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6434n104eq : catRows 12960 (row 10 36 36 P) 104 6434 = block6434n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6538n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6538)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6538n104eq : catRows 12960 (row 10 36 36 P) 104 6538 = block6538n104 := by decide +kernel
def block6434n208 := block6434n104 + (block6538n104 <<< 1347840)
theorem block6434n208eq : catRows 12960 (row 10 36 36 P) 208 6434 = block6434n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 6434 block6434n104 block6538n104 block6434n104eq block6538n104eq
def block6226n416 := block6226n208 + (block6434n208 <<< 2695680)
theorem block6226n416eq : catRows 12960 (row 10 36 36 P) 416 6226 = block6226n416 :=
  PivotSteps.join 12960 (row 10 36 36 P) 208 208 6226 block6226n208 block6434n208 block6226n208eq block6434n208eq
def block5811n831 := block5811n415 + (block6226n416 <<< 5378400)
theorem block5811n831eq : catRows 12960 (row 10 36 36 P) 831 5811 = block5811n831 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 416 5811 block5811n415 block6226n416 block5811n415eq block6226n416eq
def block4981n1661 := block4981n830 + (block5811n831 <<< 10756800)
theorem block4981n1661eq : catRows 12960 (row 10 36 36 P) 1661 4981 = block4981n1661 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 831 4981 block4981n830 block5811n831 block4981n830eq block5811n831eq
def block3321n3321 := block3321n1660 + (block4981n1661 <<< 21513600)
theorem block3321n3321eq : catRows 12960 (row 10 36 36 P) 3321 3321 = block3321n3321 :=
  PivotSteps.join 12960 (row 10 36 36 P) 1660 1661 3321 block3321n1660 block4981n1661 block3321n1660eq block4981n1661eq
def block0n6642 := block0n3321 + (block3321n3321 <<< 43040160)
theorem block0n6642eq : catRows 12960 (row 10 36 36 P) 6642 0 = block0n6642 :=
  PivotSteps.join 12960 (row 10 36 36 P) 3321 3321 0 block0n3321 block3321n3321 block0n3321eq block3321n3321eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6642n103 := eval% (catRows 12960 (row 10 36 36 P) 103 6642)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6642n103eq : catRows 12960 (row 10 36 36 P) 103 6642 = block6642n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6745n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6745)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6745n104eq : catRows 12960 (row 10 36 36 P) 104 6745 = block6745n104 := by decide +kernel
def block6642n207 := block6642n103 + (block6745n104 <<< 1334880)
theorem block6642n207eq : catRows 12960 (row 10 36 36 P) 207 6642 = block6642n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 6642 block6642n103 block6745n104 block6642n103eq block6745n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6849n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6849)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6849n104eq : catRows 12960 (row 10 36 36 P) 104 6849 = block6849n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6953n104 := eval% (catRows 12960 (row 10 36 36 P) 104 6953)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6953n104eq : catRows 12960 (row 10 36 36 P) 104 6953 = block6953n104 := by decide +kernel
def block6849n208 := block6849n104 + (block6953n104 <<< 1347840)
theorem block6849n208eq : catRows 12960 (row 10 36 36 P) 208 6849 = block6849n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 6849 block6849n104 block6953n104 block6849n104eq block6953n104eq
def block6642n415 := block6642n207 + (block6849n208 <<< 2682720)
theorem block6642n415eq : catRows 12960 (row 10 36 36 P) 415 6642 = block6642n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 6642 block6642n207 block6849n208 block6642n207eq block6849n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7057n103 := eval% (catRows 12960 (row 10 36 36 P) 103 7057)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7057n103eq : catRows 12960 (row 10 36 36 P) 103 7057 = block7057n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7160n104 := eval% (catRows 12960 (row 10 36 36 P) 104 7160)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7160n104eq : catRows 12960 (row 10 36 36 P) 104 7160 = block7160n104 := by decide +kernel
def block7057n207 := block7057n103 + (block7160n104 <<< 1334880)
theorem block7057n207eq : catRows 12960 (row 10 36 36 P) 207 7057 = block7057n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 7057 block7057n103 block7160n104 block7057n103eq block7160n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7264n104 := eval% (catRows 12960 (row 10 36 36 P) 104 7264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7264n104eq : catRows 12960 (row 10 36 36 P) 104 7264 = block7264n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7368n104 := eval% (catRows 12960 (row 10 36 36 P) 104 7368)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7368n104eq : catRows 12960 (row 10 36 36 P) 104 7368 = block7368n104 := by decide +kernel
def block7264n208 := block7264n104 + (block7368n104 <<< 1347840)
theorem block7264n208eq : catRows 12960 (row 10 36 36 P) 208 7264 = block7264n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 7264 block7264n104 block7368n104 block7264n104eq block7368n104eq
def block7057n415 := block7057n207 + (block7264n208 <<< 2682720)
theorem block7057n415eq : catRows 12960 (row 10 36 36 P) 415 7057 = block7057n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 7057 block7057n207 block7264n208 block7057n207eq block7264n208eq
def block6642n830 := block6642n415 + (block7057n415 <<< 5378400)
theorem block6642n830eq : catRows 12960 (row 10 36 36 P) 830 6642 = block6642n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 6642 block6642n415 block7057n415 block6642n415eq block7057n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7472n103 := eval% (catRows 12960 (row 10 36 36 P) 103 7472)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7472n103eq : catRows 12960 (row 10 36 36 P) 103 7472 = block7472n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7575n104 := eval% (catRows 12960 (row 10 36 36 P) 104 7575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7575n104eq : catRows 12960 (row 10 36 36 P) 104 7575 = block7575n104 := by decide +kernel
def block7472n207 := block7472n103 + (block7575n104 <<< 1334880)
theorem block7472n207eq : catRows 12960 (row 10 36 36 P) 207 7472 = block7472n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 7472 block7472n103 block7575n104 block7472n103eq block7575n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7679n104 := eval% (catRows 12960 (row 10 36 36 P) 104 7679)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7679n104eq : catRows 12960 (row 10 36 36 P) 104 7679 = block7679n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7783n104 := eval% (catRows 12960 (row 10 36 36 P) 104 7783)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7783n104eq : catRows 12960 (row 10 36 36 P) 104 7783 = block7783n104 := by decide +kernel
def block7679n208 := block7679n104 + (block7783n104 <<< 1347840)
theorem block7679n208eq : catRows 12960 (row 10 36 36 P) 208 7679 = block7679n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 7679 block7679n104 block7783n104 block7679n104eq block7783n104eq
def block7472n415 := block7472n207 + (block7679n208 <<< 2682720)
theorem block7472n415eq : catRows 12960 (row 10 36 36 P) 415 7472 = block7472n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 7472 block7472n207 block7679n208 block7472n207eq block7679n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7887n103 := eval% (catRows 12960 (row 10 36 36 P) 103 7887)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7887n103eq : catRows 12960 (row 10 36 36 P) 103 7887 = block7887n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7990n104 := eval% (catRows 12960 (row 10 36 36 P) 104 7990)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7990n104eq : catRows 12960 (row 10 36 36 P) 104 7990 = block7990n104 := by decide +kernel
def block7887n207 := block7887n103 + (block7990n104 <<< 1334880)
theorem block7887n207eq : catRows 12960 (row 10 36 36 P) 207 7887 = block7887n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 7887 block7887n103 block7990n104 block7887n103eq block7990n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8094n104 := eval% (catRows 12960 (row 10 36 36 P) 104 8094)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8094n104eq : catRows 12960 (row 10 36 36 P) 104 8094 = block8094n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8198n104 := eval% (catRows 12960 (row 10 36 36 P) 104 8198)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8198n104eq : catRows 12960 (row 10 36 36 P) 104 8198 = block8198n104 := by decide +kernel
def block8094n208 := block8094n104 + (block8198n104 <<< 1347840)
theorem block8094n208eq : catRows 12960 (row 10 36 36 P) 208 8094 = block8094n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 8094 block8094n104 block8198n104 block8094n104eq block8198n104eq
def block7887n415 := block7887n207 + (block8094n208 <<< 2682720)
theorem block7887n415eq : catRows 12960 (row 10 36 36 P) 415 7887 = block7887n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 7887 block7887n207 block8094n208 block7887n207eq block8094n208eq
def block7472n830 := block7472n415 + (block7887n415 <<< 5378400)
theorem block7472n830eq : catRows 12960 (row 10 36 36 P) 830 7472 = block7472n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 7472 block7472n415 block7887n415 block7472n415eq block7887n415eq
def block6642n1660 := block6642n830 + (block7472n830 <<< 10756800)
theorem block6642n1660eq : catRows 12960 (row 10 36 36 P) 1660 6642 = block6642n1660 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 830 6642 block6642n830 block7472n830 block6642n830eq block7472n830eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8302n103 := eval% (catRows 12960 (row 10 36 36 P) 103 8302)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8302n103eq : catRows 12960 (row 10 36 36 P) 103 8302 = block8302n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8405n104 := eval% (catRows 12960 (row 10 36 36 P) 104 8405)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8405n104eq : catRows 12960 (row 10 36 36 P) 104 8405 = block8405n104 := by decide +kernel
def block8302n207 := block8302n103 + (block8405n104 <<< 1334880)
theorem block8302n207eq : catRows 12960 (row 10 36 36 P) 207 8302 = block8302n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 8302 block8302n103 block8405n104 block8302n103eq block8405n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8509n104 := eval% (catRows 12960 (row 10 36 36 P) 104 8509)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8509n104eq : catRows 12960 (row 10 36 36 P) 104 8509 = block8509n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8613n104 := eval% (catRows 12960 (row 10 36 36 P) 104 8613)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8613n104eq : catRows 12960 (row 10 36 36 P) 104 8613 = block8613n104 := by decide +kernel
def block8509n208 := block8509n104 + (block8613n104 <<< 1347840)
theorem block8509n208eq : catRows 12960 (row 10 36 36 P) 208 8509 = block8509n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 8509 block8509n104 block8613n104 block8509n104eq block8613n104eq
def block8302n415 := block8302n207 + (block8509n208 <<< 2682720)
theorem block8302n415eq : catRows 12960 (row 10 36 36 P) 415 8302 = block8302n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 8302 block8302n207 block8509n208 block8302n207eq block8509n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8717n103 := eval% (catRows 12960 (row 10 36 36 P) 103 8717)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8717n103eq : catRows 12960 (row 10 36 36 P) 103 8717 = block8717n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8820n104 := eval% (catRows 12960 (row 10 36 36 P) 104 8820)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8820n104eq : catRows 12960 (row 10 36 36 P) 104 8820 = block8820n104 := by decide +kernel
def block8717n207 := block8717n103 + (block8820n104 <<< 1334880)
theorem block8717n207eq : catRows 12960 (row 10 36 36 P) 207 8717 = block8717n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 8717 block8717n103 block8820n104 block8717n103eq block8820n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8924n104 := eval% (catRows 12960 (row 10 36 36 P) 104 8924)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8924n104eq : catRows 12960 (row 10 36 36 P) 104 8924 = block8924n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9028n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9028)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9028n104eq : catRows 12960 (row 10 36 36 P) 104 9028 = block9028n104 := by decide +kernel
def block8924n208 := block8924n104 + (block9028n104 <<< 1347840)
theorem block8924n208eq : catRows 12960 (row 10 36 36 P) 208 8924 = block8924n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 8924 block8924n104 block9028n104 block8924n104eq block9028n104eq
def block8717n415 := block8717n207 + (block8924n208 <<< 2682720)
theorem block8717n415eq : catRows 12960 (row 10 36 36 P) 415 8717 = block8717n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 8717 block8717n207 block8924n208 block8717n207eq block8924n208eq
def block8302n830 := block8302n415 + (block8717n415 <<< 5378400)
theorem block8302n830eq : catRows 12960 (row 10 36 36 P) 830 8302 = block8302n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 8302 block8302n415 block8717n415 block8302n415eq block8717n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9132n103 := eval% (catRows 12960 (row 10 36 36 P) 103 9132)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9132n103eq : catRows 12960 (row 10 36 36 P) 103 9132 = block9132n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9235n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9235)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9235n104eq : catRows 12960 (row 10 36 36 P) 104 9235 = block9235n104 := by decide +kernel
def block9132n207 := block9132n103 + (block9235n104 <<< 1334880)
theorem block9132n207eq : catRows 12960 (row 10 36 36 P) 207 9132 = block9132n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 9132 block9132n103 block9235n104 block9132n103eq block9235n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9339n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9339)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9339n104eq : catRows 12960 (row 10 36 36 P) 104 9339 = block9339n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9443n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9443)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9443n104eq : catRows 12960 (row 10 36 36 P) 104 9443 = block9443n104 := by decide +kernel
def block9339n208 := block9339n104 + (block9443n104 <<< 1347840)
theorem block9339n208eq : catRows 12960 (row 10 36 36 P) 208 9339 = block9339n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 9339 block9339n104 block9443n104 block9339n104eq block9443n104eq
def block9132n415 := block9132n207 + (block9339n208 <<< 2682720)
theorem block9132n415eq : catRows 12960 (row 10 36 36 P) 415 9132 = block9132n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 9132 block9132n207 block9339n208 block9132n207eq block9339n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9547n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9547)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9547n104eq : catRows 12960 (row 10 36 36 P) 104 9547 = block9547n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9651n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9651)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9651n104eq : catRows 12960 (row 10 36 36 P) 104 9651 = block9651n104 := by decide +kernel
def block9547n208 := block9547n104 + (block9651n104 <<< 1347840)
theorem block9547n208eq : catRows 12960 (row 10 36 36 P) 208 9547 = block9547n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 9547 block9547n104 block9651n104 block9547n104eq block9651n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9755n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9755n104eq : catRows 12960 (row 10 36 36 P) 104 9755 = block9755n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9859n104 := eval% (catRows 12960 (row 10 36 36 P) 104 9859)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9859n104eq : catRows 12960 (row 10 36 36 P) 104 9859 = block9859n104 := by decide +kernel
def block9755n208 := block9755n104 + (block9859n104 <<< 1347840)
theorem block9755n208eq : catRows 12960 (row 10 36 36 P) 208 9755 = block9755n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 9755 block9755n104 block9859n104 block9755n104eq block9859n104eq
def block9547n416 := block9547n208 + (block9755n208 <<< 2695680)
theorem block9547n416eq : catRows 12960 (row 10 36 36 P) 416 9547 = block9547n416 :=
  PivotSteps.join 12960 (row 10 36 36 P) 208 208 9547 block9547n208 block9755n208 block9547n208eq block9755n208eq
def block9132n831 := block9132n415 + (block9547n416 <<< 5378400)
theorem block9132n831eq : catRows 12960 (row 10 36 36 P) 831 9132 = block9132n831 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 416 9132 block9132n415 block9547n416 block9132n415eq block9547n416eq
def block8302n1661 := block8302n830 + (block9132n831 <<< 10756800)
theorem block8302n1661eq : catRows 12960 (row 10 36 36 P) 1661 8302 = block8302n1661 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 831 8302 block8302n830 block9132n831 block8302n830eq block9132n831eq
def block6642n3321 := block6642n1660 + (block8302n1661 <<< 21513600)
theorem block6642n3321eq : catRows 12960 (row 10 36 36 P) 3321 6642 = block6642n3321 :=
  PivotSteps.join 12960 (row 10 36 36 P) 1660 1661 6642 block6642n1660 block8302n1661 block6642n1660eq block8302n1661eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9963n103 := eval% (catRows 12960 (row 10 36 36 P) 103 9963)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9963n103eq : catRows 12960 (row 10 36 36 P) 103 9963 = block9963n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10066n104 := eval% (catRows 12960 (row 10 36 36 P) 104 10066)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10066n104eq : catRows 12960 (row 10 36 36 P) 104 10066 = block10066n104 := by decide +kernel
def block9963n207 := block9963n103 + (block10066n104 <<< 1334880)
theorem block9963n207eq : catRows 12960 (row 10 36 36 P) 207 9963 = block9963n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 9963 block9963n103 block10066n104 block9963n103eq block10066n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10170n104 := eval% (catRows 12960 (row 10 36 36 P) 104 10170)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10170n104eq : catRows 12960 (row 10 36 36 P) 104 10170 = block10170n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10274n104 := eval% (catRows 12960 (row 10 36 36 P) 104 10274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10274n104eq : catRows 12960 (row 10 36 36 P) 104 10274 = block10274n104 := by decide +kernel
def block10170n208 := block10170n104 + (block10274n104 <<< 1347840)
theorem block10170n208eq : catRows 12960 (row 10 36 36 P) 208 10170 = block10170n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 10170 block10170n104 block10274n104 block10170n104eq block10274n104eq
def block9963n415 := block9963n207 + (block10170n208 <<< 2682720)
theorem block9963n415eq : catRows 12960 (row 10 36 36 P) 415 9963 = block9963n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 9963 block9963n207 block10170n208 block9963n207eq block10170n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10378n103 := eval% (catRows 12960 (row 10 36 36 P) 103 10378)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10378n103eq : catRows 12960 (row 10 36 36 P) 103 10378 = block10378n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10481n104 := eval% (catRows 12960 (row 10 36 36 P) 104 10481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10481n104eq : catRows 12960 (row 10 36 36 P) 104 10481 = block10481n104 := by decide +kernel
def block10378n207 := block10378n103 + (block10481n104 <<< 1334880)
theorem block10378n207eq : catRows 12960 (row 10 36 36 P) 207 10378 = block10378n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 10378 block10378n103 block10481n104 block10378n103eq block10481n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10585n104 := eval% (catRows 12960 (row 10 36 36 P) 104 10585)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10585n104eq : catRows 12960 (row 10 36 36 P) 104 10585 = block10585n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10689n104 := eval% (catRows 12960 (row 10 36 36 P) 104 10689)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10689n104eq : catRows 12960 (row 10 36 36 P) 104 10689 = block10689n104 := by decide +kernel
def block10585n208 := block10585n104 + (block10689n104 <<< 1347840)
theorem block10585n208eq : catRows 12960 (row 10 36 36 P) 208 10585 = block10585n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 10585 block10585n104 block10689n104 block10585n104eq block10689n104eq
def block10378n415 := block10378n207 + (block10585n208 <<< 2682720)
theorem block10378n415eq : catRows 12960 (row 10 36 36 P) 415 10378 = block10378n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 10378 block10378n207 block10585n208 block10378n207eq block10585n208eq
def block9963n830 := block9963n415 + (block10378n415 <<< 5378400)
theorem block9963n830eq : catRows 12960 (row 10 36 36 P) 830 9963 = block9963n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 9963 block9963n415 block10378n415 block9963n415eq block10378n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10793n103 := eval% (catRows 12960 (row 10 36 36 P) 103 10793)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10793n103eq : catRows 12960 (row 10 36 36 P) 103 10793 = block10793n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10896n104 := eval% (catRows 12960 (row 10 36 36 P) 104 10896)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10896n104eq : catRows 12960 (row 10 36 36 P) 104 10896 = block10896n104 := by decide +kernel
def block10793n207 := block10793n103 + (block10896n104 <<< 1334880)
theorem block10793n207eq : catRows 12960 (row 10 36 36 P) 207 10793 = block10793n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 10793 block10793n103 block10896n104 block10793n103eq block10896n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11000n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11000)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11000n104eq : catRows 12960 (row 10 36 36 P) 104 11000 = block11000n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11104n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11104)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11104n104eq : catRows 12960 (row 10 36 36 P) 104 11104 = block11104n104 := by decide +kernel
def block11000n208 := block11000n104 + (block11104n104 <<< 1347840)
theorem block11000n208eq : catRows 12960 (row 10 36 36 P) 208 11000 = block11000n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 11000 block11000n104 block11104n104 block11000n104eq block11104n104eq
def block10793n415 := block10793n207 + (block11000n208 <<< 2682720)
theorem block10793n415eq : catRows 12960 (row 10 36 36 P) 415 10793 = block10793n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 10793 block10793n207 block11000n208 block10793n207eq block11000n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11208n103 := eval% (catRows 12960 (row 10 36 36 P) 103 11208)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11208n103eq : catRows 12960 (row 10 36 36 P) 103 11208 = block11208n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11311n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11311)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11311n104eq : catRows 12960 (row 10 36 36 P) 104 11311 = block11311n104 := by decide +kernel
def block11208n207 := block11208n103 + (block11311n104 <<< 1334880)
theorem block11208n207eq : catRows 12960 (row 10 36 36 P) 207 11208 = block11208n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 11208 block11208n103 block11311n104 block11208n103eq block11311n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11415n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11415)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11415n104eq : catRows 12960 (row 10 36 36 P) 104 11415 = block11415n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11519n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11519)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11519n104eq : catRows 12960 (row 10 36 36 P) 104 11519 = block11519n104 := by decide +kernel
def block11415n208 := block11415n104 + (block11519n104 <<< 1347840)
theorem block11415n208eq : catRows 12960 (row 10 36 36 P) 208 11415 = block11415n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 11415 block11415n104 block11519n104 block11415n104eq block11519n104eq
def block11208n415 := block11208n207 + (block11415n208 <<< 2682720)
theorem block11208n415eq : catRows 12960 (row 10 36 36 P) 415 11208 = block11208n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 11208 block11208n207 block11415n208 block11208n207eq block11415n208eq
def block10793n830 := block10793n415 + (block11208n415 <<< 5378400)
theorem block10793n830eq : catRows 12960 (row 10 36 36 P) 830 10793 = block10793n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 10793 block10793n415 block11208n415 block10793n415eq block11208n415eq
def block9963n1660 := block9963n830 + (block10793n830 <<< 10756800)
theorem block9963n1660eq : catRows 12960 (row 10 36 36 P) 1660 9963 = block9963n1660 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 830 9963 block9963n830 block10793n830 block9963n830eq block10793n830eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11623n103 := eval% (catRows 12960 (row 10 36 36 P) 103 11623)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11623n103eq : catRows 12960 (row 10 36 36 P) 103 11623 = block11623n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11726n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11726)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11726n104eq : catRows 12960 (row 10 36 36 P) 104 11726 = block11726n104 := by decide +kernel
def block11623n207 := block11623n103 + (block11726n104 <<< 1334880)
theorem block11623n207eq : catRows 12960 (row 10 36 36 P) 207 11623 = block11623n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 11623 block11623n103 block11726n104 block11623n103eq block11726n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11830n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11830)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11830n104eq : catRows 12960 (row 10 36 36 P) 104 11830 = block11830n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11934n104 := eval% (catRows 12960 (row 10 36 36 P) 104 11934)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11934n104eq : catRows 12960 (row 10 36 36 P) 104 11934 = block11934n104 := by decide +kernel
def block11830n208 := block11830n104 + (block11934n104 <<< 1347840)
theorem block11830n208eq : catRows 12960 (row 10 36 36 P) 208 11830 = block11830n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 11830 block11830n104 block11934n104 block11830n104eq block11934n104eq
def block11623n415 := block11623n207 + (block11830n208 <<< 2682720)
theorem block11623n415eq : catRows 12960 (row 10 36 36 P) 415 11623 = block11623n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 11623 block11623n207 block11830n208 block11623n207eq block11830n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12038n103 := eval% (catRows 12960 (row 10 36 36 P) 103 12038)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12038n103eq : catRows 12960 (row 10 36 36 P) 103 12038 = block12038n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12141n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12141)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12141n104eq : catRows 12960 (row 10 36 36 P) 104 12141 = block12141n104 := by decide +kernel
def block12038n207 := block12038n103 + (block12141n104 <<< 1334880)
theorem block12038n207eq : catRows 12960 (row 10 36 36 P) 207 12038 = block12038n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 12038 block12038n103 block12141n104 block12038n103eq block12141n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12245n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12245)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12245n104eq : catRows 12960 (row 10 36 36 P) 104 12245 = block12245n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12349n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12349)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12349n104eq : catRows 12960 (row 10 36 36 P) 104 12349 = block12349n104 := by decide +kernel
def block12245n208 := block12245n104 + (block12349n104 <<< 1347840)
theorem block12245n208eq : catRows 12960 (row 10 36 36 P) 208 12245 = block12245n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 12245 block12245n104 block12349n104 block12245n104eq block12349n104eq
def block12038n415 := block12038n207 + (block12245n208 <<< 2682720)
theorem block12038n415eq : catRows 12960 (row 10 36 36 P) 415 12038 = block12038n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 12038 block12038n207 block12245n208 block12038n207eq block12245n208eq
def block11623n830 := block11623n415 + (block12038n415 <<< 5378400)
theorem block11623n830eq : catRows 12960 (row 10 36 36 P) 830 11623 = block11623n830 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 415 11623 block11623n415 block12038n415 block11623n415eq block12038n415eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12453n103 := eval% (catRows 12960 (row 10 36 36 P) 103 12453)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12453n103eq : catRows 12960 (row 10 36 36 P) 103 12453 = block12453n103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12556n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12556)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12556n104eq : catRows 12960 (row 10 36 36 P) 104 12556 = block12556n104 := by decide +kernel
def block12453n207 := block12453n103 + (block12556n104 <<< 1334880)
theorem block12453n207eq : catRows 12960 (row 10 36 36 P) 207 12453 = block12453n207 :=
  PivotSteps.join 12960 (row 10 36 36 P) 103 104 12453 block12453n103 block12556n104 block12453n103eq block12556n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12660n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12660)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12660n104eq : catRows 12960 (row 10 36 36 P) 104 12660 = block12660n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12764n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12764)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12764n104eq : catRows 12960 (row 10 36 36 P) 104 12764 = block12764n104 := by decide +kernel
def block12660n208 := block12660n104 + (block12764n104 <<< 1347840)
theorem block12660n208eq : catRows 12960 (row 10 36 36 P) 208 12660 = block12660n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 12660 block12660n104 block12764n104 block12660n104eq block12764n104eq
def block12453n415 := block12453n207 + (block12660n208 <<< 2682720)
theorem block12453n415eq : catRows 12960 (row 10 36 36 P) 415 12453 = block12453n415 :=
  PivotSteps.join 12960 (row 10 36 36 P) 207 208 12453 block12453n207 block12660n208 block12453n207eq block12660n208eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12868n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12868)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12868n104eq : catRows 12960 (row 10 36 36 P) 104 12868 = block12868n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12972n104 := eval% (catRows 12960 (row 10 36 36 P) 104 12972)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12972n104eq : catRows 12960 (row 10 36 36 P) 104 12972 = block12972n104 := by decide +kernel
def block12868n208 := block12868n104 + (block12972n104 <<< 1347840)
theorem block12868n208eq : catRows 12960 (row 10 36 36 P) 208 12868 = block12868n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 12868 block12868n104 block12972n104 block12868n104eq block12972n104eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13076n104 := eval% (catRows 12960 (row 10 36 36 P) 104 13076)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13076n104eq : catRows 12960 (row 10 36 36 P) 104 13076 = block13076n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13180n104 := eval% (catRows 12960 (row 10 36 36 P) 104 13180)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13180n104eq : catRows 12960 (row 10 36 36 P) 104 13180 = block13180n104 := by decide +kernel
def block13076n208 := block13076n104 + (block13180n104 <<< 1347840)
theorem block13076n208eq : catRows 12960 (row 10 36 36 P) 208 13076 = block13076n208 :=
  PivotSteps.join 12960 (row 10 36 36 P) 104 104 13076 block13076n104 block13180n104 block13076n104eq block13180n104eq
def block12868n416 := block12868n208 + (block13076n208 <<< 2695680)
theorem block12868n416eq : catRows 12960 (row 10 36 36 P) 416 12868 = block12868n416 :=
  PivotSteps.join 12960 (row 10 36 36 P) 208 208 12868 block12868n208 block13076n208 block12868n208eq block13076n208eq
def block12453n831 := block12453n415 + (block12868n416 <<< 5378400)
theorem block12453n831eq : catRows 12960 (row 10 36 36 P) 831 12453 = block12453n831 :=
  PivotSteps.join 12960 (row 10 36 36 P) 415 416 12453 block12453n415 block12868n416 block12453n415eq block12868n416eq
def block11623n1661 := block11623n830 + (block12453n831 <<< 10756800)
theorem block11623n1661eq : catRows 12960 (row 10 36 36 P) 1661 11623 = block11623n1661 :=
  PivotSteps.join 12960 (row 10 36 36 P) 830 831 11623 block11623n830 block12453n831 block11623n830eq block12453n831eq
def block9963n3321 := block9963n1660 + (block11623n1661 <<< 21513600)
theorem block9963n3321eq : catRows 12960 (row 10 36 36 P) 3321 9963 = block9963n3321 :=
  PivotSteps.join 12960 (row 10 36 36 P) 1660 1661 9963 block9963n1660 block11623n1661 block9963n1660eq block11623n1661eq
def block6642n6642 := block6642n3321 + (block9963n3321 <<< 43040160)
theorem block6642n6642eq : catRows 12960 (row 10 36 36 P) 6642 6642 = block6642n6642 :=
  PivotSteps.join 12960 (row 10 36 36 P) 3321 3321 6642 block6642n3321 block9963n3321 block6642n3321eq block9963n3321eq
def block0n13284 := block0n6642 + (block6642n6642 <<< 86080320)
theorem block0n13284eq : catRows 12960 (row 10 36 36 P) 13284 0 = block0n13284 :=
  PivotSteps.join 12960 (row 10 36 36 P) 6642 6642 0 block0n6642 block6642n6642 block0n6642eq block6642n6642eq
def initialWord := block0n13284
theorem initialEq : catRows 12960 (row 10 36 36 P) 13284 0 = initialWord := block0n13284eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 12960 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 12960 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 12960 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 12960 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 12960 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 12960 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 12960 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 12960 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 12960 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 12960 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 12960 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 12960 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 12960 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 12960 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 12960 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 12960 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 12960 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 12960 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 12960 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 12960 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 12960 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 12960 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 12960 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 12960 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 12960 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 12960 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 12960 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 12960 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 12960 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 12960 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 12960 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 12960 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 12960 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 12960 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 12960 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 12960 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 12960 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 12960 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 12960 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 12960 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 12960 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 12960 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 12960 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 12960 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 12960 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 12960 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 12960 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 12960 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 12960 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 12960 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 12960 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 12960 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 12960 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 12960 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 12960 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 12960 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 12960 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 12960 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 12960 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 12960 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 12960 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 12960 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 12960 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 12960 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 12960 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 12960 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 12960 mask 11 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 12960 mask 11 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 12960 mask 11 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 12960 mask 11 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 12960 mask 11 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 12960 mask 11 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 12960 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 12960 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 12960 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 12960 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 12960 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 12960 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 12960 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 12960 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 12960 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 12960 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 12960 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 12960 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 12960 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 12960 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 12960 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 12960 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 12960 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 12960 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 12960 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 12960 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 12960 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 12960 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 12960 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 12960 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 12960 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 12960 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 12960 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 12960 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 12960 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 12960 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 12960 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 12960 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 12960 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 12960 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 12960 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 12960 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 12960 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 12960 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 12960 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 12960 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 12960 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 12960 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 12960 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 12960 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 12960 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 12960 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 12960 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 12960 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 12960 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 12960 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 12960 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 12960 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 12960 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 12960 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 12960 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 12960 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 12960 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 12960 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 12960 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 12960 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 12960 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 12960 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 12960 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 12960 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 12960 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 12960 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 12960 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 12960 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 12960 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 12960 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 12960 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 12960 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 12960 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 12960 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 12960 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 12960 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 12960 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 12960 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 12960 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 12960 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 12960 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 12960 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 12960 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 12960 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 12960 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 12960 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 12960 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 12960 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 12960 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 12960 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 12960 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 12960 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 12960 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 12960 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 12960 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 12960 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 12960 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 12960 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 12960 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 12960 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 12960 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 12960 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 12960 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 12960 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 12960 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 12960 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 12960 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 12960 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 12960 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 12960 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 12960 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 12960 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 12960 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 12960 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 12960 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 12960 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 12960 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 12960 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 12960 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 12960 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 12960 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 12960 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 12960 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 12960 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 12960 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 12960 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 12960 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 12960 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 12960 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 12960 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 12960 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 12960 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 12960 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 12960 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 12960 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 12960 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 12960 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 12960 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 12960 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 12960 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 12960 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 12960 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 12960 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 12960 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 12960 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 12960 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 12960 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 12960 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 12960 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 12960 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 12960 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 12960 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 12960 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 12960 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 12960 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 12960 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 12960 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 12960 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 12960 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 12960 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 12960 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 12960 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 12960 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 12960 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 12960 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 12960 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 12960 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 12960 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 12960 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 12960 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 12960 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 12960 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 12960 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 12960 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 12960 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 12960 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 12960 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 12960 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 12960 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 12960 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 12960 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 12960 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 12960 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 12960 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 12960 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 12960 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 12960 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 12960 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 12960 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 12960 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 12960 mask 12 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 12960 mask 12 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 12960 mask 12 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 12960 mask 12 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 12960 mask 12 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 12960 mask 12 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 12960 mask 12 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 12960 mask 12 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 12960 mask 12 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 12960 mask 12 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 12960 mask 12 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 12960 mask 12 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 12960 mask 12 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 12960 mask 12 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 12960 mask 12 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 12960 mask 12 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 12960 mask 12 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 12960 mask 12 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 12960 mask 12 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 12960 mask 12 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 12960 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 12960 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 12960 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 12960 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 12960 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 12960 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 12960 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 12960 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 12960 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 12960 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 12960 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 12960 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 12960 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 12960 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 12960 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 12960 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 12960 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 12960 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 12960 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 12960 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 12960 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 12960 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 12960 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 12960 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 12960 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 12960 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 12960 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 12960 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 12960 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 12960 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 12960 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 12960 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 12960 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 12960 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 12960 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 12960 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 12960 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 12960 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 12960 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 12960 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 12960 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 12960 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 12960 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 12960 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 12960 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 12960 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 12960 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 12960 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 12960 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 12960 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 12960 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 12960 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 12960 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 12960 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 12960 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 12960 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 12960 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 12960 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 12960 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 12960 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 12960 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 12960 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 12960 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 12960 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 12960 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 12960 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 12960 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 12960 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 12960 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 12960 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 12960 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 12960 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 12960 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 12960 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 12960 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 12960 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 12960 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 12960 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 12960 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 12960 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 12960 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 12960 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 12960 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 12960 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 12960 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 12960 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 12960 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 12960 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 12960 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 12960 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 12960 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 12960 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 12960 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 12960 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 12960 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 12960 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 12960 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 12960 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 12960 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 12960 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 12960 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 12960 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 12960 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 12960 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 12960 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 12960 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 12960 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 12960 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 12960 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 12960 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 12960 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 12960 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 12960 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 12960 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 12960 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 12960 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 12960 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 12960 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 12960 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 12960 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 12960 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 12960 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 12960 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 12960 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 12960 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 12960 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 12960 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 12960 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 12960 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 12960 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 12960 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 12960 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 12960 mask 13 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 12960 mask 13 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 12960 mask 13 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 12960 mask 13 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 12960 mask 13 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 12960 mask 13 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 12960 mask 13 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 12960 mask 13 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 12960 mask 13 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 12960 mask 13 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 12960 mask 13 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 12960 mask 13 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 12960 mask 13 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 12960 mask 13 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 12960 mask 13 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 12960 mask 13 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 12960 mask 13 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 12960 mask 13 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 12960 mask 13 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 12960 mask 13 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 12960 mask 13 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 12960 mask 13 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 12960 mask 13 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 12960 mask 13 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 12960 mask 13 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 12960 mask 13 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 12960 mask 13 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 12960 mask 13 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 12960 mask 13 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 12960 mask 13 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 12960 mask 13 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 12960 mask 13 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 12960 mask 13 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 12960 mask 13 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 12960 mask 13 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 12960 mask 13 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 12960 mask 13 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 12960 mask 13 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 12960 mask 13 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 12960 mask 13 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 12960 mask 13 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 12960 mask 13 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 12960 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 12960 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 12960 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 12960 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 12960 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 12960 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 12960 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 12960 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 12960 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 12960 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 12960 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 12960 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 12960 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 12960 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 12960 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 12960 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 12960 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 12960 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 12960 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 12960 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 12960 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 12960 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 12960 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 12960 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 12960 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 12960 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 12960 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 12960 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 12960 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 12960 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 12960 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 12960 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 12960 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 12960 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 12960 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 12960 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 12960 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 12960 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 12960 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 12960 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 12960 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 12960 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 12960 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 12960 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 12960 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 12960 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 12960 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 12960 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 12960 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 12960 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 12960 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 12960 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 12960 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 12960 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 12960 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 12960 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 12960 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 12960 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 12960 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 12960 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 12960 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 12960 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 12960 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 12960 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 12960 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 12960 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 12960 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 12960 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 12960 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 12960 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 12960 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 12960 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 12960 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 12960 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 12960 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 12960 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 12960 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 12960 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 12960 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 12960 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 12960 mask 14 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 12960 mask 14 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 12960 mask 14 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 12960 mask 14 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 12960 mask 14 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 12960 mask 14 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 12960 mask 14 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 12960 mask 14 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 12960 mask 14 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 12960 mask 14 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 12960 mask 14 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 12960 mask 14 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 12960 mask 14 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 12960 mask 14 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 12960 mask 14 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 12960 mask 14 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 12960 mask 14 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 12960 mask 14 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 12960 mask 14 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 12960 mask 14 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 12960 mask 14 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 12960 mask 14 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 12960 mask 14 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 12960 mask 14 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 12960 mask 14 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 12960 mask 14 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 12960 mask 14 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 12960 mask 14 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 12960 mask 14 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 12960 mask 14 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 12960 mask 14 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 12960 mask 14 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 12960 mask 14 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 12960 mask 14 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 12960 mask 14 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 12960 mask 14 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 12960 mask 14 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 12960 mask 14 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 12960 mask 14 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 12960 mask 14 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 12960 mask 14 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 12960 mask 14 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 12960 mask 14 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 12960 mask 14 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 12960 mask 14 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 12960 mask 14 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 12960 mask 14 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 12960 mask 14 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 12960 mask 14 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 12960 mask 14 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 12960 mask 14 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 12960 mask 14 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 12960 mask 14 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 12960 mask 14 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 12960 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 12960 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 12960 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 12960 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 12960 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 12960 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 12960 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 12960 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 12960 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 12960 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 12960 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 12960 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 12960 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 12960 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 12960 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 12960 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 12960 mask 14 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 12960 mask 14 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 12960 mask 14 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 12960 mask 14 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 12960 mask 14 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 12960 mask 14 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 12960 mask 14 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 12960 mask 14 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 12960 mask 14 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 12960 mask 14 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 12960 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 12960 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 12960 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 12960 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 12960 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 12960 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 12960 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 12960 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 12960 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 12960 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 12960 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 12960 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 12960 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 12960 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 12960 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 12960 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 12960 mask 15 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 12960 mask 15 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 12960 mask 15 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 12960 mask 15 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 12960 mask 15 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 12960 mask 15 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 12960 mask 15 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 12960 mask 15 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 12960 mask 15 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 12960 mask 15 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 12960 mask 15 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 12960 mask 15 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 12960 mask 15 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 12960 mask 15 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 12960 mask 15 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 12960 mask 15 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 12960 mask 15 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 12960 mask 15 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 12960 mask 15 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 12960 mask 15 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 12960 mask 15 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 12960 mask 15 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 12960 mask 15 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 12960 mask 15 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 12960 mask 15 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 12960 mask 15 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 12960 mask 15 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 12960 mask 15 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 12960 mask 15 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 12960 mask 15 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 12960 mask 15 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 12960 mask 15 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 12960 mask 15 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 12960 mask 15 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 12960 mask 15 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 12960 mask 15 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 12960 mask 15 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 12960 mask 15 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 12960 mask 15 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 12960 mask 15 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 12960 mask 15 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 12960 mask 15 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 12960 mask 15 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 12960 mask 15 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 12960 mask 15 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 12960 mask 15 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 12960 mask 15 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 12960 mask 15 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 12960 mask 15 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 12960 mask 15 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 12960 mask 15 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 12960 mask 15 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 12960 mask 15 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 12960 mask 15 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 12960 mask 15 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 12960 mask 15 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 12960 mask 15 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 12960 mask 15 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 12960 mask 15 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 12960 mask 15 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 12960 mask 15 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 12960 mask 15 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 12960 mask 15 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 12960 mask 15 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 12960 mask 15 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 12960 mask 15 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 12960 mask 15 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 12960 mask 15 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 12960 mask 15 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 12960 mask 15 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 12960 mask 15 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 12960 mask 15 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 12960 mask 15 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 12960 mask 15 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 12960 mask 15 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 12960 mask 15 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 12960 mask 15 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 12960 mask 15 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 12960 mask 15 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 12960 mask 15 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 12960 mask 16 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 12960 mask 16 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 12960 mask 16 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 12960 mask 16 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 12960 mask 16 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 12960 mask 16 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 12960 mask 16 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 12960 mask 16 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 12960 mask 16 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 12960 mask 16 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 12960 mask 16 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 12960 mask 16 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 12960 mask 16 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 12960 mask 16 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 12960 mask 16 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 12960 mask 16 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 12960 mask 16 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 12960 mask 16 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 12960 mask 16 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 12960 mask 16 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 12960 mask 16 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 12960 mask 16 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 12960 mask 16 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 12960 mask 16 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 12960 mask 16 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 12960 mask 16 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 12960 mask 16 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 12960 mask 16 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 12960 mask 16 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 12960 mask 16 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 12960 mask 16 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 12960 mask 16 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 12960 mask 16 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 12960 mask 16 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 12960 mask 16 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 12960 mask 16 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 12960 mask 16 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 12960 mask 16 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 12960 mask 16 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 12960 mask 16 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 12960 mask 16 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 12960 mask 16 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 12960 mask 16 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 12960 mask 16 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 12960 mask 16 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 12960 mask 16 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 12960 mask 16 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 12960 mask 16 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 12960 mask 16 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 12960 mask 16 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 12960 mask 16 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 12960 mask 16 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 12960 mask 16 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 12960 mask 16 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 12960 mask 16 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 12960 mask 16 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 12960 mask 16 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 12960 mask 16 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 12960 mask 16 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 12960 mask 16 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 12960 mask 16 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 12960 mask 16 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 12960 mask 16 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 12960 mask 16 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 12960 mask 16 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 12960 mask 16 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 12960 mask 17 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 12960 mask 17 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 12960 mask 17 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 12960 mask 17 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 12960 mask 17 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 12960 mask 17 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 12960 mask 17 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 12960 mask 17 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 12960 mask 17 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 12960 mask 17 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 12960 mask 17 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 12960 mask 17 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 12960 mask 17 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 12960 mask 17 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 12960 mask 17 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 12960 mask 17 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 12960 mask 17 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 12960 mask 17 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 12960 mask 17 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 12960 mask 17 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 12960 mask 17 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 12960 mask 17 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 12960 mask 17 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 12960 mask 17 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 12960 mask 17 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 12960 mask 17 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 12960 mask 17 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 12960 mask 17 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 12960 mask 17 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 12960 mask 17 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 12960 mask 17 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 12960 mask 17 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 12960 mask 17 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 12960 mask 17 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 12960 mask 17 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 12960 mask 17 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 12960 mask 17 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 12960 mask 17 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 12960 mask 17 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 12960 mask 17 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 12960 mask 17 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 12960 mask 17 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 12960 mask 17 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 12960 mask 17 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 12960 mask 17 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 12960 mask 17 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 12960 mask 17 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 12960 mask 17 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 12960 mask 17 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 12960 mask 17 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 12960 mask 17 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 12960 mask 17 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 12960 mask 17 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 12960 mask 17 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 12960 mask 18 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 12960 mask 18 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 12960 mask 18 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 12960 mask 18 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 12960 mask 18 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 12960 mask 18 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 12960 mask 18 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 12960 mask 18 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 12960 mask 18 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 12960 mask 18 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 12960 mask 18 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 12960 mask 18 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 12960 mask 18 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 12960 mask 18 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 12960 mask 18 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 12960 mask 18 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 12960 mask 18 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 12960 mask 18 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 12960 mask 18 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 12960 mask 18 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 12960 mask 18 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 12960 mask 18 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 12960 mask 18 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 12960 mask 18 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 12960 mask 18 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 12960 mask 18 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 12960 mask 18 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 12960 mask 18 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 12960 mask 18 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 12960 mask 18 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 12960 mask 18 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 12960 mask 18 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 12960 mask 18 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 12960 mask 18 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 12960 mask 18 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 12960 mask 18 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 12960 mask 18 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 12960 mask 18 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 12960 mask 18 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 12960 mask 18 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 12960 mask 18 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 12960 mask 18 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 12960 mask 18 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 12960 mask 18 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 12960 mask 18 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 12960 mask 18 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 12960 mask 19 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 12960 mask 19 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 12960 mask 19 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 12960 mask 19 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 12960 mask 19 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 12960 mask 19 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 12960 mask 19 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 12960 mask 19 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 12960 mask 19 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 12960 mask 19 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 12960 mask 19 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 12960 mask 19 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 12960 mask 19 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 12960 mask 19 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 12960 mask 19 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 12960 mask 19 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 12960 mask 19 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 12960 mask 19 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 12960 mask 19 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 12960 mask 19 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 12960 mask 19 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 12960 mask 19 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 12960 mask 19 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 12960 mask 19 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 12960 mask 19 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 12960 mask 19 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 12960 mask 19 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 12960 mask 19 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 12960 mask 19 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 12960 mask 19 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 12960 mask 19 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 12960 mask 19 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 12960 mask 19 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 12960 mask 19 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 12960 mask 19 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 12960 mask 19 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 12960 mask 19 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 12960 mask 19 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 12960 mask 19 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 12960 mask 19 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 12960 mask 20 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 12960 mask 20 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 12960 mask 20 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 12960 mask 20 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 12960 mask 20 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 12960 mask 20 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 12960 mask 20 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 12960 mask 20 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 12960 mask 20 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 12960 mask 20 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 12960 mask 20 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 12960 mask 20 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 12960 mask 20 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 12960 mask 20 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 12960 mask 20 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 12960 mask 20 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 12960 mask 20 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 12960 mask 20 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 12960 mask 20 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 12960 mask 20 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 12960 mask 20 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 12960 mask 20 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 12960 mask 20 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 12960 mask 20 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 12960 mask 20 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 12960 mask 20 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 12960 mask 20 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 12960 mask 20 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 12960 mask 20 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 12960 mask 20 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 12960 mask 20 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 12960 mask 20 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 12960 mask 20 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 12960 mask 20 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 12960 mask 21 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 12960 mask 21 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 12960 mask 21 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 12960 mask 21 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 12960 mask 21 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 12960 mask 21 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 12960 mask 21 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 12960 mask 21 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 12960 mask 21 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 12960 mask 21 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 12960 mask 21 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 12960 mask 21 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 12960 mask 21 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 12960 mask 21 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 12960 mask 21 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 12960 mask 21 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 12960 mask 21 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 12960 mask 21 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 12960 mask 21 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 12960 mask 21 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 12960 mask 21 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 12960 mask 21 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 12960 mask 21 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 12960 mask 21 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 12960 mask 21 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 12960 mask 21 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 12960 mask 21 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 12960 mask 21 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 12960 mask 21 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 12960 mask 21 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 12960 mask 22 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 12960 mask 22 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 12960 mask 22 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 12960 mask 22 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 12960 mask 22 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 12960 mask 22 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 12960 mask 22 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 12960 mask 22 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 12960 mask 22 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 12960 mask 22 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 12960 mask 22 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 12960 mask 22 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 12960 mask 22 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 12960 mask 22 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 12960 mask 22 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 12960 mask 22 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 12960 mask 22 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 12960 mask 22 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 12960 mask 22 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 12960 mask 22 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 12960 mask 22 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 12960 mask 22 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 12960 mask 22 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 12960 mask 22 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 12960 mask 23 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 12960 mask 23 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 12960 mask 23 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 12960 mask 23 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 12960 mask 23 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 12960 mask 23 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 12960 mask 23 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 12960 mask 23 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 12960 mask 23 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 12960 mask 23 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 12960 mask 23 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 12960 mask 23 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 12960 mask 23 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 12960 mask 23 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 12960 mask 23 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 12960 mask 23 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 12960 mask 23 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 12960 mask 23 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 12960 mask 23 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 12960 mask 23 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 12960 mask 23 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 12960 mask 23 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 12960 mask 23 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 12960 mask 23 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 12960 mask 24 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 12960 mask 24 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 12960 mask 24 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 12960 mask 24 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 12960 mask 24 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 12960 mask 24 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 12960 mask 24 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 12960 mask 24 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 12960 mask 24 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 12960 mask 24 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 12960 mask 24 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 12960 mask 24 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 12960 mask 24 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 12960 mask 24 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 12960 mask 24 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 12960 mask 24 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 12960 mask 24 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 12960 mask 24 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 12960 mask 24 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 12960 mask 24 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 12960 mask 25 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 12960 mask 25 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 12960 mask 25 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 12960 mask 25 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 12960 mask 25 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 12960 mask 25 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 12960 mask 25 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 12960 mask 25 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 12960 mask 25 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 12960 mask 25 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 12960 mask 25 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 12960 mask 25 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 12960 mask 25 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 12960 mask 25 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 12960 mask 25 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 12960 mask 25 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 12960 mask 26 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 12960 mask 26 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 12960 mask 26 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 12960 mask 26 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 12960 mask 26 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 12960 mask 26 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 12960 mask 26 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 12960 mask 26 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 12960 mask 26 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 12960 mask 26 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 12960 mask 26 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 12960 mask 26 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 12960 mask 26 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 12960 mask 26 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 12960 mask 26 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 12960 mask 26 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 12960 mask 27 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 12960 mask 27 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 12960 mask 27 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 12960 mask 27 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 12960 mask 27 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 12960 mask 27 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 12960 mask 27 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 12960 mask 27 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 12960 mask 27 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 12960 mask 27 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 12960 mask 27 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 12960 mask 27 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 12960 mask 27 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 12960 mask 27 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 12960 mask 28 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 12960 mask 28 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 12960 mask 28 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 12960 mask 28 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 12960 mask 28 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 12960 mask 28 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 12960 mask 28 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 12960 mask 28 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 12960 mask 28 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 12960 mask 28 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 12960 mask 28 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 12960 mask 28 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 12960 mask 28 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 12960 mask 28 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 12960 mask 29 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 12960 mask 29 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 12960 mask 29 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 12960 mask 29 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 12960 mask 29 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 12960 mask 29 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 12960 mask 29 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 12960 mask 29 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 12960 mask 29 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 12960 mask 29 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 12960 mask 30 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 12960 mask 30 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 12960 mask 30 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 12960 mask 30 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 12960 mask 30 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 12960 mask 30 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 12960 mask 30 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 12960 mask 30 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 12960 mask 30 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 12960 mask 30 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 12960 mask 31 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 12960 mask 31 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 12960 mask 31 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 12960 mask 31 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 12960 mask 31 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 12960 mask 31 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 12960 mask 31 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 12960 mask 31 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 12960 mask 31 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 12960 mask 31 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 12960 mask 32 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 12960 mask 32 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 12960 mask 32 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 12960 mask 32 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 12960 mask 32 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 12960 mask 32 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 12960 mask 32 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 12960 mask 32 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 12960 mask 33 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 12960 mask 33 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 12960 mask 33 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 12960 mask 33 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 12960 mask 33 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 12960 mask 33 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 12960 mask 33 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 12960 mask 33 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 12960 mask 34 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 12960 mask 34 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 12960 mask 34 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 12960 mask 34 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 12960 mask 34 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 12960 mask 34 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 12960 mask 34 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 12960 mask 34 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 12960 mask 35 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 12960 mask 35 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 12960 mask 35 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 12960 mask 35 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 12960 mask 35 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 12960 mask 35 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 12960 mask 36 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 12960 mask 36 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 12960 mask 36 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 12960 mask 36 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 12960 mask 36 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 12960 mask 36 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 12960 mask 37 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 12960 mask 37 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 12960 mask 37 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 12960 mask 37 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 12960 mask 37 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 12960 mask 37 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 12960 mask 38 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 12960 mask 38 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 12960 mask 38 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 12960 mask 38 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 12960 mask 39 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 12960 mask 39 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 12960 mask 39 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 12960 mask 39 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 12960 mask 39 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 12960 mask 39 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 12960 mask 40 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 12960 mask 40 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 12960 mask 40 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 12960 mask 40 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 12960 mask 41 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 12960 mask 41 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 12960 mask 41 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 12960 mask 41 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 12960 mask 42 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 12960 mask 42 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 12960 mask 42 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 12960 mask 42 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 12960 mask 43 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 12960 mask 43 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 12960 mask 44 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 12960 mask 44 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 12960 mask 44 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 12960 mask 44 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 12960 mask 45 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 12960 mask 45 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 12960 mask 45 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 12960 mask 45 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 12960 mask 46 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 12960 mask 46 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 12960 mask 47 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 12960 mask 47 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 12960 mask 48 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 12960 mask 48 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 12960 mask 48 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 12960 mask 48 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 12960 mask 49 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 12960 mask 49 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 12960 mask 50 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 12960 mask 50 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 12960 mask 51 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 12960 mask 51 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 12960 mask 52 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 12960 mask 52 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 12960 mask 53 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 12960 mask 53 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 12960 mask 54 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 12960 mask 54 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 12960 mask 55 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 12960 mask 55 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 12960 mask 56 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 12960 mask 56 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 12960 mask 58 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 12960 mask 58 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 12960 mask 59 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 12960 mask 59 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 12960 mask 61 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 12960 mask 61 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 12960 mask 62 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 12960 mask 62 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 12960 mask 64 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 12960 mask 64 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 12960 mask 66 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 12960 mask 66 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 12960 mask 68 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 12960 mask 68 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 12960 mask 70 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 12960 mask 70 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 12960 mask 73 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 12960 mask 73 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 12960 mask 76 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 12960 mask 76 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 12960 mask 79 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 12960 mask 79 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 12960 mask 83 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 12960 mask 83 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 12960 mask 87 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 12960 mask 87 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 12960 mask 92 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 12960 mask 92 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 12960 mask 98 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 12960 mask 98 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 12960 mask 105 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 12960 mask 105 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 12960 mask 114 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 12960 mask 114 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 12960 mask 125 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 12960 mask 125 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 12960 mask 141 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 12960 mask 141 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 12960 mask 164 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 12960 mask 164 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 12960 mask 202 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 12960 mask 202 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 12960 mask 283 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 12960 mask 283 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 12960 mask 219 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 12960 mask 219 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 12960 mask 1 z642 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 36 36 162 P 13283 ops=true :=
  PivotSteps.verify_of_pass 10 36 36 162 P 13283 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 12960 mask 10 13273 z0 z1 step0 (PivotSteps.append 12960 mask 10 13263 z1 z2 step1 (PivotSteps.append 12960 mask 10 13253 z2 z3 step2 (PivotSteps.append 12960 mask 10 13243 z3 z4 step3 (PivotSteps.append 12960 mask 10 13233 z4 z5 step4 (PivotSteps.append 12960 mask 10 13223 z5 z6 step5 (PivotSteps.append 12960 mask 10 13213 z6 z7 step6 (PivotSteps.append 12960 mask 10 13203 z7 z8 step7 (PivotSteps.append 12960 mask 10 13193 z8 z9 step8 (PivotSteps.append 12960 mask 10 13183 z9 z10 step9 (PivotSteps.append 12960 mask 10 13173 z10 z11 step10 (PivotSteps.append 12960 mask 10 13163 z11 z12 step11 (PivotSteps.append 12960 mask 10 13153 z12 z13 step12 (PivotSteps.append 12960 mask 10 13143 z13 z14 step13 (PivotSteps.append 12960 mask 10 13133 z14 z15 step14 (PivotSteps.append 12960 mask 10 13123 z15 z16 step15 (PivotSteps.append 12960 mask 10 13113 z16 z17 step16 (PivotSteps.append 12960 mask 10 13103 z17 z18 step17 (PivotSteps.append 12960 mask 10 13093 z18 z19 step18 (PivotSteps.append 12960 mask 10 13083 z19 z20 step19 (PivotSteps.append 12960 mask 10 13073 z20 z21 step20 (PivotSteps.append 12960 mask 10 13063 z21 z22 step21 (PivotSteps.append 12960 mask 10 13053 z22 z23 step22 (PivotSteps.append 12960 mask 10 13043 z23 z24 step23 (PivotSteps.append 12960 mask 10 13033 z24 z25 step24 (PivotSteps.append 12960 mask 10 13023 z25 z26 step25 (PivotSteps.append 12960 mask 10 13013 z26 z27 step26 (PivotSteps.append 12960 mask 10 13003 z27 z28 step27 (PivotSteps.append 12960 mask 10 12993 z28 z29 step28 (PivotSteps.append 12960 mask 10 12983 z29 z30 step29 (PivotSteps.append 12960 mask 10 12973 z30 z31 step30 (PivotSteps.append 12960 mask 10 12963 z31 z32 step31 (PivotSteps.append 12960 mask 10 12953 z32 z33 step32 (PivotSteps.append 12960 mask 11 12942 z33 z34 step33 (PivotSteps.append 12960 mask 11 12931 z34 z35 step34 (PivotSteps.append 12960 mask 11 12920 z35 z36 step35 (PivotSteps.append 12960 mask 11 12909 z36 z37 step36 (PivotSteps.append 12960 mask 11 12898 z37 z38 step37 (PivotSteps.append 12960 mask 11 12887 z38 z39 step38 (PivotSteps.append 12960 mask 11 12876 z39 z40 step39 (PivotSteps.append 12960 mask 11 12865 z40 z41 step40 (PivotSteps.append 12960 mask 11 12854 z41 z42 step41 (PivotSteps.append 12960 mask 11 12843 z42 z43 step42 (PivotSteps.append 12960 mask 11 12832 z43 z44 step43 (PivotSteps.append 12960 mask 11 12821 z44 z45 step44 (PivotSteps.append 12960 mask 11 12810 z45 z46 step45 (PivotSteps.append 12960 mask 11 12799 z46 z47 step46 (PivotSteps.append 12960 mask 11 12788 z47 z48 step47 (PivotSteps.append 12960 mask 11 12777 z48 z49 step48 (PivotSteps.append 12960 mask 11 12766 z49 z50 step49 (PivotSteps.append 12960 mask 11 12755 z50 z51 step50 (PivotSteps.append 12960 mask 11 12744 z51 z52 step51 (PivotSteps.append 12960 mask 11 12733 z52 z53 step52 (PivotSteps.append 12960 mask 11 12722 z53 z54 step53 (PivotSteps.append 12960 mask 11 12711 z54 z55 step54 (PivotSteps.append 12960 mask 11 12700 z55 z56 step55 (PivotSteps.append 12960 mask 11 12689 z56 z57 step56 (PivotSteps.append 12960 mask 11 12678 z57 z58 step57 (PivotSteps.append 12960 mask 11 12667 z58 z59 step58 (PivotSteps.append 12960 mask 11 12656 z59 z60 step59 (PivotSteps.append 12960 mask 11 12645 z60 z61 step60 (PivotSteps.append 12960 mask 11 12634 z61 z62 step61 (PivotSteps.append 12960 mask 11 12623 z62 z63 step62 (PivotSteps.append 12960 mask 11 12612 z63 z64 step63 (PivotSteps.append 12960 mask 11 12601 z64 z65 step64 (PivotSteps.append 12960 mask 11 12590 z65 z66 step65 (PivotSteps.append 12960 mask 11 12579 z66 z67 step66 (PivotSteps.append 12960 mask 11 12568 z67 z68 step67 (PivotSteps.append 12960 mask 11 12557 z68 z69 step68 (PivotSteps.append 12960 mask 11 12546 z69 z70 step69 (PivotSteps.append 12960 mask 11 12535 z70 z71 step70 (PivotSteps.append 12960 mask 11 12524 z71 z72 step71 (PivotSteps.append 12960 mask 11 12513 z72 z73 step72 (PivotSteps.append 12960 mask 11 12502 z73 z74 step73 (PivotSteps.append 12960 mask 11 12491 z74 z75 step74 (PivotSteps.append 12960 mask 11 12480 z75 z76 step75 (PivotSteps.append 12960 mask 11 12469 z76 z77 step76 (PivotSteps.append 12960 mask 11 12458 z77 z78 step77 (PivotSteps.append 12960 mask 11 12447 z78 z79 step78 (PivotSteps.append 12960 mask 11 12436 z79 z80 step79 (PivotSteps.append 12960 mask 11 12425 z80 z81 step80 (PivotSteps.append 12960 mask 11 12414 z81 z82 step81 (PivotSteps.append 12960 mask 11 12403 z82 z83 step82 (PivotSteps.append 12960 mask 11 12392 z83 z84 step83 (PivotSteps.append 12960 mask 11 12381 z84 z85 step84 (PivotSteps.append 12960 mask 11 12370 z85 z86 step85 (PivotSteps.append 12960 mask 11 12359 z86 z87 step86 (PivotSteps.append 12960 mask 11 12348 z87 z88 step87 (PivotSteps.append 12960 mask 11 12337 z88 z89 step88 (PivotSteps.append 12960 mask 11 12326 z89 z90 step89 (PivotSteps.append 12960 mask 11 12315 z90 z91 step90 (PivotSteps.append 12960 mask 11 12304 z91 z92 step91 (PivotSteps.append 12960 mask 11 12293 z92 z93 step92 (PivotSteps.append 12960 mask 11 12282 z93 z94 step93 (PivotSteps.append 12960 mask 11 12271 z94 z95 step94 (PivotSteps.append 12960 mask 11 12260 z95 z96 step95 (PivotSteps.append 12960 mask 11 12249 z96 z97 step96 (PivotSteps.append 12960 mask 11 12238 z97 z98 step97 (PivotSteps.append 12960 mask 11 12227 z98 z99 step98 (PivotSteps.append 12960 mask 11 12216 z99 z100 step99 (PivotSteps.append 12960 mask 11 12205 z100 z101 step100 (PivotSteps.append 12960 mask 11 12194 z101 z102 step101 (PivotSteps.append 12960 mask 11 12183 z102 z103 step102 (PivotSteps.append 12960 mask 11 12172 z103 z104 step103 (PivotSteps.append 12960 mask 11 12161 z104 z105 step104 (PivotSteps.append 12960 mask 11 12150 z105 z106 step105 (PivotSteps.append 12960 mask 11 12139 z106 z107 step106 (PivotSteps.append 12960 mask 11 12128 z107 z108 step107 (PivotSteps.append 12960 mask 11 12117 z108 z109 step108 (PivotSteps.append 12960 mask 11 12106 z109 z110 step109 (PivotSteps.append 12960 mask 11 12095 z110 z111 step110 (PivotSteps.append 12960 mask 11 12084 z111 z112 step111 (PivotSteps.append 12960 mask 11 12073 z112 z113 step112 (PivotSteps.append 12960 mask 11 12062 z113 z114 step113 (PivotSteps.append 12960 mask 11 12051 z114 z115 step114 (PivotSteps.append 12960 mask 11 12040 z115 z116 step115 (PivotSteps.append 12960 mask 11 12029 z116 z117 step116 (PivotSteps.append 12960 mask 11 12018 z117 z118 step117 (PivotSteps.append 12960 mask 11 12007 z118 z119 step118 (PivotSteps.append 12960 mask 11 11996 z119 z120 step119 (PivotSteps.append 12960 mask 11 11985 z120 z121 step120 (PivotSteps.append 12960 mask 11 11974 z121 z122 step121 (PivotSteps.append 12960 mask 11 11963 z122 z123 step122 (PivotSteps.append 12960 mask 11 11952 z123 z124 step123 (PivotSteps.append 12960 mask 11 11941 z124 z125 step124 (PivotSteps.append 12960 mask 11 11930 z125 z126 step125 (PivotSteps.append 12960 mask 11 11919 z126 z127 step126 (PivotSteps.append 12960 mask 11 11908 z127 z128 step127 (PivotSteps.append 12960 mask 11 11897 z128 z129 step128 (PivotSteps.append 12960 mask 11 11886 z129 z130 step129 (PivotSteps.append 12960 mask 11 11875 z130 z131 step130 (PivotSteps.append 12960 mask 12 11863 z131 z132 step131 (PivotSteps.append 12960 mask 12 11851 z132 z133 step132 (PivotSteps.append 12960 mask 12 11839 z133 z134 step133 (PivotSteps.append 12960 mask 12 11827 z134 z135 step134 (PivotSteps.append 12960 mask 12 11815 z135 z136 step135 (PivotSteps.append 12960 mask 12 11803 z136 z137 step136 (PivotSteps.append 12960 mask 12 11791 z137 z138 step137 (PivotSteps.append 12960 mask 12 11779 z138 z139 step138 (PivotSteps.append 12960 mask 12 11767 z139 z140 step139 (PivotSteps.append 12960 mask 12 11755 z140 z141 step140 (PivotSteps.append 12960 mask 12 11743 z141 z142 step141 (PivotSteps.append 12960 mask 12 11731 z142 z143 step142 (PivotSteps.append 12960 mask 12 11719 z143 z144 step143 (PivotSteps.append 12960 mask 12 11707 z144 z145 step144 (PivotSteps.append 12960 mask 12 11695 z145 z146 step145 (PivotSteps.append 12960 mask 12 11683 z146 z147 step146 (PivotSteps.append 12960 mask 12 11671 z147 z148 step147 (PivotSteps.append 12960 mask 12 11659 z148 z149 step148 (PivotSteps.append 12960 mask 12 11647 z149 z150 step149 (PivotSteps.append 12960 mask 12 11635 z150 z151 step150 (PivotSteps.append 12960 mask 12 11623 z151 z152 step151 (PivotSteps.append 12960 mask 12 11611 z152 z153 step152 (PivotSteps.append 12960 mask 12 11599 z153 z154 step153 (PivotSteps.append 12960 mask 12 11587 z154 z155 step154 (PivotSteps.append 12960 mask 12 11575 z155 z156 step155 (PivotSteps.append 12960 mask 12 11563 z156 z157 step156 (PivotSteps.append 12960 mask 12 11551 z157 z158 step157 (PivotSteps.append 12960 mask 12 11539 z158 z159 step158 (PivotSteps.append 12960 mask 12 11527 z159 z160 step159 (PivotSteps.append 12960 mask 12 11515 z160 z161 step160 (PivotSteps.append 12960 mask 12 11503 z161 z162 step161 (PivotSteps.append 12960 mask 12 11491 z162 z163 step162 (PivotSteps.append 12960 mask 12 11479 z163 z164 step163 (PivotSteps.append 12960 mask 12 11467 z164 z165 step164 (PivotSteps.append 12960 mask 12 11455 z165 z166 step165 (PivotSteps.append 12960 mask 12 11443 z166 z167 step166 (PivotSteps.append 12960 mask 12 11431 z167 z168 step167 (PivotSteps.append 12960 mask 12 11419 z168 z169 step168 (PivotSteps.append 12960 mask 12 11407 z169 z170 step169 (PivotSteps.append 12960 mask 12 11395 z170 z171 step170 (PivotSteps.append 12960 mask 12 11383 z171 z172 step171 (PivotSteps.append 12960 mask 12 11371 z172 z173 step172 (PivotSteps.append 12960 mask 12 11359 z173 z174 step173 (PivotSteps.append 12960 mask 12 11347 z174 z175 step174 (PivotSteps.append 12960 mask 12 11335 z175 z176 step175 (PivotSteps.append 12960 mask 12 11323 z176 z177 step176 (PivotSteps.append 12960 mask 12 11311 z177 z178 step177 (PivotSteps.append 12960 mask 12 11299 z178 z179 step178 (PivotSteps.append 12960 mask 12 11287 z179 z180 step179 (PivotSteps.append 12960 mask 12 11275 z180 z181 step180 (PivotSteps.append 12960 mask 12 11263 z181 z182 step181 (PivotSteps.append 12960 mask 12 11251 z182 z183 step182 (PivotSteps.append 12960 mask 12 11239 z183 z184 step183 (PivotSteps.append 12960 mask 12 11227 z184 z185 step184 (PivotSteps.append 12960 mask 12 11215 z185 z186 step185 (PivotSteps.append 12960 mask 12 11203 z186 z187 step186 (PivotSteps.append 12960 mask 12 11191 z187 z188 step187 (PivotSteps.append 12960 mask 12 11179 z188 z189 step188 (PivotSteps.append 12960 mask 12 11167 z189 z190 step189 (PivotSteps.append 12960 mask 12 11155 z190 z191 step190 (PivotSteps.append 12960 mask 12 11143 z191 z192 step191 (PivotSteps.append 12960 mask 12 11131 z192 z193 step192 (PivotSteps.append 12960 mask 12 11119 z193 z194 step193 (PivotSteps.append 12960 mask 12 11107 z194 z195 step194 (PivotSteps.append 12960 mask 12 11095 z195 z196 step195 (PivotSteps.append 12960 mask 12 11083 z196 z197 step196 (PivotSteps.append 12960 mask 12 11071 z197 z198 step197 (PivotSteps.append 12960 mask 12 11059 z198 z199 step198 (PivotSteps.append 12960 mask 12 11047 z199 z200 step199 (PivotSteps.append 12960 mask 12 11035 z200 z201 step200 (PivotSteps.append 12960 mask 12 11023 z201 z202 step201 (PivotSteps.append 12960 mask 12 11011 z202 z203 step202 (PivotSteps.append 12960 mask 12 10999 z203 z204 step203 (PivotSteps.append 12960 mask 12 10987 z204 z205 step204 (PivotSteps.append 12960 mask 12 10975 z205 z206 step205 (PivotSteps.append 12960 mask 12 10963 z206 z207 step206 (PivotSteps.append 12960 mask 13 10950 z207 z208 step207 (PivotSteps.append 12960 mask 13 10937 z208 z209 step208 (PivotSteps.append 12960 mask 13 10924 z209 z210 step209 (PivotSteps.append 12960 mask 13 10911 z210 z211 step210 (PivotSteps.append 12960 mask 13 10898 z211 z212 step211 (PivotSteps.append 12960 mask 13 10885 z212 z213 step212 (PivotSteps.append 12960 mask 13 10872 z213 z214 step213 (PivotSteps.append 12960 mask 13 10859 z214 z215 step214 (PivotSteps.append 12960 mask 13 10846 z215 z216 step215 (PivotSteps.append 12960 mask 13 10833 z216 z217 step216 (PivotSteps.append 12960 mask 13 10820 z217 z218 step217 (PivotSteps.append 12960 mask 13 10807 z218 z219 step218 (PivotSteps.append 12960 mask 13 10794 z219 z220 step219 (PivotSteps.append 12960 mask 13 10781 z220 z221 step220 (PivotSteps.append 12960 mask 13 10768 z221 z222 step221 (PivotSteps.append 12960 mask 13 10755 z222 z223 step222 (PivotSteps.append 12960 mask 13 10742 z223 z224 step223 (PivotSteps.append 12960 mask 13 10729 z224 z225 step224 (PivotSteps.append 12960 mask 13 10716 z225 z226 step225 (PivotSteps.append 12960 mask 13 10703 z226 z227 step226 (PivotSteps.append 12960 mask 13 10690 z227 z228 step227 (PivotSteps.append 12960 mask 13 10677 z228 z229 step228 (PivotSteps.append 12960 mask 13 10664 z229 z230 step229 (PivotSteps.append 12960 mask 13 10651 z230 z231 step230 (PivotSteps.append 12960 mask 13 10638 z231 z232 step231 (PivotSteps.append 12960 mask 13 10625 z232 z233 step232 (PivotSteps.append 12960 mask 13 10612 z233 z234 step233 (PivotSteps.append 12960 mask 13 10599 z234 z235 step234 (PivotSteps.append 12960 mask 13 10586 z235 z236 step235 (PivotSteps.append 12960 mask 13 10573 z236 z237 step236 (PivotSteps.append 12960 mask 13 10560 z237 z238 step237 (PivotSteps.append 12960 mask 13 10547 z238 z239 step238 (PivotSteps.append 12960 mask 13 10534 z239 z240 step239 (PivotSteps.append 12960 mask 13 10521 z240 z241 step240 (PivotSteps.append 12960 mask 13 10508 z241 z242 step241 (PivotSteps.append 12960 mask 13 10495 z242 z243 step242 (PivotSteps.append 12960 mask 13 10482 z243 z244 step243 (PivotSteps.append 12960 mask 13 10469 z244 z245 step244 (PivotSteps.append 12960 mask 13 10456 z245 z246 step245 (PivotSteps.append 12960 mask 13 10443 z246 z247 step246 (PivotSteps.append 12960 mask 13 10430 z247 z248 step247 (PivotSteps.append 12960 mask 13 10417 z248 z249 step248 (PivotSteps.append 12960 mask 13 10404 z249 z250 step249 (PivotSteps.append 12960 mask 13 10391 z250 z251 step250 (PivotSteps.append 12960 mask 13 10378 z251 z252 step251 (PivotSteps.append 12960 mask 13 10365 z252 z253 step252 (PivotSteps.append 12960 mask 13 10352 z253 z254 step253 (PivotSteps.append 12960 mask 13 10339 z254 z255 step254 (PivotSteps.append 12960 mask 13 10326 z255 z256 step255 (PivotSteps.append 12960 mask 13 10313 z256 z257 step256 (PivotSteps.append 12960 mask 13 10300 z257 z258 step257 (PivotSteps.append 12960 mask 13 10287 z258 z259 step258 (PivotSteps.append 12960 mask 13 10274 z259 z260 step259 (PivotSteps.append 12960 mask 13 10261 z260 z261 step260 (PivotSteps.append 12960 mask 13 10248 z261 z262 step261 (PivotSteps.append 12960 mask 13 10235 z262 z263 step262 (PivotSteps.append 12960 mask 13 10222 z263 z264 step263 (PivotSteps.append 12960 mask 13 10209 z264 z265 step264 (PivotSteps.append 12960 mask 13 10196 z265 z266 step265 (PivotSteps.append 12960 mask 13 10183 z266 z267 step266 (PivotSteps.append 12960 mask 13 10170 z267 z268 step267 (PivotSteps.append 12960 mask 14 10156 z268 z269 step268 (PivotSteps.append 12960 mask 14 10142 z269 z270 step269 (PivotSteps.append 12960 mask 14 10128 z270 z271 step270 (PivotSteps.append 12960 mask 14 10114 z271 z272 step271 (PivotSteps.append 12960 mask 14 10100 z272 z273 step272 (PivotSteps.append 12960 mask 14 10086 z273 z274 step273 (PivotSteps.append 12960 mask 14 10072 z274 z275 step274 (PivotSteps.append 12960 mask 14 10058 z275 z276 step275 (PivotSteps.append 12960 mask 14 10044 z276 z277 step276 (PivotSteps.append 12960 mask 14 10030 z277 z278 step277 (PivotSteps.append 12960 mask 14 10016 z278 z279 step278 (PivotSteps.append 12960 mask 14 10002 z279 z280 step279 (PivotSteps.append 12960 mask 14 9988 z280 z281 step280 (PivotSteps.append 12960 mask 14 9974 z281 z282 step281 (PivotSteps.append 12960 mask 14 9960 z282 z283 step282 (PivotSteps.append 12960 mask 14 9946 z283 z284 step283 (PivotSteps.append 12960 mask 14 9932 z284 z285 step284 (PivotSteps.append 12960 mask 14 9918 z285 z286 step285 (PivotSteps.append 12960 mask 14 9904 z286 z287 step286 (PivotSteps.append 12960 mask 14 9890 z287 z288 step287 (PivotSteps.append 12960 mask 14 9876 z288 z289 step288 (PivotSteps.append 12960 mask 14 9862 z289 z290 step289 (PivotSteps.append 12960 mask 14 9848 z290 z291 step290 (PivotSteps.append 12960 mask 14 9834 z291 z292 step291 (PivotSteps.append 12960 mask 14 9820 z292 z293 step292 (PivotSteps.append 12960 mask 14 9806 z293 z294 step293 (PivotSteps.append 12960 mask 14 9792 z294 z295 step294 (PivotSteps.append 12960 mask 14 9778 z295 z296 step295 (PivotSteps.append 12960 mask 14 9764 z296 z297 step296 (PivotSteps.append 12960 mask 14 9750 z297 z298 step297 (PivotSteps.append 12960 mask 14 9736 z298 z299 step298 (PivotSteps.append 12960 mask 14 9722 z299 z300 step299 (PivotSteps.append 12960 mask 14 9708 z300 z301 step300 (PivotSteps.append 12960 mask 14 9694 z301 z302 step301 (PivotSteps.append 12960 mask 14 9680 z302 z303 step302 (PivotSteps.append 12960 mask 14 9666 z303 z304 step303 (PivotSteps.append 12960 mask 14 9652 z304 z305 step304 (PivotSteps.append 12960 mask 14 9638 z305 z306 step305 (PivotSteps.append 12960 mask 14 9624 z306 z307 step306 (PivotSteps.append 12960 mask 14 9610 z307 z308 step307 (PivotSteps.append 12960 mask 14 9596 z308 z309 step308 (PivotSteps.append 12960 mask 14 9582 z309 z310 step309 (PivotSteps.append 12960 mask 14 9568 z310 z311 step310 (PivotSteps.append 12960 mask 14 9554 z311 z312 step311 (PivotSteps.append 12960 mask 14 9540 z312 z313 step312 (PivotSteps.append 12960 mask 14 9526 z313 z314 step313 (PivotSteps.append 12960 mask 14 9512 z314 z315 step314 (PivotSteps.append 12960 mask 14 9498 z315 z316 step315 (PivotSteps.append 12960 mask 15 9483 z316 z317 step316 (PivotSteps.append 12960 mask 15 9468 z317 z318 step317 (PivotSteps.append 12960 mask 15 9453 z318 z319 step318 (PivotSteps.append 12960 mask 15 9438 z319 z320 step319 (PivotSteps.append 12960 mask 15 9423 z320 z321 step320 (PivotSteps.append 12960 mask 15 9408 z321 z322 step321 (PivotSteps.append 12960 mask 15 9393 z322 z323 step322 (PivotSteps.append 12960 mask 15 9378 z323 z324 step323 (PivotSteps.append 12960 mask 15 9363 z324 z325 step324 (PivotSteps.append 12960 mask 15 9348 z325 z326 step325 (PivotSteps.append 12960 mask 15 9333 z326 z327 step326 (PivotSteps.append 12960 mask 15 9318 z327 z328 step327 (PivotSteps.append 12960 mask 15 9303 z328 z329 step328 (PivotSteps.append 12960 mask 15 9288 z329 z330 step329 (PivotSteps.append 12960 mask 15 9273 z330 z331 step330 (PivotSteps.append 12960 mask 15 9258 z331 z332 step331 (PivotSteps.append 12960 mask 15 9243 z332 z333 step332 (PivotSteps.append 12960 mask 15 9228 z333 z334 step333 (PivotSteps.append 12960 mask 15 9213 z334 z335 step334 (PivotSteps.append 12960 mask 15 9198 z335 z336 step335 (PivotSteps.append 12960 mask 15 9183 z336 z337 step336 (PivotSteps.append 12960 mask 15 9168 z337 z338 step337 (PivotSteps.append 12960 mask 15 9153 z338 z339 step338 (PivotSteps.append 12960 mask 15 9138 z339 z340 step339 (PivotSteps.append 12960 mask 15 9123 z340 z341 step340 (PivotSteps.append 12960 mask 15 9108 z341 z342 step341 (PivotSteps.append 12960 mask 15 9093 z342 z343 step342 (PivotSteps.append 12960 mask 15 9078 z343 z344 step343 (PivotSteps.append 12960 mask 15 9063 z344 z345 step344 (PivotSteps.append 12960 mask 15 9048 z345 z346 step345 (PivotSteps.append 12960 mask 15 9033 z346 z347 step346 (PivotSteps.append 12960 mask 15 9018 z347 z348 step347 (PivotSteps.append 12960 mask 15 9003 z348 z349 step348 (PivotSteps.append 12960 mask 15 8988 z349 z350 step349 (PivotSteps.append 12960 mask 15 8973 z350 z351 step350 (PivotSteps.append 12960 mask 15 8958 z351 z352 step351 (PivotSteps.append 12960 mask 15 8943 z352 z353 step352 (PivotSteps.append 12960 mask 15 8928 z353 z354 step353 (PivotSteps.append 12960 mask 15 8913 z354 z355 step354 (PivotSteps.append 12960 mask 15 8898 z355 z356 step355 (PivotSteps.append 12960 mask 16 8882 z356 z357 step356 (PivotSteps.append 12960 mask 16 8866 z357 z358 step357 (PivotSteps.append 12960 mask 16 8850 z358 z359 step358 (PivotSteps.append 12960 mask 16 8834 z359 z360 step359 (PivotSteps.append 12960 mask 16 8818 z360 z361 step360 (PivotSteps.append 12960 mask 16 8802 z361 z362 step361 (PivotSteps.append 12960 mask 16 8786 z362 z363 step362 (PivotSteps.append 12960 mask 16 8770 z363 z364 step363 (PivotSteps.append 12960 mask 16 8754 z364 z365 step364 (PivotSteps.append 12960 mask 16 8738 z365 z366 step365 (PivotSteps.append 12960 mask 16 8722 z366 z367 step366 (PivotSteps.append 12960 mask 16 8706 z367 z368 step367 (PivotSteps.append 12960 mask 16 8690 z368 z369 step368 (PivotSteps.append 12960 mask 16 8674 z369 z370 step369 (PivotSteps.append 12960 mask 16 8658 z370 z371 step370 (PivotSteps.append 12960 mask 16 8642 z371 z372 step371 (PivotSteps.append 12960 mask 16 8626 z372 z373 step372 (PivotSteps.append 12960 mask 16 8610 z373 z374 step373 (PivotSteps.append 12960 mask 16 8594 z374 z375 step374 (PivotSteps.append 12960 mask 16 8578 z375 z376 step375 (PivotSteps.append 12960 mask 16 8562 z376 z377 step376 (PivotSteps.append 12960 mask 16 8546 z377 z378 step377 (PivotSteps.append 12960 mask 16 8530 z378 z379 step378 (PivotSteps.append 12960 mask 16 8514 z379 z380 step379 (PivotSteps.append 12960 mask 16 8498 z380 z381 step380 (PivotSteps.append 12960 mask 16 8482 z381 z382 step381 (PivotSteps.append 12960 mask 16 8466 z382 z383 step382 (PivotSteps.append 12960 mask 16 8450 z383 z384 step383 (PivotSteps.append 12960 mask 16 8434 z384 z385 step384 (PivotSteps.append 12960 mask 16 8418 z385 z386 step385 (PivotSteps.append 12960 mask 16 8402 z386 z387 step386 (PivotSteps.append 12960 mask 16 8386 z387 z388 step387 (PivotSteps.append 12960 mask 16 8370 z388 z389 step388 (PivotSteps.append 12960 mask 17 8353 z389 z390 step389 (PivotSteps.append 12960 mask 17 8336 z390 z391 step390 (PivotSteps.append 12960 mask 17 8319 z391 z392 step391 (PivotSteps.append 12960 mask 17 8302 z392 z393 step392 (PivotSteps.append 12960 mask 17 8285 z393 z394 step393 (PivotSteps.append 12960 mask 17 8268 z394 z395 step394 (PivotSteps.append 12960 mask 17 8251 z395 z396 step395 (PivotSteps.append 12960 mask 17 8234 z396 z397 step396 (PivotSteps.append 12960 mask 17 8217 z397 z398 step397 (PivotSteps.append 12960 mask 17 8200 z398 z399 step398 (PivotSteps.append 12960 mask 17 8183 z399 z400 step399 (PivotSteps.append 12960 mask 17 8166 z400 z401 step400 (PivotSteps.append 12960 mask 17 8149 z401 z402 step401 (PivotSteps.append 12960 mask 17 8132 z402 z403 step402 (PivotSteps.append 12960 mask 17 8115 z403 z404 step403 (PivotSteps.append 12960 mask 17 8098 z404 z405 step404 (PivotSteps.append 12960 mask 17 8081 z405 z406 step405 (PivotSteps.append 12960 mask 17 8064 z406 z407 step406 (PivotSteps.append 12960 mask 17 8047 z407 z408 step407 (PivotSteps.append 12960 mask 17 8030 z408 z409 step408 (PivotSteps.append 12960 mask 17 8013 z409 z410 step409 (PivotSteps.append 12960 mask 17 7996 z410 z411 step410 (PivotSteps.append 12960 mask 17 7979 z411 z412 step411 (PivotSteps.append 12960 mask 17 7962 z412 z413 step412 (PivotSteps.append 12960 mask 17 7945 z413 z414 step413 (PivotSteps.append 12960 mask 17 7928 z414 z415 step414 (PivotSteps.append 12960 mask 17 7911 z415 z416 step415 (PivotSteps.append 12960 mask 18 7893 z416 z417 step416 (PivotSteps.append 12960 mask 18 7875 z417 z418 step417 (PivotSteps.append 12960 mask 18 7857 z418 z419 step418 (PivotSteps.append 12960 mask 18 7839 z419 z420 step419 (PivotSteps.append 12960 mask 18 7821 z420 z421 step420 (PivotSteps.append 12960 mask 18 7803 z421 z422 step421 (PivotSteps.append 12960 mask 18 7785 z422 z423 step422 (PivotSteps.append 12960 mask 18 7767 z423 z424 step423 (PivotSteps.append 12960 mask 18 7749 z424 z425 step424 (PivotSteps.append 12960 mask 18 7731 z425 z426 step425 (PivotSteps.append 12960 mask 18 7713 z426 z427 step426 (PivotSteps.append 12960 mask 18 7695 z427 z428 step427 (PivotSteps.append 12960 mask 18 7677 z428 z429 step428 (PivotSteps.append 12960 mask 18 7659 z429 z430 step429 (PivotSteps.append 12960 mask 18 7641 z430 z431 step430 (PivotSteps.append 12960 mask 18 7623 z431 z432 step431 (PivotSteps.append 12960 mask 18 7605 z432 z433 step432 (PivotSteps.append 12960 mask 18 7587 z433 z434 step433 (PivotSteps.append 12960 mask 18 7569 z434 z435 step434 (PivotSteps.append 12960 mask 18 7551 z435 z436 step435 (PivotSteps.append 12960 mask 18 7533 z436 z437 step436 (PivotSteps.append 12960 mask 18 7515 z437 z438 step437 (PivotSteps.append 12960 mask 18 7497 z438 z439 step438 (PivotSteps.append 12960 mask 19 7478 z439 z440 step439 (PivotSteps.append 12960 mask 19 7459 z440 z441 step440 (PivotSteps.append 12960 mask 19 7440 z441 z442 step441 (PivotSteps.append 12960 mask 19 7421 z442 z443 step442 (PivotSteps.append 12960 mask 19 7402 z443 z444 step443 (PivotSteps.append 12960 mask 19 7383 z444 z445 step444 (PivotSteps.append 12960 mask 19 7364 z445 z446 step445 (PivotSteps.append 12960 mask 19 7345 z446 z447 step446 (PivotSteps.append 12960 mask 19 7326 z447 z448 step447 (PivotSteps.append 12960 mask 19 7307 z448 z449 step448 (PivotSteps.append 12960 mask 19 7288 z449 z450 step449 (PivotSteps.append 12960 mask 19 7269 z450 z451 step450 (PivotSteps.append 12960 mask 19 7250 z451 z452 step451 (PivotSteps.append 12960 mask 19 7231 z452 z453 step452 (PivotSteps.append 12960 mask 19 7212 z453 z454 step453 (PivotSteps.append 12960 mask 19 7193 z454 z455 step454 (PivotSteps.append 12960 mask 19 7174 z455 z456 step455 (PivotSteps.append 12960 mask 19 7155 z456 z457 step456 (PivotSteps.append 12960 mask 19 7136 z457 z458 step457 (PivotSteps.append 12960 mask 19 7117 z458 z459 step458 (PivotSteps.append 12960 mask 20 7097 z459 z460 step459 (PivotSteps.append 12960 mask 20 7077 z460 z461 step460 (PivotSteps.append 12960 mask 20 7057 z461 z462 step461 (PivotSteps.append 12960 mask 20 7037 z462 z463 step462 (PivotSteps.append 12960 mask 20 7017 z463 z464 step463 (PivotSteps.append 12960 mask 20 6997 z464 z465 step464 (PivotSteps.append 12960 mask 20 6977 z465 z466 step465 (PivotSteps.append 12960 mask 20 6957 z466 z467 step466 (PivotSteps.append 12960 mask 20 6937 z467 z468 step467 (PivotSteps.append 12960 mask 20 6917 z468 z469 step468 (PivotSteps.append 12960 mask 20 6897 z469 z470 step469 (PivotSteps.append 12960 mask 20 6877 z470 z471 step470 (PivotSteps.append 12960 mask 20 6857 z471 z472 step471 (PivotSteps.append 12960 mask 20 6837 z472 z473 step472 (PivotSteps.append 12960 mask 20 6817 z473 z474 step473 (PivotSteps.append 12960 mask 20 6797 z474 z475 step474 (PivotSteps.append 12960 mask 20 6777 z475 z476 step475 (PivotSteps.append 12960 mask 21 6756 z476 z477 step476 (PivotSteps.append 12960 mask 21 6735 z477 z478 step477 (PivotSteps.append 12960 mask 21 6714 z478 z479 step478 (PivotSteps.append 12960 mask 21 6693 z479 z480 step479 (PivotSteps.append 12960 mask 21 6672 z480 z481 step480 (PivotSteps.append 12960 mask 21 6651 z481 z482 step481 (PivotSteps.append 12960 mask 21 6630 z482 z483 step482 (PivotSteps.append 12960 mask 21 6609 z483 z484 step483 (PivotSteps.append 12960 mask 21 6588 z484 z485 step484 (PivotSteps.append 12960 mask 21 6567 z485 z486 step485 (PivotSteps.append 12960 mask 21 6546 z486 z487 step486 (PivotSteps.append 12960 mask 21 6525 z487 z488 step487 (PivotSteps.append 12960 mask 21 6504 z488 z489 step488 (PivotSteps.append 12960 mask 21 6483 z489 z490 step489 (PivotSteps.append 12960 mask 21 6462 z490 z491 step490 (PivotSteps.append 12960 mask 22 6440 z491 z492 step491 (PivotSteps.append 12960 mask 22 6418 z492 z493 step492 (PivotSteps.append 12960 mask 22 6396 z493 z494 step493 (PivotSteps.append 12960 mask 22 6374 z494 z495 step494 (PivotSteps.append 12960 mask 22 6352 z495 z496 step495 (PivotSteps.append 12960 mask 22 6330 z496 z497 step496 (PivotSteps.append 12960 mask 22 6308 z497 z498 step497 (PivotSteps.append 12960 mask 22 6286 z498 z499 step498 (PivotSteps.append 12960 mask 22 6264 z499 z500 step499 (PivotSteps.append 12960 mask 22 6242 z500 z501 step500 (PivotSteps.append 12960 mask 22 6220 z501 z502 step501 (PivotSteps.append 12960 mask 22 6198 z502 z503 step502 (PivotSteps.append 12960 mask 23 6175 z503 z504 step503 (PivotSteps.append 12960 mask 23 6152 z504 z505 step504 (PivotSteps.append 12960 mask 23 6129 z505 z506 step505 (PivotSteps.append 12960 mask 23 6106 z506 z507 step506 (PivotSteps.append 12960 mask 23 6083 z507 z508 step507 (PivotSteps.append 12960 mask 23 6060 z508 z509 step508 (PivotSteps.append 12960 mask 23 6037 z509 z510 step509 (PivotSteps.append 12960 mask 23 6014 z510 z511 step510 (PivotSteps.append 12960 mask 23 5991 z511 z512 step511 (PivotSteps.append 12960 mask 23 5968 z512 z513 step512 (PivotSteps.append 12960 mask 23 5945 z513 z514 step513 (PivotSteps.append 12960 mask 23 5922 z514 z515 step514 (PivotSteps.append 12960 mask 24 5898 z515 z516 step515 (PivotSteps.append 12960 mask 24 5874 z516 z517 step516 (PivotSteps.append 12960 mask 24 5850 z517 z518 step517 (PivotSteps.append 12960 mask 24 5826 z518 z519 step518 (PivotSteps.append 12960 mask 24 5802 z519 z520 step519 (PivotSteps.append 12960 mask 24 5778 z520 z521 step520 (PivotSteps.append 12960 mask 24 5754 z521 z522 step521 (PivotSteps.append 12960 mask 24 5730 z522 z523 step522 (PivotSteps.append 12960 mask 24 5706 z523 z524 step523 (PivotSteps.append 12960 mask 24 5682 z524 z525 step524 (PivotSteps.append 12960 mask 25 5657 z525 z526 step525 (PivotSteps.append 12960 mask 25 5632 z526 z527 step526 (PivotSteps.append 12960 mask 25 5607 z527 z528 step527 (PivotSteps.append 12960 mask 25 5582 z528 z529 step528 (PivotSteps.append 12960 mask 25 5557 z529 z530 step529 (PivotSteps.append 12960 mask 25 5532 z530 z531 step530 (PivotSteps.append 12960 mask 25 5507 z531 z532 step531 (PivotSteps.append 12960 mask 25 5482 z532 z533 step532 (PivotSteps.append 12960 mask 26 5456 z533 z534 step533 (PivotSteps.append 12960 mask 26 5430 z534 z535 step534 (PivotSteps.append 12960 mask 26 5404 z535 z536 step535 (PivotSteps.append 12960 mask 26 5378 z536 z537 step536 (PivotSteps.append 12960 mask 26 5352 z537 z538 step537 (PivotSteps.append 12960 mask 26 5326 z538 z539 step538 (PivotSteps.append 12960 mask 26 5300 z539 z540 step539 (PivotSteps.append 12960 mask 26 5274 z540 z541 step540 (PivotSteps.append 12960 mask 27 5247 z541 z542 step541 (PivotSteps.append 12960 mask 27 5220 z542 z543 step542 (PivotSteps.append 12960 mask 27 5193 z543 z544 step543 (PivotSteps.append 12960 mask 27 5166 z544 z545 step544 (PivotSteps.append 12960 mask 27 5139 z545 z546 step545 (PivotSteps.append 12960 mask 27 5112 z546 z547 step546 (PivotSteps.append 12960 mask 27 5085 z547 z548 step547 (PivotSteps.append 12960 mask 28 5057 z548 z549 step548 (PivotSteps.append 12960 mask 28 5029 z549 z550 step549 (PivotSteps.append 12960 mask 28 5001 z550 z551 step550 (PivotSteps.append 12960 mask 28 4973 z551 z552 step551 (PivotSteps.append 12960 mask 28 4945 z552 z553 step552 (PivotSteps.append 12960 mask 28 4917 z553 z554 step553 (PivotSteps.append 12960 mask 28 4889 z554 z555 step554 (PivotSteps.append 12960 mask 29 4860 z555 z556 step555 (PivotSteps.append 12960 mask 29 4831 z556 z557 step556 (PivotSteps.append 12960 mask 29 4802 z557 z558 step557 (PivotSteps.append 12960 mask 29 4773 z558 z559 step558 (PivotSteps.append 12960 mask 29 4744 z559 z560 step559 (PivotSteps.append 12960 mask 30 4714 z560 z561 step560 (PivotSteps.append 12960 mask 30 4684 z561 z562 step561 (PivotSteps.append 12960 mask 30 4654 z562 z563 step562 (PivotSteps.append 12960 mask 30 4624 z563 z564 step563 (PivotSteps.append 12960 mask 30 4594 z564 z565 step564 (PivotSteps.append 12960 mask 31 4563 z565 z566 step565 (PivotSteps.append 12960 mask 31 4532 z566 z567 step566 (PivotSteps.append 12960 mask 31 4501 z567 z568 step567 (PivotSteps.append 12960 mask 31 4470 z568 z569 step568 (PivotSteps.append 12960 mask 31 4439 z569 z570 step569 (PivotSteps.append 12960 mask 32 4407 z570 z571 step570 (PivotSteps.append 12960 mask 32 4375 z571 z572 step571 (PivotSteps.append 12960 mask 32 4343 z572 z573 step572 (PivotSteps.append 12960 mask 32 4311 z573 z574 step573 (PivotSteps.append 12960 mask 33 4278 z574 z575 step574 (PivotSteps.append 12960 mask 33 4245 z575 z576 step575 (PivotSteps.append 12960 mask 33 4212 z576 z577 step576 (PivotSteps.append 12960 mask 33 4179 z577 z578 step577 (PivotSteps.append 12960 mask 34 4145 z578 z579 step578 (PivotSteps.append 12960 mask 34 4111 z579 z580 step579 (PivotSteps.append 12960 mask 34 4077 z580 z581 step580 (PivotSteps.append 12960 mask 34 4043 z581 z582 step581 (PivotSteps.append 12960 mask 35 4008 z582 z583 step582 (PivotSteps.append 12960 mask 35 3973 z583 z584 step583 (PivotSteps.append 12960 mask 35 3938 z584 z585 step584 (PivotSteps.append 12960 mask 36 3902 z585 z586 step585 (PivotSteps.append 12960 mask 36 3866 z586 z587 step586 (PivotSteps.append 12960 mask 36 3830 z587 z588 step587 (PivotSteps.append 12960 mask 37 3793 z588 z589 step588 (PivotSteps.append 12960 mask 37 3756 z589 z590 step589 (PivotSteps.append 12960 mask 37 3719 z590 z591 step590 (PivotSteps.append 12960 mask 38 3681 z591 z592 step591 (PivotSteps.append 12960 mask 38 3643 z592 z593 step592 (PivotSteps.append 12960 mask 39 3604 z593 z594 step593 (PivotSteps.append 12960 mask 39 3565 z594 z595 step594 (PivotSteps.append 12960 mask 39 3526 z595 z596 step595 (PivotSteps.append 12960 mask 40 3486 z596 z597 step596 (PivotSteps.append 12960 mask 40 3446 z597 z598 step597 (PivotSteps.append 12960 mask 41 3405 z598 z599 step598 (PivotSteps.append 12960 mask 41 3364 z599 z600 step599 (PivotSteps.append 12960 mask 42 3322 z600 z601 step600 (PivotSteps.append 12960 mask 42 3280 z601 z602 step601 (PivotSteps.append 12960 mask 43 3237 z602 z603 step602 (PivotSteps.append 12960 mask 44 3193 z603 z604 step603 (PivotSteps.append 12960 mask 44 3149 z604 z605 step604 (PivotSteps.append 12960 mask 45 3104 z605 z606 step605 (PivotSteps.append 12960 mask 45 3059 z606 z607 step606 (PivotSteps.append 12960 mask 46 3013 z607 z608 step607 (PivotSteps.append 12960 mask 47 2966 z608 z609 step608 (PivotSteps.append 12960 mask 48 2918 z609 z610 step609 (PivotSteps.append 12960 mask 48 2870 z610 z611 step610 (PivotSteps.append 12960 mask 49 2821 z611 z612 step611 (PivotSteps.append 12960 mask 50 2771 z612 z613 step612 (PivotSteps.append 12960 mask 51 2720 z613 z614 step613 (PivotSteps.append 12960 mask 52 2668 z614 z615 step614 (PivotSteps.append 12960 mask 53 2615 z615 z616 step615 (PivotSteps.append 12960 mask 54 2561 z616 z617 step616 (PivotSteps.append 12960 mask 55 2506 z617 z618 step617 (PivotSteps.append 12960 mask 56 2450 z618 z619 step618 (PivotSteps.append 12960 mask 58 2392 z619 z620 step619 (PivotSteps.append 12960 mask 59 2333 z620 z621 step620 (PivotSteps.append 12960 mask 61 2272 z621 z622 step621 (PivotSteps.append 12960 mask 62 2210 z622 z623 step622 (PivotSteps.append 12960 mask 64 2146 z623 z624 step623 (PivotSteps.append 12960 mask 66 2080 z624 z625 step624 (PivotSteps.append 12960 mask 68 2012 z625 z626 step625 (PivotSteps.append 12960 mask 70 1942 z626 z627 step626 (PivotSteps.append 12960 mask 73 1869 z627 z628 step627 (PivotSteps.append 12960 mask 76 1793 z628 z629 step628 (PivotSteps.append 12960 mask 79 1714 z629 z630 step629 (PivotSteps.append 12960 mask 83 1631 z630 z631 step630 (PivotSteps.append 12960 mask 87 1544 z631 z632 step631 (PivotSteps.append 12960 mask 92 1452 z632 z633 step632 (PivotSteps.append 12960 mask 98 1354 z633 z634 step633 (PivotSteps.append 12960 mask 105 1249 z634 z635 step634 (PivotSteps.append 12960 mask 114 1135 z635 z636 step635 (PivotSteps.append 12960 mask 125 1010 z636 z637 step636 (PivotSteps.append 12960 mask 141 869 z637 z638 step637 (PivotSteps.append 12960 mask 164 705 z638 z639 step638 (PivotSteps.append 12960 mask 202 503 z639 z640 step639 (PivotSteps.append 12960 mask 283 220 z640 z641 step640 (PivotSteps.append 12960 mask 219 1 z641 z642 step641 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex12960

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness12960 : BoundedSquare 10 36 :=
  LiftTwo.bounded 10 36 Ex12960.P 13283 Ex12960.ops (by decide) (by decide) Ex12960.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness12960
