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
namespace Friedland.Binary.Ex13068
def P : Array Point := #[(551,6648593513,8096271346),(2332,8405750406,171899777),(3472,24520514,5324184748),(3287,7660740892,8539075742),(3129,7818927450,1808239606),(259,8101079608,496318620),(1045,7475405240,5013873675),(483,3475229417,1036892247),(2030,6522673562,7490450505),(3117,2411013677,441669302),(1842,6125012828,8206670665),(1935,241047739,5919655783),(2669,3736665165,8462219609),(1555,6743095803,8200049178),(3231,5153271049,5557788964),(860,2167757908,5383355547),(385,6377704778,2048742765),(1999,1532401220,430051421),(117,1486393353,2800534304),(3660,6607716099,170167552),(3424,6972834090,4340090873),(1597,2630463311,8515131811),(1773,6262692804,5564344260),(2489,4415118915,2562251424),(3123,5281113389,1932067573),(3143,5056083868,1345531065),(9,2510240338,270431724),(2851,3698004908,3922988844),(1825,7724236440,8460283610),(1091,7718475247,4165244257),(2956,7801539094,478297503),(3285,1096479554,5219215339),(938,7910233793,6948427618),(2422,2891000578,8503832878),(3872,4652455187,6626761711),(419,71685719,2955752709),(3693,4357501916,2842557229),(1301,3245220485,1112765887),(126,1071848708,2326164022),(92,4765217359,1319934167),(105,2683504528,1058199183),(2661,1479284938,4644443471),(2218,298566281,1205969804),(38,685586412,8518538114),(3847,6560048837,1923725477),(3610,5017144339,7095331202),(1562,5467125886,2763665762),(2812,3056255487,4040424029),(888,6247895931,5972059873),(3970,1382987044,1317628518),(1729,2034831020,1405491180),(2974,101509732,5655334374),(119,1660250125,7933383408),(2162,6102799238,8132521603),(909,807622669,1300556177),(1794,467127924,1435951071),(2031,8159658314,6632397648),(2265,6485898731,6781690790),(955,5193006248,2559639635),(1416,2601241111,1052687935),(946,7804125925,4382473079),(2773,89413097,1046938221),(897,76727542,310644386),(1883,629048405,6662373691),(3901,7382342122,4599550768),(1187,688172269,322680003),(3795,7321225421,2728945333),(89,2912742879,5544036347),(1705,6634445262,3402407625),(3431,5242435996,2118540058),(3754,8485113840,8000016426),(2280,7721538823,662196349),(3778,2218778024,6448590955),(2631,5253585857,3414428119),(410,2785313880,4626139279),(762,5991041342,8371870301),(2578,6768206861,744069210),(4066,5674707541,3333792199),(2965,2709900431,4230095571),(3523,4547447434,7823498297),(1215,1282502806,1373461853),(496,4157113077,4754003668),(3044,3760390974,6504119167),(1363,1315920533,8243575290),(3669,3687291313,1260527781),(3987,5627968917,3838664822),(2914,4034213119,4903481040),(2052,3194777578,8205456298),(3836,6082413552,4431375206),(3962,1083869817,5652471930),(2080,4331389729,8173701929),(3400,8069031920,7747503719),(3729,4457817555,8191163058),(2746,3519356807,7905825852),(778,8427589641,7499806971),(1243,2449336413,2961788763),(1164,5031627591,765169344),(2407,8022058582,6153133369),(3988,8477300073,678162218),(3615,7318723664,7365114939),(2046,2185596105,2868087856),(3467,1623363793,5379817662),(3854,1490056821,4571624150),(2070,5178707321,4137710849),(1612,7190432438,3471418622),(2413,6154473920,2359096385),(3496,833733247,2325199321),(142,4743465892,7951241443),(1968,2860265804,1946950246),(995,5566589731,5994530715),(3047,2146624322,1454572917),(3267,5692316233,1107968804),(1656,3743585873,4399801015),(1698,3864088758,7071400991),(2723,77708773,6084610937),(709,5157624390,2450723964),(1504,5702602900,4562636646),(2248,8534313563,5819437778),(3616,3361672519,4888893047),(2880,1456404717,537425048),(3178,914956012,5407849012),(2763,2896762490,3560246057),(3024,3597898711,6003493743),(1535,8298681990,1722634750),(355,5771791006,2630430932),(1798,8084817240,1003002220),(2719,7246083063,32114234),(2083,6375873464,2270756686),(443,8527692927,6446314759),(3189,1007773002,7081712100),(671,3115849270,6177524264),(2134,363698846,7243518737),(3441,728830788,3141433360),(1611,8207630042,1023811450),(1518,914691436,6421286406),(2006,3260379190,6351513091),(3002,6872844581,5261601597),(122,3612635265,1770583657),(1923,1581011821,6701898888),(179,1461513967,8190242800),(1264,1250760153,8236487068),(2882,8020507048,5477051229),(3475,6889052493,2776332033),(4028,8393686593,4501973294),(2519,3810774613,4602278156),(2430,4876273856,6492666443),(2369,6662226464,3768507739),(1613,447857712,4979875983),(2651,168095561,7585031898),(698,314363340,3792497227),(691,8015132048,1339179527),(2058,3384934384,2974509533),(930,3558406064,7941356396),(4023,1464143462,1596071421),(51,6937171191,7306953390),(3157,7653217674,3162891743),(818,1623667861,2553692237),(2211,6746455271,3677682318),(3769,5255811924,8145853730),(3524,4646051914,8418474411),(2246,1145569329,2453425758),(951,3825819985,757099227),(1657,6719247978,1076299079),(2105,3973133407,5229632429),(1409,6261071288,6741025671),(3902,1190490920,7549479245),(2367,3380202247,223910489),(1448,3555237171,2927606290),(1881,4348146473,7375117097),(3727,2879396075,1494569216),(1103,393776022,6507115110),(2701,4789328765,5002769980)]
def ops : ℕ := 0x20013fff001c00300040050018008002400a002c00c003c00e0040011004c00d00600140054016005c019004801a0073fff0074021006c01e008001f009402300a80220090026009c02f00b002b00b402e00c003300a403400c403200a003900d403700d803a00e004300ec03d00f803f010403c010004601100420114047fffc0490130048012c04d012804f01380500144054015405301480560164058017005a015c05e016c05f0174063018006101940660188064019c06801a406a01c7fff01ac06c01bc06d01c807001b807301d407401d807801dc07c01e407a01ec07d020007e020407f020c0840208085021808a021c08c022c088022408d024008e023c092024c0950244094fffc096025c09c026009a026409b027409e027c0a002880a302980a502840a4029c0a902b00a802a80ae02ac0af02b40b002cc0b102d80b5fffc0b202d00b702e00bb02e80b902f40bf03000bc03080c103100c602f80c503240c3031c0cd03280c803480cc032c0ce03440cf03400d303540d403580d703600da036c0d903780dc037c0e1fffc0e003740e303940e603a80e403880e703a40ec03b40eb03a00ee03e00ef03c40f003d00f503c80f303dc0f603e40fa04040fb03f010403f7fff04080fe04001030418105042c0ff041c10804281090430111043410e0448110044c10f04501150464116045c118047011a046c11e047c11d0488120048c12104901270498128049412a04ac12c04a7fff04b813604bc12d04c413004c813304dc13804d413404e413c04e813b04fc13d04f814005041440508145050c1470518148052414a053014bfffc14d054c14e053c155054815105681560564150055015e055c15c056015b0574160057c1610588163059c1640594168059816a05b016905b816d05ac16f05c417205cc17005d017505dc17905e017605ec17a05f7fff05f817c060017f060418306141820610186062c189061c18d0628188064c18c063818f06501900644195065c1980648199fffc19b0668196067419c06781a0067c1a106881a306a01a5069c1a606901ab06a81ad06a41ae06c81b306bc1ac06c01b106d41b406ec1b706d81b806f01ba06f41c106f81bf06e41c307001c4fffc1c207141c6071c1c807281cb07301ce07241cd07441cf07401d307501d207541d6075c1d807681d9076c1dc07741e007781e1077c1e2078c1e4079ffff07b01e907981e507a01ed07a81ee07ac1ef07d01f107c01f307c81f507d81f707e81f907e01fb07f01fd07fc20207f82030814201080020408182080828207082420c083420b0838211fffc20f084021a084c21408602150848216086421f087821c085c220086c2210874226088c224088822708a422a08ac22e089422c08a022d08bffff08c423008cc23208d023508d823808e823908dc23c08ec23d08f824008fc246090c241090824709102450928249092c248093024d094424e095424f094c254096425709402560948258097025bfffc262096825d0978261098c264098025f09a8266099426709ac26809bc26909b026e09c026d09c827309d427109d027809d827709e427b0a0027cfffc27a09f827d09fc2810a082850a182830a242870a282840a3428b0a2028e0a4028c0a442940a3c2920a4c2950a682990a582980a702970a742a00a8829b0a7c29e0a8c2a10a902a60a942a70aa02a9fffc2ac0ab42aa0aac2b00ac42ae0abc2b20acc2b40ad42b70ae82b80ad82b90aec2bd0b002bc0b102c10af82bf0b082ca0b0c2c50b23fff0b2c2c60b242c70b3c2d10b302cd0b402d20b642d30b542ce0b502d80b582d70b702df0b742da0b6c2de0b882e00b902e10b8c2e70b942e60ba42e80ba82ec0bac2ee0bb42ef0bc82f00bd82f10bd02f30bd7fff0be02f70be42fa0bf82fb0bf03000bfc3020c043040c0c2fd0c1830a0c143070c2030c0c3830b0c343090c3c3110c483130c40319fffc3160c603170c503150c6831c0c6c31d0c783210c803220c7c3260c8c3280c9432b0ca43240c9c32e0ca832c0cb43310cd03330cdc3300cc83390cf83360cbc3350cec33a0d0033c0cf43410cfffff0d0c3420d103450d183470d2034a0d2434b0d303500d343520d3c34e0d4c3550d503510d5c3580d5835b0d6835c0d6435e0d7c3600d883630d87fff0d743640d943670d983680da436a0db036b0db436e0dc43780dbc3700dcc37b0dc83750df037e0df437f0e003860e043820e0c3850e243840e283870e2038b0e3038f0e3838d0e40392fffc3910e503930e703950e6439d0e6039f0e803960e5c3a10e783a2110c4420e8c4480e944451104444111844c1124447112c44e113c44d112bfff11484501154451114c4561160454115c459117445c116c45a11784611180462117c463119046511a8466119c46e11b046811a446b11b447011c447211cc47411d446f11d847711e447d11e03a7fffc47e11ec48111e847c11fc4841200482120c485121c486122048b122448c123c48a123448e1240491124c49212504951258499125c498126bfff127049b12744a0127849f12884a1128c4a712944a412a84a912b44ae12b04a812984ab12bc4b412c84b112c04b512cc4b912f04b712e84b612e04bb13004bd12fc4be13084c413044c313203a4131bfff131c4c913144cf13284cb13444cc13344ce13484d413404d313804d913584d8135c4d513704da13744db13784e1137c4e213904e3139ffff13a44e513984e813b04ea13b44eb13b84ef13c04f313c84f413e04f113d84f713e84fb13e44ff13d44fd13f850013f05011410502141850314145071428509142050b143050e143c50d14443a9144bfff144051314545141458518145c51a146c519147051d147851f1480521148852414985231494528149c52914bc52b14a852d14c452e14c053314b3fff14c853614d453414e053714f853a14ec53914f053d14fc5411508540150c544151454715205461528549153054b153454e153c551154c5521550550155455d155c559156055a156c3ab155bfff157c55c1584560158c55e15a456415885651598568159c56c15a856d15ac56e15c056f15c457215cc57515d057615dc57815e457a15effff15f057e15f458015fc581160c58516085841620587162458a161858c1634591163c58b164858e16405941658593165c595166059a1674599167c59c166c59e16805a116885a5168c5a816903a6fffc5a716985aa16a45ab16b05ad16bc5ae16c85b016c45b316d45b716d05b616ec5b816e45c116f85ba16f05bd16fc5c017085c317105c5171ffff17245c817185ca17385cc172c5cd173c5d117405d317485d717505d517585d817645db17745df17685de17805dc17905e817845e2178c5e917945e617ac5ec179c5ed17a85f017bc5ee17c83ad17d05f5fffc5f117cc5f817d85f917e85f717ec5fc17f45ff17f860218046001810605181c60a180c606182060c1824611183860b183460f1840614184ffff1848615185c61d18586181868619186c61e187061f1880621188c62418946221898629189c62b18a062a18b862d18c062f18c462c18c863318dc63418d463618e063b18e863c19083aafffc63918f463e190063f1904643191464419186491920647193064a193864b193464f1948651195c650194c65519606541964656196865b197065dfffc660198865e197c6631994666199066719a466b19a066119b066a19b466f19b867119c067219d067319d867719e067519e467a19ec67f19f467e19f06821a006811a0c6841a186871a143a81a23fff1a2468a1a3068b1a3468e1a406911a5868f1a486941a4c69b1a606951a6469a1a5c69c1a8069d1a786a11a8c69f1a906a51aa46a21a9c6a8fffc6a61aa86ac1abc6ab1ab86b61ab46b11adc6b01ac86b51ad06b31ae06bc1ae46bb1ae86c41af46bf1b006be1b186c31b046c21b146ca1b206cb1b246cc1b346cf1b1c6d11b386d21b4c3ac1b406d5fffc6d61b5c6d81b6c6dd1b506d91b686e01b706de1b7c6e31b906e11b886e51b9c6ef1b986eb1bb46e81ba46ea1bb86ec1bcc6f01bc7fff1bd06f51bdc6fc1bc86f61bf46fe1be46fa1be07011bec7001bfc7031c087051c107091c187071c2070d1c2870b1c3070e1c4070f1c447131c487141c547171c587181c6471a1c6c71d1c703ae1c7bfff1c807211c887231c7c7261c907251c9c7281ca472a1cac72e1cb07301cc872d1cd072f1cd47311cdc7331ce47381cf47361cfc73a1cf07421d0473b1cfbfff1d007451d187431d1c7441d2874b1d2474d1d387481d3074f1d447501d587551d487531d507571d6875b1d6075c1d6475d1d7c75e1d847601d907621d947631d9c7681d983affffc7691da876e1db076b1db47711dc076f1dd07751dc87731dec77c1dd87771de877f1df477e1e047831e087861e147801e1c7841e207891e2878b1e3078e1e40793fffc7911e5878f1e507921e347951e687981e5c79b1e647a51e7879c1e7479f1e807a11e887a31ea07a61ea47a41ea87ab1ec07a71eb47ac1eb87af1ec47b21ecc7b61ef439afffc3b11ef07b41ef87c31ee47c01f107bf1f187c11f247c21f207cc1f147c71f2c7cd1f387ca1f4c7cf1f487d01f507d11f547d81f7c7d71f643b21f687d61f6ffff1f747e01f787e11f8c7e41f987e71f947e2220888322187ea221c7e8222088a2224884222c88d223888c224088f2244896221489522508932264892225c898226889c1fac3b3226ffff227489f228889e22808a122948a322908a822988a922a88a722ac8ad22b08b022b88af22c88b322d08b522e08b722e48b122d88bb22f3fff23008bf23108bd22f88c1230c8ba23088c523208c923188c7232c8cd23288cc23388d2233c8d323408d123548db23508d6235c8d823708d923688df23748e323808e123788e2239c8ea1fb03b4fffc8e423988e823a48e523b88eb23bc8ec23c08ed23c88f423c48f323d88f523e08f723e48fb23f48fa23f090123fc90024148fe2410902241bfff2428903241c90b242490c242090d243c90e246491024449132454912245c914245891c247491e246091a247c920246c9212490922248c92524a0929249c92624a892c24ac92e24b492f1fa43b0fffc93224c093324c493524e093424d893724ec93924f893a24f093d2514941250893f2500943251c9442524946252094a252c94d25309512538950fffc94f25509532548955255c9562568958256495c256c960257c95e258495d25889632590966259496d259c96925a096b25a896f25c096c25c496e25c897325d097625dc97525e097a1fb43b5fffc97925f497b261097c25f898025fc98126089862624985261c988260c98a262c98c264098e263c993264498d26589922650995265c9982667fff266899e266c9a0267499c268499f26889a6268c9a826949a726b49aa26a49ae26909ab26b09b126bc9b026e09b326c89b426d49b926d89bc26dc9ba26ec9be26f49bf27049c227009c61fbc3b61fc3fff27149c327209c4271c9c9272c9ca273c9cc27349ce27449d027489d327689d527509d627749d727609d927709db27789e2277c9e02787fff278c9e527909e727a09e627a877827ac9e927b09ed27bc9ee27c89f027c49f627d09f527cc9f727e49f827e89fb27f49fc27f89ff2800a012808a042814a06281ca032820a0a282ca091fc83b9fffca0e28307f32834a0f2850a10284ca122844a152858a172864a18287ca1a286ca1c2878a222874a20288ca272894a292898a2128a8a2828affff28907ee28b4a2c28b8a3028c8a3328d4a2f28dca3128d8a3428e0a3928f4a3a28eca3c28f8a3f2900a442908a472904a482918a432924a4b2928a452930a4d2938a542940a4f2944a551fd83b7fffca52294ca56295ca5b2968a5c2960a5d2964a5e2980a61298ca622990a5f2994a672998a6929a0a6b29a8a6f29b0a6d29b8a7029cca7429d8a7229c7fff29e0a7929d4a7a29dca7c29eca7d2a00a7f2a0ca812a08a8529f8a862a10a872a24a882a28a8b2a30a8d2a38a8f2a40a912a58a922a4ca982a50a992a5ca952a68a9b2a78a9d1fd03bdfffca9c2a88a9f2a80aa32a90aa12a94aa82a98aab2a9caaa2aa4aad2ab8aac2ac0ab12abcab22accab42ae8ab62ae0ab72aecab92ad4abc2af4abe2b0bfff2afcac12b0cac42b18ac02b14ac72b24ac82b28acc2b2cad12b3cacd2b54ace2b40ad32b48ad62b60ad92b5cad42b6cadd2b70ade2b80adf2b68ae12ba0ae22b8cae52b90ae91fc43befffcae72ba8ae62bacaec2bb4aee2bc0af22bc4af32bd0aef2bd4af92bd8af72be0afa2bf4afb2bf8b012bf0aff2c00b022c0cb052c10b082c18b072c2bfff2c24b0b2c34b0c2c3cb0e2c40b112c48b132c50b172c54b162c60b192c68b1b2c7cb1d2c70b222c80b232c84b252c98b242c78b272ca0b2a2cb0b2e2ca4b2b2cb4b2f2cc4b321fdc3bb2cc0b35fffcb342cd8b332ce0b372cf0b3a2cecb392cf4b3f2d00b3e2d04b422d0cb462d14b482d2cb472d10b492d34b4c2d28b502d38b4f2d44b53fffcb542d48b582d54b562d5cb592d68b5d2d6cb5c2d78b5f2d84b622d80b6b2d94b632d9cb642d98b682da4b6c2db4b6e2da8b6f2dc4b702dccb782dc8b772dd0b7a2dd8b7b2dd4b791fd43bffffcb812df4b7c2e10b7f2df8b802e08b832e1cb862e14b942e24b8c2e20b8a2e38b902e48b912e4cb8b2e58b8d2e54b8f2e5cb982e64b9b2e6bfff2e74b9c2e80b9f2e84ba22e8cb9e2e94baa2ea0ba42e98bab2eb0ba72eb4bb02ea4baf2eb8bb12ec8bb42ed4bb92ee0bb32ed8bb72ef0bbb2ef4bc62ef8bc02efcbc22f04bc42f0cbca1fe03c2fffcbc52f1cbc82f2cbd02f30bc92f34bd42f44bce2f48bd32f3cbd52f5cbd62f60bd92f78bda2f7cbdc2f80bdb2f88bdd2f90be12f8cbe62f94be7fffcbe92fa8be82fbcbed2facbf12fc0bec2fb8bf22fccbfa3008bf42fd4bf72ff4c012ff8bff3010c033000c063014c073024c08302cc103030c0a3038c0d3048c133054c0f3044c161ff83c3fffcc143060c173064c1b3070c1a307cc1e3080c213088c233090c2e309cc253098c2830a4c3030acc2f30b0c2d30a8c3230c4c3330d4c34331cc363310cc3fffccc63328cc53324cc8332cccc3334ccf3338cd43340cd13348cd63354cd3335ccda3364cd8336ccdc3378ce23374ce333a0ce03394ce63384ce433b4ce733accea33b8c3720083c133bcc3933a7fff33c0cec33c4cf833c8cf333d0cf533d8cfa33dccfb33e4cfe33f0cff33f4d023404d033410d05341cd083424d0a342cd0c341bfff3434c383438d0f3444d103448d133454d143458d18345cd193474d1f3468d1b3470d22348cd243494d1e3480d26349cd2834b0d2934a8d2b34b4d2e34bcd3034c8d3334d0d3934c4c3d1fe83c434dbfff34d4d3834dcd3a34ecd3d34f0d3e350cd3f3500d443504d463514d4c3520d4d351cd493528d4b353cd523538d513540d55354cd56356cd58355cd54fffcd593568d5c3574d5f3578d603584d623590d65359cd6935acd6635a8d6e35b0d6835ccd6f35b4d7235d8d7135d0d7035e0d7735d4d7935f4d7b35e8d7c35fcd8135f8c401ff03c6fffcd803608d833618d853620d8e3628d873624d8c363cd8b3640d913648d8d3664d9a364cd963654d9b365cd943660d9e3674d9c3684d9f3688da0368cda436a3fff3698da736a8dab36b0da936b4dae36c4db036bcdb536c8db336d0dbc36dcdba36e0db636e4dbe36ecdc036fcdc33710dbd3704dc83708dc5371cdce3728dc93730c3e1ff43bcfffcdd0372cdd13748dcd374cdd43754dcf3760dd73758de23764ddb3770dde377cde13768ddd3780de4378cde537a4de83798deb37a8dee37b4deffffcdf037c8df337b0df137d0df537d8df937dcdfa37ecdf837f4dfc37f8e023804dff3800e04380ce053824e0b3818e0e381ce0f3828e0c3848e143834e103844e153884e133858c3f20003c7fffce193874e1a385ce1b3878e183870e1f388ce203888e243898e2538a8e2f389ce2c38ace2838b4e3238b8e3038cce3438c4e3538dce3938d8e3b38f0e3efffce3838f4e3a3900e3f3908e41390ce443918e473930e453920e493934e4f3938e553940e513948e4b395ce56394ce543964e583970e5a3974e5b3978e61397ce60399cc4120043c0fffce643988e633994e6639a4e6839a8e6d39b0e6e39bce7039c8e7139cce7439dce7639d4e7c39e4e7a39ece7e39fce7d3a0ce803a10e783a17fff3a08e813a1ce883a18e893a28e8b3a34e903a50e8e3a44e8f3a48e933a54e973a68e963a60e9b3a64e9d3a88e9c3a78ea83a7cea03aa8ea33a90ea53a84ea63aa4eac3a9ceaf3aacc421ffc3c52017fff3ab8eb03acceb13ad8eb43ac8eb73ad4eb93ae0eba3af0ebb3af4ec03af8ebf3b04ec23b0cec43b18ec53b1cec83b2cecc3b24eca3b43fff3b3c8043b34ed43b48ed63b44ed33b54ed73b60edc3b68edb3b64ede3b74edf3b84ee03b8cee23b90ee83b94ee93bb0ee63bb4eeb3bc0ef23b9cef33bb8ef13ba8ef43bd8ef53be4c4320183ca3bdcef83bf4efb3bf0efa3bf8efffffcf013c0cf053c08f003c10f0a3c1cf063c20f0c3c24f0b3c38f123c3cf0d3c4cf113c5cf143c70f153c63fff3c68f163c64f1b3c78f1d3c80f1f3c88f233c90f263c94f2a3c84f273ca0f293cb0f2b3cb4f2f3cb8f303cc8f343cccf363ce4f353cdcf383cecf3a3cfcf3c3cf8f3d3d0cf403d1cc44200c3c93d04f443127fff3d14f483d28f423d24f4b3d18f4e3d30f4d3d40f4f3d44f533d54f543d68f563d60f593d78f573d70f613d6cf5f3d74f603d8ffff3d90f653d98c3b3d88f673da0f6b3db4f6a3da4f6e3db0f6f3dc4f723dc0f743de4f783dd4f7b3de8f763df0f773dfcf813df8f823e00f833df4f853e10f883e28f863e1cf8c3e2cc4620283c83e3ffff3e34f903e24f923e4cf913e38f983e54f973e58f9b3e64f9c3e68f9e3e80fa23e74f9f3e84fa43e94fa83e98fa73ea8fa33ea4fac3ebbfff3eb4fab3ebcfb13ec0fb63ee0fb73ec8fb33ed0fba3ee4fbc3efcfbd3ef8fbb3f04fc43f14fc03f08fc63f0cfc73f24fc83f28fcb3f30fcd3f48fce3f40fd33f44fcf3f50fd53f60c47201c3cb3f64fd7fffcfdb3f74fde3f70fdf3f8cfe53f80fda3f90fe13fb0fe23f98fe83fa4fea3f9cfed3facfee3fbcff03fc8ff13fccff43fe0ff53fdbfff3fe8ff93ff4ffc3ff90004009003400500a3ffd004401d005403100e40350094021006404500f402d01540410134049017405101c40650164069020407901d406d01f40850224090c4a20203cefffd0234095028409d02c40a502a409902b40b503240b903e40bd03040cd040410d038411103f41050424115046412d0494121047412904c413504efffd052413d053414105544250584145059442105444111054419107443910b443110d44291114449110444d114445910f44551174461119447111a446d11e448112144751234170c4520243cd447ffff449112544891294499128449d12c44a912b44b512e44bd13044cd13144c913544dd13844e513644e913b44d113c44f513e44fd1404519141fffd142450d1484511147452514b4529145454914c453d151453514e4565153454115445611574555156456915b457915c458115d4589161457d164458d16745a116545a5166417cc48202c3d0fffd16e45a916b45b116d45c117245bd17445cd17645d517145dd17b45e917945f517c45e117e45fd181460118346151844625182461d1864629188462d18cfffd18d463d18e46411934645192465d19646611944665195467519b466919c467919f46811a1468d1a246911a646a51a5469d1aa46b51ab46a11ac46b91b046e51af415cc4d203c3d146c91b746c7fff46cd1b546d91ba46e11b446ed1be46f51bc47011c347111bf47191c247051c5471d1ca47211c9472d1cc47351ce47411cf47451d5474bfff474d1d447591d947611da475d1de476d1dd47711df47851e247811e347a11e4479d1e547a51eb47a91e647b11ed47c91ef47b91f147c11f347d51f847d11f647dd1fa4180c5020343ccfffd1fb47e51fd47f920347f11ff480120748052024811206482120b483120d4815209482920f483921048452144849216484d2194855217486121bfffd21a487521c4879221487d22a488d2204891222489522748a522648a122b48b122d48c522f48c922e48d523348c123448d923748e523848ed23a48f123d490523e48fd2434188c4c20383d3fffd240491d244492524549092464921251493124a492d24e493d250494d2544935252495d25949592554969258497125b497925f49752604987fff4991262498d267499526649a126a49a526b49c126c49b527349c527249d126f49b927749d927549e527a49e127b49f127d49fd2804a0528549f92824a112864a0d2894a1d2884184c4b20303d6fffd28a4a3528b4a3128f4a392904a452944a4d2924a592994a552974a6929c4a6129b4a7529e4a8529f4a892a04a912a84a8d2a64a9d2a54aaffff4aa92a94ab12ad4ac12af4ac92ae4ac52b74acd2b64ae92b54ae52bb4ad12b84af12bd4af92bf4b012c14b112c24b152c94b212c34b192c74b2d2cc4b292cf4b352ce4b412d24190c5320503d74b47fff4b4d2d44b552d74b592da4b612db4b752d94b7d2dc4b892de4b852e34b812e44b992e54b9d2e84bb12e94bb52ea4bad2ee4bc52f04bd3fff4bc92ef4bd52f34bd92f74be92f84be52fb4bf52fc4bf92ff4c0d3004c093064c053094c113054c1d3084c2930b4c3130d4c3930f4c493104c453144c553134c5d3194c6d318418cc4f20483d4fffd3164c7131a4c7931d4c813244c7d3224c8d3214c953264ca53284ca932c4cad3274cc132d4cbd32e4cc53324ccd3344cd53364ce93394cf53384cdd33e4cf133b4cfffff4d013414d0d3464d113484d0934e4d153474d2d3494d3534c4d293514d4934f4d4d3554d513504d593594d5d35b4d6135c4d6935e4d753614d7d36040c4bf61ed4374fffd0664d953624d913634da13664da53674dad36c4da936d4db93714dbd3744dc13734dc93754ddd3784dd937b4de537a4df937c4dfd37d4e01067fffd3814e0d3864e093844e213874e1538b4e2538c4e2938e4e353904e4938f4e513914e4d3954e593974e653984e6939d4e7939c4e6d3a14e7d3a24e953a34e813a44e993a74194c5820443defffd3ab4ea13aa4eb53a94eb93ac4ebd3b04ec53b34ed13b24ed53b64edd3bd4ee13ba4ef93b94efd3bc4eed3c04f053c34f193c24f153c44f1d3cafffd3c84f253cc4f393cd4f2d3d04f553d14f513cf4f593d74f4d3d24f653d84f6d3dd4f713da4f853de4f7d3e24f813e84f8d3e44f953eb4f993e94f9d3ec4fb53ea4fc13f541a8c4e207c3df4fc53eefffd3f24fbd3f34fe13f44fe93f74fd93f94fed3fd50013fe4ffd40450093fc500d40750194055029401502140b502540c503540e5043fff503d4145049415506141b50454135059417506541e506941f508541c5081425508d4275089426507542450a542b50a942850c142d50b143150bd42e50cd43650d143250dd43541a0c5120403cf2059439fffd43850ed43d50f944150fd44051094445119445511d449512144c510d44a512d44d513944f51454565141452515d455514d4545169458205ffff516d459519145d517d463517145e5181461519d462519546651a546b51bd46a51b946851b147151b547051c947351dd47451d5482520148151fd4835211486521548741a4c5720543e0fffd488522548d522948b5239490524548c524948f52514935259495525d4985279499528949a528149d526d49c52854a352a94a452994a852affff529d4a952954ac52b54ae52c14af52c55455519548552554b551d54e553554a554154c5545554553d553554955b55615565555559555d55f557155d557955a558956155994b541b0c5220803d55581564fffd568559d56355a956955b156f55ad56d55b957155c957055d157355d557855d957755f157b55fd57a55f558055e5581560957e5611583fffd5855621587563158a564558b562558d563958f564959356415945655596565d59b566559c566159a56795a8568559f56755a056895a356915a556995ac56a55ae56c14b341acc5520843e2fffd5ab56a95ad56c95b356d55af56c55b456d95b856f95bb56dd5b956e95bc56f55bf57015c157095c357115c5571d5c657315ce57255cf5747fff57295cd572d5d457415d657495d3575d5d557655d8576d5da577d5dc57815dd57795e1578d5e457955e757a15e657a95eb57b15ef57895ed57b95f457c55f057d55f357e14b441b4c5620883d857ebfff57dd5f657e55fd57c95fb57f95ff57f1601580d602580160458156075821606582560d582d60c584160f5849611584d60e585161558596175865618fffd61c586961e587561f5885622586d624588d6205895628589962a58a562c58b562758c163158c962e58bd63358dd63558d163658e563a58e164158fd63d58ed4b741b8c54204c3d241bffff58f964052d963c5911645590d642592d648591964a591d649593964f594164d5945652594d6565951655595d65a596565b596165d5973fff41c565f59814b959796655989664598566659a566359a166a59ad66759b166e59bd67159dd67359c167559c967859f567459e967b59e567659f167e59fd6815a096835a154b241ccc5a208c3e35a13fff5a1d6865a216805a2568f5a2968d5a2d68c5a456955a496905a4d6945a596975a616995a6969d5a8169c5a6d69e5a7d6a15a896a45a8ffff5a996a55a9d6a95aa16ab5ab16ad5aa96ae5ac96b15ac16b35ad96b55ae16b45add6be5ae96b95af16bd5aed6c25afd6c15b0d6c55b196c05b216c45b1d6cc5b256cb5b354b841c8c6020903e152ebfff5b296ce5b456cf5b4d6d65b5d6d25b656d45b616da5b816d55b6d6de5b716e25b756df5b8d6e15b916e55b9d6e65ba16eb5bb16ed5ba7fff52ed6ea5bc16ee5bbd6f55bc96f35be16f45bd96f95bdd6fa5bf16fe5bed6fd5bfd7015c017045c0d7025c197055c1d7085c2d70e5c2970c5c357115c417095c3d7185c4d4bd41d8c5920943e4fffd71a41e571d5c5d71b5c517195c557165c7971c5c8d71f5c857205c897255c9d7245c997285ca572a5cad72d5cb172f5cc17315cd57325cb90705cd3fff5cd97385ced7375ce573a5cf573c5cf97445d0173f5d057425d0d7455d197485d1d74a5d3174b5d2574d5d3974f5d417515d597525d4d7555d5d7585d6d7595d794c041d4c6120983e5fffd75a530575f5d7175d5d817615d8d7645d897695d9576a5da176b5db57665d9d76c5db976f5de17705dc57735de57765dc97745de977c5ddd77d5e13fff5df977f5e0177b5e0543a5e097835e157895e1d7865e2d78a5e3d7885e3178d5e417915e4978e5e557985e4d7975e6579c5e5179a5e7579b5e797a25e8179f5e854bf4200c62209c3e6530bfff5e914c35e9d7a55e8d7a85e997ab5ea57ae5eb17ad5ea97af5ec17b15ecd7b25ed17b65ed57b95ee17bb5ef17ba5f097c05f0d7bd5ef94c4fffd4c55efd7c15f117c75f197c85f157c95f317ca5f2d7d05f397d25f357d45f3d7d15f4d7d55f657dc5f597d75f697db5f7d7de5f857dd5f817e25f8d7e55f917e75fa14c641d0c6320ac3eafffd7e65fa97e931a17eb5fb97ec5fb57ef5fc17f15fdd7f45fcd7f25fd57f65fed7f85fe97fe5ffd7fd60057fc601d8026015804600d800601bfff31998096029808602d80d603180e603d810604981360598116051815607181760658186075820606d823607981f608982160998286091825609d82960a982c60ad82d60d14c74208c6520a03e760ccc69532ffff60b983060bd83260d583160d983960f183d60e183a60f983f60dd8436105842611984461018476125845612184b613984d613ffff31914cd6141851612984c614d85261658556159857617985a616d854616185f617586261818616191863619d865619986c61a186961b586b61c186a61b987161c986f61d14ca4204c6a20a43ebfffd4c861dd87861d587361d987b61f988161fd8806209884620d8856219887622d888622588a623588c623d890624588e62498936255894625bfff5325897626589c62618a062858a3628989b627d89d62918a562a98a862998a762a58ac62ad8af62b998862c18ad661d98a662598c6305986664198b6635994663998f62c54d04210c6c20b03ed664d999630bfff630199266459966661995666d99f667199d666999766a199e669d9a066ad9a966bd9aa66b19ae66c19b266b59b166d19b366d7fff66d98c361e99b766e99bb66f19bf67019b866e59bd66f99c867299cb67399c167259d067319cd67459cf67499d467559d7674d9d667619d967699db67719dd67799e163154d1420cc6b20a83e8677ffff67819e267a99e967ad9ed67b19ee67c19f667bd9f167d19f267d59f767cd9f967f19fa67e19ff67f59fe6801a0267eda016829a036849a0dfffda0b6831a0f6841a0e6855a11684da146861a176859a1a6865a1e6875a1b6871a1f6889a20688da216891a2b68b1a2d68b9a3068bda3368c9a3468d9a3168dda3563114cc40d0c6720b43ecfffda3868e5a3a68eda3c68f9a4168f5a3f6901a42690da446915a4e6931a4d693da506949a516951a566975a536955a57696da586989a59696bfff697da5c6999a60698da5e6985a656991a6f69b5a7069b9a7369c5a7569dda7469d9a7869e9a7969f1a7b6a01a7269f9a7f6a09a816a11a836a15a876a19a8e69f5a90631d4d24224c6d20b83e9fffda8f6a55a926a45a936a59a946a5da986a75a9a6a65a9c6a6da9e6a91a9f6a81aa26a8daa56abdaa76ac9ab56a85aa86aedaa66ac1ab36ad1ab1fffdab66addab86ae9ac06af5abc6ae5abe6b05abf6b09ac36b11ac66b15ac76b21ac96b41ad26b51ad16b4dad86b59ad76b55ada6b6dad96b71add6b7dae26b85ade63194ce4214c8120c03fffffdae06b8d8c86b91ae66b9dae56ba5ae86ba9af76bc9af56bc5afb6bcdaf66be1af96bd1afa6bf1afd6bf9b016c01aff6c09b046c19b076c0ffff6325b086c2db0a6c15b136c49b146c59b096c55b176c65b1c6c61b1e6c69b1d6c6db206c85b1f6c91b226c8db256c9db286ca5b266ca9b2c6cddb336ce9b2b6ce1b3463294cf421cc6e20bc3eefffd8cd633db366ce5b356cf9b3b6d05b3c6d09b456cf5b406cfdb436d29b466d31b476d2db446d21b566d25b546d35b5b6d55b586d65b576d6bfff632d8ce6d75b5f6d71b5e6d8db616d81b646d89b656d99b686d9db6a6da5b6c6dadb6d6dd5b786db9b776de5b766dedb7a6df1b7e6df5b806e05b826dfdb836e11b8663454d44218c7020c83effffdb8b6e15b876e298cc6e21b896e31b8d6e39b8f6e59b9b6e65b9a6e5db986e85b9c6e75b9e6e7dba26e81ba76e8dba46ea1ba56ea9ba66eaffff634dba96eb1bad6eb9bb76ebdbbb6ee5bba6ef5bbf6ec1bbc6ee1bc16ef9bc26f01bc36f11bc56f29bc76f19bcb6f31bc96f3dbc86f39bdb6f35bd06f61bdd6f65bdc63414d34228c6f20d83f5fffdbda6f79be06f85bdf6f89be36f95be76f91be66fa5be86fadbea6fc5bec6fb9bef6fb5bf26fe5bfa6fc1bfb7001bfc6ff9c016ff5c026ffdc03701ffff7025c047015c087019c0a7031c0b7035c0e7049c10703dc11704dc1a7075c1c7081c227085c1f7095c1b7079c237091c2670a9c2770a1c2970b9c2b70b1c3b63494d64220c7120c43f0fffd8d870c18d470f1c3d771dc3e7725c407721dca772ddcc773ddce7735dd17741dd2774ddd77761dda7751dd97755dd6776dddc7779de17783fff63558d67775c3f777dde2778dde57799de477b1de877a9de777a5deb77c5ded77c1df277b9df377d9def77d1df577dddf977e9df877eddfc77f9dfd7801dff780dc41635d4d54234c7420cc3f1fffde017809e067815c427811e0a7821e0b7831e077825e117839e0d783de10784de157849e167851e177865e1a7861e1c786de1d7879e207885c44fffde1f7889e237895e287891e26789de2978b1e2b78a9e2d78cde3078b9e3278bde3478d5e3878c5e3778f5e3678e9e3c78ede3978f9e4078fde437905e427915c4363694d7422cc77210c402fffdc457921e477925e447919e4a792de4c7935e51793de527939e507959e55794de54795de5a7965e5b7975e5c7981e5e797de65798de587985e64fffde627121e6879a5e677999e6a79b5e6b79b1e6e79c5e6f79c9e7979cde7079d1e7579d9e7a79e1e7c79f5e7e79dde8079fde837a09e847a15e7b7a19e887a1dc4663714e2423cc7221044007a07fff5399c4c7a25e8e7a29e8c7a35e8f7a2de907a4de947a45e927a55e967a61e997a69e9e7a6de9d7a71ea47a5dea27a8de9f7a85ea07a9bfff7a954d97aa5c477a9dea87aadeaa7ab1ead7ab9eb57ac1eaf7ac5eb77ac9eb37ad1eba7ad9eb97af5eb87af1ebb7af9ebf7b05ec07b1dec47b15ec37b25ec67b21c4a636d4e34230c7620d03f371358e1fffdeca7b2d4e47b09ecc7b35ece7b41ecf7b45ed27b4ded47b55ed67b61edc7b6ded77b75eda7b65ede7b85ee27b7dee37b91ee07b994e5fffd8e47145ee77b95ee97ba1eed7badeec7bb9eea7bbdef07bd1ef67bc9ef17be1ef37bddef57be5efb7bf9efa7bf1f017c09efd7bfdf007c11f0a7c15f037c1dc4963654eb4238c842110403fffdf09712df067c21f0c7c2df0e7c35f107c4df127c45f0f7c51f167c55f177c61f1a7c6df1d7c65f207c71f1e7c7df227c85f237c9df247c95f29714ffff7cadf267ca1f2d7cc5f2f7ca9f2c7cc1f327cb9f337cd9f357ce5f377cd1f3b7ce1f3c7ce9f3e7d09f437cfdf417d01f3d7d15f487d11f467d1df497d29c4f63994ea4250c7320e83f2fffdc557d2dc527139f4c7d35f4e7d3df517d49f587d51f507d59f577d55f537d65f5a7d6df5c7d7df5d7d79f607d85f637d91f657da9f687d99c5cfffdc507d89f677dadc5d7dc5f697db1f6e7db5f6f7dc1f747dc9f767dddf7b7dcdf797de1f7c7dd5f7a7dfdf7e7e01f7d7e05f827e15f887e11f867e0df897e29c5e63a94ef424cc752108401fffdc5f70bd4da7e2dc607e1df8c7e35f8e7e49f907e45f957e3df937e61f997e51f9a7e59f977e6df9f7e71f9e7e75fa07e85fa27e8dfa87e91c2dfffdc615361fa57eadc627e99fa77eb5fa97eb1faf7eb9faa7ed1fb07ec5fb27ed5fb67ecdfb87ee9fb97eddfbb7ef1fbe7ef5fc37f01fc27f11fc17efdfc67f29c6363894e74284c7b21004047f15fc9fffdfc753a1fcb7f45fc87f31fce7f35fd57f51fd07f49fd67f75fcf7f5dfd97f61fd37f71fda7f6dfde7f89fdf7f85fe07fa5fe37f95fe77fb3fff5371fe47fa9fe67fb5feb7fbdfe87fb9ff27fc5ff07fcdff67fd5ff77fe9ff47fe1ff97ff1ffd7fee0017ff9fff8002004800e0028022005802e0068031c65638d4ec428cc7820dc3f6fffdc66802a007803e009803a00d804a0118042013805201680560178062019806a01b80720208076021807a025808a024807e026809e02380a7fff80aa02c80a202b80ba02f80c5c6880b603280d203380de03580e603680ee03080ea03880f603e80f204180fe042811204c810e04781020458126046812204a812dc64639d4e94290c8221184054243fff813a04d53ba051814204f814e0528152056816605b815e0588172055816a05e818205f8176062818e0618192065819a06981aa06781ad4f1fffe06c81a206d81b903581ca07081ce06f81d207181de07a81f607681d607c81e607f820207b820e08481e207e8206086821e089820a085822208b822a08e823dc6a63a54ed4254c8321244088233fff719e09182420938236095824a096825e0948262099826e09a827209d827e0a2827a0a0828e0a182920a5829e0a882a60aa82b20a682affff82c1c6d82be0ad82ba0b382c60b282e20b482da0b982d60b782f20ba82ee0bd82fe0c0830a0be83060c383120c883160c7831a0ca832e0cd83260cf83420cc8339c6b63a14f042a0c88211c40671b1c708347fff8349c69834e0d583520d6835e0d983720d8836e0da837a0dd837e0e283820e1838e0e483a60e683960ea83ae0e783b20e883bbfff71b9c8171f60ef83c60f083b60f383d20f283d60f783da0f883ea0f983ee10084060fe840e10284121058422106842e107842610a843210d843a111844210f8461c7e63b14f34288c86213c40efffe1128456119844e1168452123846a117882220a882620b883620c884620e883e213884221288522188856216885e219886a21c887621b887ffff846e21e888222188ae222888e22988aa22c88ba23388c222d88c623288d222f88d623888de23988da23a88ee23d88fe23e88f2240890a2448906243893224e8471c8563955034294c872128409fffd8ed53d5c80847e24d894624b892a253894a24f894225489622568956259896a25b897625e8972262895e25f8986264898e260899626b89b54f2fffdc6f847a26c89bd8b489c226e89c627389d227289da27789d627989e227a89f227d89ee27f89fa2838a0a2808a062858a2e26a89262288a1a2848a3628c8489c8363b94f84248c89212040763affff8a3d8ef849a28e84862908a462948a4e2958a4a2998a5e2988a5a29a8a7629f8a7229b8a7a2a08a8a2a18a922a58a8e2a68ab22ad8abbfff648d8f1849e2a78ad21248ac22af8ac62b58ae22b68aca2b38ade2b98aea2bc8aee2c08af62be8b0a2bf8b062c58b122c78b362c38b222c68b3e2ce8b462d084a1c7f63cd4f642a4c8a211440ffffd4f4721a12b8b4a1298b4e2d684962d58b5e2d48b7a2d88b662da8b6e2dd8b7e2e08b722e18b8a2e38b962e68b9e2e48bc62e88ba62ee8bbd4f7fffdc8784aa12e84b22f08bce2f28bd22f68bd62f88be62f78bee2fa8bf23008bf62fe8bfe3018c1a3058c0a3038c123078c4a30a8c3e3088c263138c4231684bdc8b649550441f0c8b212c40a6492311720bfff84b631c8c563198c523188c6a31d8c6e31f8c5e3228c7a3208c863248c8e3258c9a3278ca232b8ca63308caa3328cc63388cd3fff84c19278cd9c888cde3338cd633a8ce633e8cfe33c8cee3428d063468d1233d8d0e3458d2e3498d023478d463488d2a3538d323548d4a3558d663578d6a35c84c9c8a64995054298c85213040bfffdc8f84c63588d7e1358d8235684ce35d8d8e35b8d8635e8d8a3648d963688d9e3668db63698dae36a8dca36c8dce3748dd63768dde37a8de7fff84d9c7184de1428dee3788df237d8dfa37f8e0e3808e063828e123868e1e3858e263888e2a38b8e5e38c8e3638e8e563948e4e3988e823968e6e3a18e6a39c84d1c8464a14fd429cc8c213440c32463a2fffe1458e6639d8e7a3a48e7e3a58e8e3a78e9a3a88ea63aa8eae3ac8eb63ae8ebe3b48ed63b88eda3b78eea3b98eee3be8ef23bd8f07fff32363bf8f0a3c08f0e3c68f160fd8f123ca8f2e3c78f223c98f323cd8f3a3d68f423d78f3e3d58f623dc8f663da8f6e3df8f7a3dd8f863e08f8a3e38f963e48519c8c64a550842b0c8e213840d7227fff7252147850e3e685123e78fa63e88faa3ee8fae3ec8fbe3f68fde3f08fb63f18fe23fa8ff23fe8ff63fb8fe63ff9002401900a4039017fff7301ca4852a14f9012409901a150901e40a903a408903240b9036410903e411904a4179066418906a41b907241d907e420908641e908a4239092427909642b8521c8e64a950642a8c8f2140410fffd92e32498f064ad92c70d1c3370c9c3171c9c7371d5c8d7241c74724dc91725dc927279c9f7285ca07295ca67289ca8729dcbf728dcc17308c90fffd92d63c9cad63758b3730dcaa7259c767151c357051bf36f45bb16e41b6f6d39b2d6c31aeb6b29aa96a21a676919a2568119e367099a1909a42890b2429852dcc464bd5094258c94214c4128527fff90aa42e90be14d90b6430853243390ca43190f243a90e243990ee44290f6440911243e90fe441911e446910e44c912a649912264c992bfff853a44585461539126452913644b913a44f9146453914245e916a45b917e45c91764619196460918a463919266a919a64d993a66b99b264b91a646799ba46a8549cc764c150a42acc932144411855215691a246dfffe46e91b246f91c247191ae47291d247b91f247e91f647f92064839202482921266d9216486921e68c9a3e68e99ce66f9ab61559232158fffe4889236489922a48e922e48f92464909272493924a49f92764a2928249e928e4a692a24a1929668b9a4268d9aba69699d665292ae6509ade4a48599cc861e54dd425cc5b20603d9fffd50763d616392aa4a9929e64f99466549962653996a65599766579966656997265e996e6639986670997e67199d26949ab26b09ac66af9ad7fff542e16563ee4af92b267299da4ad99de67899ee67999ea67c99f667f99fa6809a0a6919a566849a4a6939b3a6cf9b466d09aca6979a666989a7269b9b364ae8591caf64c550d438cca22148420fffe15972a5cc5731a169855e16792524b792c24b192ca69d9a6a6a39a7e6a09a7a6b39a966b99aea6a19ad26b89ada6bc9af66bb9b0a6d29af9cc9715a15afffdcab856e16892ce16a92d24b692d66c492f66c09afe6c69b066d39b526d59b6a6d69b5e6db9b726d99b766d89b7a6df9b826e19b8e6e29bba4c185adcca63794db4244c5c20683da62c98b540ee11dfffe1209b958b69b9e4c09bbe6f09bce6f19bd26f89bca6f69be66f59bfe6f79bf66fa9bf27009c066fb9c1a6fe9c3e7029c41932651616e426617092fffff626a7039c127089c467129c4e7149c567179c6a7189c5a71b9c6671c9c7a71d9c827219c166e49b0e6a29a066609c7e7229c8e4c284e9cb162dd47840d8bf81edc37684e58b992fbfff84ee724930e7279c964c69ca67269cc27349ce67379cca7369cc67339cd67389cea73e9cf673b9cf27419d0273f9d0e7429d124c464ce16c85b67469d17fff93224c59d227479d4a7519d5274a9d4e7569d5e7599d5675a9d767589d7a7619d7275b9d827649d7e762bb2eecebb367639d9a4c984e1c9562e947640dcbf91ee0377fffd0af62e213e932a13c9d9d4799da276b9d967729dda7699dd27739dd67789df67799dfe7779dfa7809dea77b9e0a7839e0677c9e227869e13fff42b617163d2175933147c9e1e7859e2678a9e567949e4e7979e5a7989e7279b9e6679a9e7a79f9e2e76a9d267289c1e6e69b166a49a0e6629ea679d9e824cb85bdd0164d150c4390ca32184421931e4cd8613fff9e967a29e867a39e9a7a49ea27a79eaa7ac9eb67b49eae7b69ed67b79ee67ba9ee27bb9ef67bc9efa7bf9f02a8a9f06a8baa3a4cefffe174934a7c39f167c29f127c89f1e7ca9f1a7c99f2e7cd9f5e7cea0e27d59f5a7cc9f6a7ddaa32a8d9f667db9f727deaaaeaacaa3ea90bb4aaad9f624cf85c9cac64d550e4158c9621544145443fff64ee17393461769e327e09f8e7e19f9e7df9f8a7e59f927e69fae7e89fb27ed9faa7f69fba7ef9fde7f89fa67fb9fe67fa9ffe7fc9ff7fff544618563de187937e7fea00e800a00a808a006806a01e80da012809a01680fa02e7f09f3e7ae9e3676c9d2e72a9c266e89b1e6a69a16664bb46aaea02a4d38619d22651951442b8c9b2168419fffe4e172c218e93824dea032811a05e810a062819a03a81ba07281da07a81aa07ea92a08a823a082aafaac6eecbbbeaccbbbaef0bbcaacdbc3ffff862a4e99389d23938e827a086828a092825a0aa829a0ae826a0b682ca0ba83aa0be839aa56a94ab3aacfaac2aedbbcef13bc42f0dbbd2ed3bc46ad2a0c24e48621cb2651152642c0ca4218c422fffdc7786243f963e618c925618b91664d093564d4a0ca83ba0f683ea10683ca0c6842a122840a11a845ab42843ab46aeeabbeaf3ac46af1acc3fff863c3f464da177740e18d93964e6939e4e8a0fe84493b6847a12684da12a84ea14285fa16a84caa5ab31aaceaf0acbeab6abd6adaaae6a98bcbab32a12e4ea8641ccb651d52543b8cad21b042b63e217cfffe45463da17893c617a91d64d793b284fa16e859a18285da17a85cabee863aade861aad6867ac3a862ac52b13ac4ab18ac42b0facf5948652619493affff857619193ca4ff93ce4f0a192866a196869a1aa86ba1ba868aa46ab2a1be86dacceb50abdeb15acd2af4abcaad3aad2a93bd46b16a1b250385edd2463f54bc41dcc3a1fe43b863fa192fffe19993be872a1c6851a1d2870a1f687aa1ee881a20287ca1fa883a20a87fa222886a21688aa212889a21e88ca236891a23e88ba26d94b8656500fffe193a27688ea2728a1a27e89ea2828a2a2928a6a242873a14e833a04a7f19f427af9e3a76d9d3272b9c2a6e99b226a79a1a665bcc6b54a2a25018659d0263e94df4268c5d20703dbfffe509869a8a794124d6a28e8a9a2ae8a5a2b28aaa3028b0abdab52a2f28adac72b35ad46b53a2f6b55bc52f32bd4ab5ebb3ef30bd4eb57bcd3fff9376505940a17ea2ba8bea2fe8c2a3068c3a3128c6a3fa8c7a406a97ab52ab8abe2b17abe6b36ad5ab71bd3eb5abdd2f55bcd6f15bbd6ed4bd5ab79a3fe506866dd2765295244398ca52190423fffc81962f103a51edcb372b9cb472d5ccc7339ccd734dcf3733dcf1735dcd073b9ced73b1ceb73a9ce973a1ce77399ce57391ce37389ce1738194c5457fff206dd29741109b7349cb97261c7c716dc3a7065bf86f5dbb66e55b746d4db326c45af06b3daae6a35a6c692da2a68259e8671d9a6bddabb5a316508865dcef64e54f942c4c7920e03f7fffe13f942e8ca51ea8dd948e8c8a32e507a40a900a412903add6b72adceb77ae4eb94addab7fa41af36bd5ef73bdc2b92bddef72be4ebb3bec952786624f49442907a423fff942a90aa41690ca43a912a42ea9aab56b37ac66abbad66b1babf6b74ae56b99becef78bdc6f50bcbef0ebbb6eccbe46b98a43650c8505cf062ed47e40f4bfc1eec37a64ea1a8fffe4ee869650d866a49693da4f5a24e892a252911a426914a48691fae5eb1eadeab5bad76b9baeeab9aaedebb8aed2bb6af5abb9aef194d869ffff8672516944650e93621a9a43e520a4828e1a442941a456afaaa66abaac6abbbad62bd5aef6b96adfab5face2b1dabfaad9aaf2a9bbed2c38a48e4f786add2664f14fa42d4c7a20e43f886b6521fffe1b0948a525a2568c9a45e8cca45a924a44e922a49a940a512946ab5aad7a50aad8ab6ef58bde6f92be52adcbe56f98be5efb5beda1aa86cffff949252694a2896a3368cea516925a4aa927a50e947a526948aaf6a9cab76afcad72b1faefafb8bedef96bdd6f54bccef12bbc6ed0c05abd8a53653086b1d0764dd50042ccc7e20d43fcfffe19d94a594ea1d68afa2ca8b4a2c6928a4a68cfa34692da4ba92ca4be94aa4c294ba4ae94ea53e94ca542951a54a956a552961a58a964a58ffff654e52c86ba967a596966a5ae96ca54e934a4628d4a3428b3a25e876a14a834a04e7f29f467b09e3e76e9d3672c9c2e6ea9b266a89a1e666beeabd9a5aa52786bdd09653d528439cca6218842486dffffa5a696d8722955953e96fa5ba52da5a2bbfade2ba0af52bf6af02bdbaf5ebdaafdebf8afd6f16bcdef9ac056fd3bf56f99bf52fdabf5e544fffe1b1867a970a60e9829506971acf2b3aad82b9fadf2bddae76bfaafeeb61afe6bfdaf7f017b1e6fd8bef6f9cbdeef5abce6f18bbdeed6bf6ec58a61254286d1d2865415174278c95215041342cbfff94aa54364e2548867e58494be854a3568d2a61e985abfeb20ae8aba1af06c39ae7ac3cae72c3aaf72bfcb17ac16b0f6c3eb16ac59b173fff42d195286864f8951650f9532973aa76583a6268e2ab7eba3aafab00ad8ab21b0debc2affebdeaf0eba4adeeb65ace6b23ac0aadeab02a9fbf72c5da61a5858719cb6654552943a0ca72194425fffdd06951a514a34dcd1a63298ba62a988a6429a4a81e9a3ab82ae1af82bc4ae96bc5af1afb9af86fbbbff2fd9bfeaff9bfe2ff7bfdaff5bfd3fff7352855749658696968e0a63a972a55e931b0669a5a71a9c5b002c40b0eec5bb17f057b27701cb1f2fd6bf0afa1be02f5fbcfaf1dbbf2edbbfeec3fa826549872dd08659552a4394ca8219c4266556547fffe8dea37e587a38e8e4a39a8e5a3a28e9a3aab63af22b64bff6be2af92bfeaf9afdeaf96fffc01301ac06303bc0eb039c0e3037c0dbfff655a8d6a82254d96268eba63e974a56a932aa7a9a6aafe9c4ac06bc7af9eb22ae9b058b00b019c002fdfbefaf9dbdf2f5bbceaf19bbe2ed7c0f2c17a72258a86c9cf2659952b43a4ca92198427fffd90063f191f647991d647191b64699196461917645991564519136449911644190f643990d643190b64299096421907641990564119036409968655193dfffd901637d8bf627987c617183b60697f95f617b75e597755d517335c496f15b416af5a3966d593162b58295e957215a75619565c166cbba81a5888689d2b64894e14260c5f20783dd96925a6fffe9e5a71e54ba72a9e7b00ebe3b06ac1bb062c1cb07ac1dc16ac20b086c23c06f041b07f01dc0f705dc3030bfc17305fc2f30bbc2ea55096a658ba69ffffa39e977a636b40b01ac9aae0acbeb106cdcb1a6c7db09ece0b3f705bc0ff01ebffafddbef2f9bbdeaf59bce2f17bbdaed5c2f6cbfa7a25ac85e5d2a63fd4be41e0c3c1fec3bafffd07ea5fac2296329759636978afa2c60b096c9cb10ac9fb186c62c096ca1b26eca2c10b020c0fb05ec18307fc187040c1f3063c1eb079c1e25a841f7fffa82eb7da72e9a996aab3bb006c9eb09ac7eb10eca0b192ca3c2fad00b30306cc11b02ac026fe8bf1efa6be16f64bd0ef22bc06ee0c1fad21a65259086d5c9d64f94fc42d8c7d20f03fb72e150f657bfff544dcf47355cb77359cf573d9cd973ddd0573e1d0b7401d0a745dd0c7435d0e7445d2d743dd317449d2c74b9d2f74cdd307615967fffd4ff5379d357441cf97361cba7265c78715dc367055bf46f49bb26e45b706d3db2e6c35aec6b2daaa6a25a68691da2668159e4670d9a2c1eed1ea79a52e871dd87655d519416cc972158415744d969fffd96c7369cfb746dd147455d187471d167465d3674c9d3474e5d8974e1d3c7619d8a763dd8e762dd887631d927635d907645da7769bfff76519416481d3b7469cfe7375cbc726dc7a7165c38705dbf66f4dbb46e4db726d45b306c3daee6b35aac6a2da6a6925a28681d9e667159a4c30ecdfa7a65ab8729da865a952c43accaa21a442874fbfff6f5509d757dd3a7575d5c756dd5a7565d58755dd567555d54754dd527545d50753dd4e7535d4c752dd4a7525d48751dd467515d44750ddaa764d0b7fffdd377479cfa7371cbb7269c797161c377059bf56f51bb36e49b716d41b2f6c39aed6b31aab6a29a696921a2768199e567119a3c306d01a8325c5868dd6064854e0427cc5e20743dc945658efffe8eea3b28efa3b68f0a3ca8f3a3d2b44ad0eb42ad06cabacfeb3eb112ca8b31ecc6b292cc4b30ecc2b306d22b48ed42b2f6cbcb4fe517fffe5c9a2d68f6a7269aba656a0ab50e935a466d1fb116cddb316cacb1eac63b122c28b01ebe9af2aba7ae0eb67ad1ab25ac12ae3ab0aaa1c30ad40a7b658f8731d9a656151a42ecc98215c416969ffffa73295da4d995aa7369cea73e9d5a74b04ba74eb81ae02b84c1f6b85ae1ab88c087062c203081c20b0c4c20f0cfc31708dc32b0dcc36ffff65668d7a8365afa6468f5b1ee976a562933b0929adb37a9ebb482cffc32ed41c213068c11f01fc016fe3bf0efa2be06f60bcfef1ebbf6edcc376d82a7425b08735dab65ad53043a8cae21a042c91ebfff62f5cfd84f64f994ae47394ce54a95e257793fa51295d257395ca57195c256f95ba56d95b256b95aa56995a2567959a5659592563958997076561e9971e5ae964bfff953a532944e4fd93724bb926a4799162437905a3f58f523b38e4a3718d4232f8c3a2ed8b322ab8a2a2698922227c31ad81a6aa5758501cfc62f947d40f0bfb1ee8379fffe993a65e9d4a7b2558a7be9eea7aac2aa7c70aea7d2c29aea7089c19ec2db0aec7fc2970a4c28f0a2c2870a0c27f09ec27709cc26f09ac267fff954a8d8a83a99aa7768f7b20e97aa566937b6129a8b386c49b4930dec336d02c22f06ac127026c01efe6bf16fa4be0ef62bd06f20bbfeedec2a6d44a7ca5ca87addac65b552d43b0cab21a8429fffe1b6a66ec82a649d9bb19a97bb196c80b2130e0b22b028b22f0e3c222c85b206c89c3970e2c37f0e4c413103c40b101c3870ffc3fb0fdc3f1daefffe1e8a6c2beba3e6c47a662c68b016d07b60eca7b39acc9b4a30e6c31f0a6c217064c10f022c006fe0befef9ebdf6f5cbceef1abbe6ed8c402d03a83e5cb8739d9665715124280c992160417fffe1ec96528d9a46a938a4e69aca5729b4a6729aea6c69afa7c29f6a6ca9b5a7d69f3a7e29d6a8c69f7a7e6a2ea8b6a2ca842a11a8a6a28a89ffff873e591a84e9ffa7469b3a67a979a57a93aa46e8fba36a8b7a262877a15a835a0527f39f4a7b19e4276f9d3a72d9c326eb9b2a6a99a22667c3aecfea8aa5c687a9da965b952e43b4cac21ac42afffc83d74f61b886821b992f21bd94c6c67a3c7105b1ab0acb1aefe4c5bec6db1b30aac39f16ac3a3168c59f166c597164c58f108c587160c57c86d76b7fff869217f879e1d1b4125359732ce2b61a9b6b496d46c41b0eac3270a8c21f066c117024c00efe2bf06fa0bdfef5ebcf6f1cbbeeedac5a6c6fa8ce5b28709d42650150242e8c8020fc3fe97221eda3eaca5fffe8f8b21ed2eb21ad27b4a70ecb4bf0eeb4c3107c44712cb49b12ac4a7128c49f126c497124c48f122c487120c47f11ec477fff8726c4ba84ac8da766ca696d6ce4b026d05b323162b4aad45c4270e9c3230a7c21b065c113023c00afe1bf02f9fbdfaf5dbcf2f1bbbeaed9c4aed89a8ae5d187cddb765c553543d0cb321c8431758ffffa76293ba7f29faa8caa2fa8d2c88a8c2c8cb33ecceb336cccb32eccab42ed0ab426d08b526d06b5a2d67b59ad65b592d63b58ad61b583fffa471d5ea2e29fda76a9b7a666a15b61693cb51ed2db432ce3b346ca9b23ec6eb11ac2cb012beaaf26ba8ae1eb66ad16b24ac0eae2ab06aa0c4b6d6aa8d65ce87c1daf65bd53143c0caf21b842dfffe1d0870e534545a1d3a2e65199546c0cb02ec0ab436c08b39ed50b53ed32b4aed4cb52ed4ab5aed48b53ad87b632d8bb7a2de7b79ade5b793fff54621ba954e17d857259595eaa16b636d6cb536d33b43ece8b342caab23ac71b132c2fb03abedaf32babae2ab69ad22b27ac1aae5ab12aa3c5d2deba8de5cf87b9db365cd53243bccb021bc42e9557fffa67ece5b2be996b3a6ceab3aececb3b70f0b3c310ab3bb10dc43310bc53314bc52b149c523147c51b145c513143c50b141c50313fc4fa9dcfffec4da862cf1b242d13955ecaeb4b2d6eb55716db7ab130c44b0f1c3430afc23b06dc13302bc02afe9bf22fa7be1af65bd12f23bc0aee1c53ed88a8e25b38749d98658951d42e0c9f217841d417507f42fd0befffd07a43710b943050d943610d743590d543510d343490d143410cf43390cd43310cb43290c943210c743190c543110c343090f1fffd0bc427107b41690394060ff73f58fb53e50f733d48f313c40eef3b38ead3a30e6b3928e293820de73718da53610d633508d213400cdfc5aedf0a7fa5938751d97656d51e4374c9c216c41a857a182fffdd3f76668b69461db1926ecb0c4bb132b2b710fb2c71d3c537151c5cb1cfc73b153c5bb16cc72b1c9c7231c7c71b1c5c7131c3c70bfff7675d619741d4086021d7b2ce537a6e2d8ab7a7170c53b12fc43b0edc3330abc22b069c123027c01afe5bf12fa3be0af61bd02f1fbbfaeddc736d69a85251a87bddb065c953343c8cb121c042f857e1c0fffe51e436a95b95514fbb3becf5c4cf1b6b34b1b4c553175c6c7171c6bf1aec6b71acc6af1aac6a71a8c69f1a6c6971a4c68f1a2c687fff438151b974e1d585829bab43a538c72ed6db7b7177c543135c4530f3c34b0b1c24306fc13b02dc032febbf2afa9be22f67bd1af25bc12ee3c6c2d8ea85e5ad87c5db265d953643d4cb421cc432a75ffffb3cad51b54e1d6b63ed90c55ad93c65b195b647193c64b191c64318fc63b18dc63318bc62b189c623187c61b185c613183c60b181c603fff8766c4aa8dad31b442cd4b64ad70c7331b3b54b176c557134c44f0f2c3470b0c23f06ec13702cc02efeabf26fa8be1ef66bd16f24bc0eee2c65edeca76e5cd87d1db565d553443cccb221c4430fffe1d8965a57987e2539a5f6d169662cf3b65ed12b446d94b6d2db3b6cadb1b65adafb6badadb6b2dabb6aada9b6a2da7b69ada5b692da3b68bfff87721bb955a5b195dadef974aa19b67ad6fb552d3bb46acf9b362cb7b25ac75b152c33b04abf1af42bafae3ab6dad32b2bac2aae9ab22aa7c6cadb0a8e659787c9db865d152f43e0cb721d8435fffe559956adbf657e55ba4f6c509572c4eb4d2dd8b656db5b756db6b74edb8b746dd0b73edceb736dccb72edcab726dc8b71edc6b716dc4b70d977fffe57c96da5d69666deea876db7b662d71b55ad35b452cf7b35acb5b24ac73b14ac31b042befaf3abadae32b6bad2ab29ac22ae7ab1aaa5c6e2dd4a806560876dd9e657551c436cc9a2164418fffe57d96d21f9975299d975ed58c6e71d1c7431d2b4631d5c7531d8c8d7234c8cf232c8c7230c8bf22ec8b722cc8af22ac8a7228c89f226c897fff958657b966e5bda702d72b7c60fcc76b1bec67717cc56f13ac4670f8c35f0b6c257074c14f032c046ff0bf3efaebe36f6cbd2ef2abc26ee8c8dad5ca80a5d587dddb665f153b43e8cb921e0437a6e69bca6ef1dfa6fffffa6f6c94c6631d9c8e31d7b4df23ac8df257c95b23cc8ef253c94b251c94324fc93b24dc93324bc92b249c923247c91bfffa77aa3ba86a9fbb5d3239b7ca97cc75b1b5c653173c54b131c4430efc33b0adc23306bc12b029c022fe7bf1afa5be12f63bd0af21bc02edfc952dd2a6fa5d987d5db465e553843dccb621d4434737ffff7609d81736dd7f75f9d7d75f1d7b75e9d7975e1d7775d9d7575d1d7375c9d7175c1d6f75b9d6d75b1d6b75a9d6975a1d677599d657591dbb7673fff7589d41747dcff7379cbd7271c7b7169c397061bf76f59bb56e51b736d49b316c41aef6b39aad6a31a6b6929a2968219e767199a5c962dd7a8ea59a86f1d8365095014300c7f20f83fd650dd848712dd6fffed5aa682dda947edf8b766df4b9f2df7b7cedf5b9e2e77b9dae75b9d2e73b9cae71b9c2e6fb9bae6db9b2e6bb9aae69b9a197a87dbfffa87e5d87476df6b772dbbb66ad73b566d38b45ecf6b356cb4b24ec72b146c30b03ebeeaf36bacae2eb6aad26b28ac1eae6ab16aa4c956e79a8f259c86f9d8064fd4fe42f4c7c20ec3fa960659dfffddba86fe59e96de5ff96e25dc96ea5fb96e65da97e25f797da5f597d25f397ca5f197c25ef97ba5ed97b25eb97aa5e997a25e7979bfff768e1da977e5bc9686580957e53b94764fc936e4ba9266478915e43690563f48f4e3b28e463708d3e32e8c362ec8b2e2aa8a26268891e226c8f6df9a8fa5f987f1dc065fd53943f4cbc21ec43afffe5dba8f6a44a77ea1ba98aa61a872a20a97aa3fa972a5ba96aa59a962a57a95aa55a952a53a94aa51a942a4fa93aa4da932a4ba92aa49a9225defffea46a88ea03a7869c1a68697fa57e93ea4768fca36e8baa266878a15e836a0567f49f4e7b29e467709d3e72e9c366ec9b2e6aa9a26668c966e7ba9765fa8775da0658d5224384ca0217c41efffdd9f877b2218706d76960ad39c87321bc6df219c863217c85b215c853213c84b211c84320fc83b20dc83320bc82b209c823207c81b205c813fff76921c5b5de1e5c96b23eb782536c76f1bac667178c55f136c4570f4c34f0b2c247070c13f02ec036fecbf2efaabe26f68bd1ef26bc16ee4c86ae7ea99a5bb87e9db965e153743d8cb521d0433fffe5fd970ae01a812d9cb66ee3f9776dddb7eee3bb8eae39b8e2e37b8dae35b8d2e33b8cae31b8c2e2fb8bae2db8b2e2bb8aae29b8a2e27b89bfff9782e7aa87a5be968adfab76edbab666d75b55ed36b456cf4b34ecb2b246c70b13ec2eb036becaf2ebaaae26b68ad1eb26ac16ae4ab0eaa2c972e3da8025fc87f5dbc65ed53a43e4cb821dc436fffed78b5f7242b5e6a60b5eb21dcb0725bc9772becaf72bccaef2bacae72b8cadf2b6cad72b4cacf2b2cac72b0cabf2aecab72accaaf2aacaa6a41fffedfeba02e3cc97b23fc87adbcc7731bbc66b179c563137c45b0f5c3530b3c24b071c14302fc03afedbf32fabbe2af69bd22f27bc1aee5cafed7ba97e5c3877dda565915234388ca1218041ffffdd208586e22a70addeb87ee1eb7f2e1cb86ee1ab866e18b85ee16b856e14b84ee12b846e10b83ee0eb836e0cb82ee0ab826e08b81ee06b815dbd87eee7fa88ae40fffedfdb77edb9b676d7cb56ed3ab466cf8b35ecb6b256c74b14ec32b046bf0af3ebaeae36b6cad2eb2aac26ae8ab1eaa6c98ee21a7825a38589d21638149f4178c1d1f7039bfffea678792e3eb90ae1dba8eea2ba86ea0ba7ee9eba76e9cba6ee9aba66e98ba5ee96ba56e94ba4ee92ba46e90ba3ee8eba36e8cba2ee8aba27fff8786e81a886e43b882e00b786dc0b67ed7eb576d3cb46ecfab366cb8b25ec76b156c34b04ebf2af46bb0ae3eb6ead36b2cac2eaeaab26aa8c97eea7a98e5fe87fddbe65f553c43eccba21e4438879a60154872c0fffeea4cb932e3cb8b2e1cb832dfcb7b2ddcb732dbcb6b2d9cb632d7cb5b2d5cb532d3cb4b2d1cb432cfcb3b2cdcb332cbcb2953effff2c3ba0a201c983241c88253ac77b1bdc67317bc56b139c4630f7c35b0b5c253073c14b031c042fefbf3afadbe32f6bbd2af29bc22ee7cb9aea5a9926008781da1658151f4378c9d217041bfffe9e3b80ae44b88edffb986e60b97ee5eb976e5cb96ee5ab966e58b95ee56b956e54b94ee52b946e50b93ee4eb936e4cb92ee4ab926e48b91ffffbaa2e85a892e45b892e03b78adc1b682d7fb57ad3db472cfbb36acb9b262c77b15ac35b052bf3af4abb1ae42b6fad3ab2dac32aebab2aaa9cb1ae64a78a60487f9dc366095414400cbf21f843d989e6269897fff878a6229886620987e61e987661c986e61a9866618985e6169856614984e6129846610983e60e983660c982e60a9826608981e204fffe603978a5c1968257f957a53d94724fb936a4b99262477915a43590523f38f4a3b18e4236f8d3a32d8c322eb8b2a2a98a22267891a225cb9eea6a996624878dda26585520437cc9e217441cfffee63ba1aec7ba12e83bb12e87bb0aec1bb02e7dbafaebdbaf2ebbbaeaeb9bae2eb7badaeb5bad2eb3bacaeb1bac2eafbabaeadbab2eabbaabfffbaa6e88b99ae46b896e04b78edbeb686d80b57ed3eb476cfcb36ecbab266c78b15ec36b056bf4af4ebb2ae46b70ad3eb2eac36aecab2eaaacb0aebfa8966058819dc566115434408cc1220043f97965e4978e645fffe5bf990a606990263f98fa63d98f263b98ea63998e263798da63598d263398ca63198c262f98ba62d98b262b98aa62998a3fff988e60297865c0967e57e957653c946e4fa93664b8925e4769156434904e3f28f463b08e3e36e8d3632c8c2e2ea8b262a88a1e2668916224c98aec3a9026418801dbf65f953d43f0cbb21e8439860e5c4ffff284ca0ee41ca07280c9ff27ec9f727cc9ef27ac9e7278c9df276c9d7274c9cf272c9c7270c9bf26ec9b726cc9af26ac9a7268c99ffffcba32c7b996181c993243c88a53ec7831bfc67b17dc57313bc46b0f9c3630b7c25b075c153033c04aff1bf42fafbe3af6dbd32f2bbc2aee9ca16ec8a9166468815dc4660d5424404cc021fc43efffe647ca9b2a5ca92e62ca8b2a1ca8329fca7b29dca7329bca6b299ca63297ca5b295ca53293ca4b291ca4328fca3b28dca3328bca2b289ca23fffcba72c5b99f286c997244c88e53fc7871c0c67f17ec57713cc46f0fac3670b8c25f076c157034c04eff2bf46fb0be3ef6ebd36f2cbc2eeeaca9eec6a90e644880ddc2660554043fccbe21f443cffff202c807200c7fedbdc7f71fcc7ef1fac7e71f8c7df1f6c7d71f4c7cf1f2c7c71f0c7bf1eec7b71ecc7af1eac7a71e8c79f1e6c7971e4c78eec9cbab2c8caa3287c99b245c893fffc78b1c1c68317fc57b13dc4730fbc36b0b9c263077c15b035c052ff3bf4afb1be42f6fbd3af2dbc32eebc80edc2a60254083fdcbe61f543c3fecbba1de4338cb2730acc27308cc1ffffcc17304cc0f302cc07300cbff2fecbf72fccbef2facbe72f8cbdf2f6cbd72f4cbcf2f2cbc72f0cbbf2eecbb72eccbaffffcb972c4ca8f282c987240c87f1fec7771bcc66f17ac567138c45f0f6c3570b4c24f072c147030c03efeebf36facbe2ef6abd26f28bc1eee6cc1aec5a90a6438809dc1660153f43f8cbd21f043bfffea88aa1ea86aa16a84aa0ea82aa06a80a9fea7ea9f6a7ca9eea7aa9e6a78a9dea76a9d6a74a9cea72a9c6a70a9bea6ea9b6a6ca9aea6aa9a7fffa9a2a47a89aa05a7929c3a68a981a58293fa47a8fda3728bba26a879a162837a05a7f59f527b39e4a7719d4272f9c3a6ed9b326ab9a2a669cc2eecaaa26648881ddc66615544440ccc22204440
open Friedland.Binary.PivotSteps
def mask := geometric 13068 13416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n104 := eval% (catRows 13068 (row 12 33 33 P) 104 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n104eq : catRows 13068 (row 12 33 33 P) 104 0 = block0n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block104n105 := eval% (catRows 13068 (row 12 33 33 P) 105 104)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104n105eq : catRows 13068 (row 12 33 33 P) 105 104 = block104n105 := by decide +kernel
def block0n209 := block0n104 + (block104n105 <<< 1359072)
theorem block0n209eq : catRows 13068 (row 12 33 33 P) 209 0 = block0n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 0 block0n104 block104n105 block0n104eq block104n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block209n105 := eval% (catRows 13068 (row 12 33 33 P) 105 209)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block209n105eq : catRows 13068 (row 12 33 33 P) 105 209 = block209n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block314n105 := eval% (catRows 13068 (row 12 33 33 P) 105 314)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block314n105eq : catRows 13068 (row 12 33 33 P) 105 314 = block314n105 := by decide +kernel
def block209n210 := block209n105 + (block314n105 <<< 1372140)
theorem block209n210eq : catRows 13068 (row 12 33 33 P) 210 209 = block209n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 209 block209n105 block314n105 block209n105eq block314n105eq
def block0n419 := block0n209 + (block209n210 <<< 2731212)
theorem block0n419eq : catRows 13068 (row 12 33 33 P) 419 0 = block0n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 0 block0n209 block209n210 block0n209eq block209n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block419n104 := eval% (catRows 13068 (row 12 33 33 P) 104 419)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block419n104eq : catRows 13068 (row 12 33 33 P) 104 419 = block419n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block523n105 := eval% (catRows 13068 (row 12 33 33 P) 105 523)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block523n105eq : catRows 13068 (row 12 33 33 P) 105 523 = block523n105 := by decide +kernel
def block419n209 := block419n104 + (block523n105 <<< 1359072)
theorem block419n209eq : catRows 13068 (row 12 33 33 P) 209 419 = block419n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 419 block419n104 block523n105 block419n104eq block523n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block628n105 := eval% (catRows 13068 (row 12 33 33 P) 105 628)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block628n105eq : catRows 13068 (row 12 33 33 P) 105 628 = block628n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block733n105 := eval% (catRows 13068 (row 12 33 33 P) 105 733)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block733n105eq : catRows 13068 (row 12 33 33 P) 105 733 = block733n105 := by decide +kernel
def block628n210 := block628n105 + (block733n105 <<< 1372140)
theorem block628n210eq : catRows 13068 (row 12 33 33 P) 210 628 = block628n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 628 block628n105 block733n105 block628n105eq block733n105eq
def block419n419 := block419n209 + (block628n210 <<< 2731212)
theorem block419n419eq : catRows 13068 (row 12 33 33 P) 419 419 = block419n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 419 block419n209 block628n210 block419n209eq block628n210eq
def block0n838 := block0n419 + (block419n419 <<< 5475492)
theorem block0n838eq : catRows 13068 (row 12 33 33 P) 838 0 = block0n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 0 block0n419 block419n419 block0n419eq block419n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block838n104 := eval% (catRows 13068 (row 12 33 33 P) 104 838)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block838n104eq : catRows 13068 (row 12 33 33 P) 104 838 = block838n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block942n105 := eval% (catRows 13068 (row 12 33 33 P) 105 942)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block942n105eq : catRows 13068 (row 12 33 33 P) 105 942 = block942n105 := by decide +kernel
def block838n209 := block838n104 + (block942n105 <<< 1359072)
theorem block838n209eq : catRows 13068 (row 12 33 33 P) 209 838 = block838n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 838 block838n104 block942n105 block838n104eq block942n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1047n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1047)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1047n105eq : catRows 13068 (row 12 33 33 P) 105 1047 = block1047n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1152n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1152)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1152n105eq : catRows 13068 (row 12 33 33 P) 105 1152 = block1152n105 := by decide +kernel
def block1047n210 := block1047n105 + (block1152n105 <<< 1372140)
theorem block1047n210eq : catRows 13068 (row 12 33 33 P) 210 1047 = block1047n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 1047 block1047n105 block1152n105 block1047n105eq block1152n105eq
def block838n419 := block838n209 + (block1047n210 <<< 2731212)
theorem block838n419eq : catRows 13068 (row 12 33 33 P) 419 838 = block838n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 838 block838n209 block1047n210 block838n209eq block1047n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1257n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1257)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1257n105eq : catRows 13068 (row 12 33 33 P) 105 1257 = block1257n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1362n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1362)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1362n105eq : catRows 13068 (row 12 33 33 P) 105 1362 = block1362n105 := by decide +kernel
def block1257n210 := block1257n105 + (block1362n105 <<< 1372140)
theorem block1257n210eq : catRows 13068 (row 12 33 33 P) 210 1257 = block1257n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 1257 block1257n105 block1362n105 block1257n105eq block1362n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1467n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1467)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1467n105eq : catRows 13068 (row 12 33 33 P) 105 1467 = block1467n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1572n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1572)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1572n105eq : catRows 13068 (row 12 33 33 P) 105 1572 = block1572n105 := by decide +kernel
def block1467n210 := block1467n105 + (block1572n105 <<< 1372140)
theorem block1467n210eq : catRows 13068 (row 12 33 33 P) 210 1467 = block1467n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 1467 block1467n105 block1572n105 block1467n105eq block1572n105eq
def block1257n420 := block1257n210 + (block1467n210 <<< 2744280)
theorem block1257n420eq : catRows 13068 (row 12 33 33 P) 420 1257 = block1257n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 1257 block1257n210 block1467n210 block1257n210eq block1467n210eq
def block838n839 := block838n419 + (block1257n420 <<< 5475492)
theorem block838n839eq : catRows 13068 (row 12 33 33 P) 839 838 = block838n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 838 block838n419 block1257n420 block838n419eq block1257n420eq
def block0n1677 := block0n838 + (block838n839 <<< 10950984)
theorem block0n1677eq : catRows 13068 (row 12 33 33 P) 1677 0 = block0n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 0 block0n838 block838n839 block0n838eq block838n839eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1677n104 := eval% (catRows 13068 (row 12 33 33 P) 104 1677)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1677n104eq : catRows 13068 (row 12 33 33 P) 104 1677 = block1677n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1781n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1781)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1781n105eq : catRows 13068 (row 12 33 33 P) 105 1781 = block1781n105 := by decide +kernel
def block1677n209 := block1677n104 + (block1781n105 <<< 1359072)
theorem block1677n209eq : catRows 13068 (row 12 33 33 P) 209 1677 = block1677n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 1677 block1677n104 block1781n105 block1677n104eq block1781n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1886n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1886)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1886n105eq : catRows 13068 (row 12 33 33 P) 105 1886 = block1886n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1991n105 := eval% (catRows 13068 (row 12 33 33 P) 105 1991)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1991n105eq : catRows 13068 (row 12 33 33 P) 105 1991 = block1991n105 := by decide +kernel
def block1886n210 := block1886n105 + (block1991n105 <<< 1372140)
theorem block1886n210eq : catRows 13068 (row 12 33 33 P) 210 1886 = block1886n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 1886 block1886n105 block1991n105 block1886n105eq block1991n105eq
def block1677n419 := block1677n209 + (block1886n210 <<< 2731212)
theorem block1677n419eq : catRows 13068 (row 12 33 33 P) 419 1677 = block1677n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 1677 block1677n209 block1886n210 block1677n209eq block1886n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2096n104 := eval% (catRows 13068 (row 12 33 33 P) 104 2096)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2096n104eq : catRows 13068 (row 12 33 33 P) 104 2096 = block2096n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2200n105 := eval% (catRows 13068 (row 12 33 33 P) 105 2200)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2200n105eq : catRows 13068 (row 12 33 33 P) 105 2200 = block2200n105 := by decide +kernel
def block2096n209 := block2096n104 + (block2200n105 <<< 1359072)
theorem block2096n209eq : catRows 13068 (row 12 33 33 P) 209 2096 = block2096n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 2096 block2096n104 block2200n105 block2096n104eq block2200n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2305n105 := eval% (catRows 13068 (row 12 33 33 P) 105 2305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2305n105eq : catRows 13068 (row 12 33 33 P) 105 2305 = block2305n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2410n105 := eval% (catRows 13068 (row 12 33 33 P) 105 2410)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2410n105eq : catRows 13068 (row 12 33 33 P) 105 2410 = block2410n105 := by decide +kernel
def block2305n210 := block2305n105 + (block2410n105 <<< 1372140)
theorem block2305n210eq : catRows 13068 (row 12 33 33 P) 210 2305 = block2305n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 2305 block2305n105 block2410n105 block2305n105eq block2410n105eq
def block2096n419 := block2096n209 + (block2305n210 <<< 2731212)
theorem block2096n419eq : catRows 13068 (row 12 33 33 P) 419 2096 = block2096n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 2096 block2096n209 block2305n210 block2096n209eq block2305n210eq
def block1677n838 := block1677n419 + (block2096n419 <<< 5475492)
theorem block1677n838eq : catRows 13068 (row 12 33 33 P) 838 1677 = block1677n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 1677 block1677n419 block2096n419 block1677n419eq block2096n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2515n104 := eval% (catRows 13068 (row 12 33 33 P) 104 2515)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2515n104eq : catRows 13068 (row 12 33 33 P) 104 2515 = block2515n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2619n105 := eval% (catRows 13068 (row 12 33 33 P) 105 2619)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2619n105eq : catRows 13068 (row 12 33 33 P) 105 2619 = block2619n105 := by decide +kernel
def block2515n209 := block2515n104 + (block2619n105 <<< 1359072)
theorem block2515n209eq : catRows 13068 (row 12 33 33 P) 209 2515 = block2515n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 2515 block2515n104 block2619n105 block2515n104eq block2619n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2724n105 := eval% (catRows 13068 (row 12 33 33 P) 105 2724)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2724n105eq : catRows 13068 (row 12 33 33 P) 105 2724 = block2724n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2829n105 := eval% (catRows 13068 (row 12 33 33 P) 105 2829)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2829n105eq : catRows 13068 (row 12 33 33 P) 105 2829 = block2829n105 := by decide +kernel
def block2724n210 := block2724n105 + (block2829n105 <<< 1372140)
theorem block2724n210eq : catRows 13068 (row 12 33 33 P) 210 2724 = block2724n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 2724 block2724n105 block2829n105 block2724n105eq block2829n105eq
def block2515n419 := block2515n209 + (block2724n210 <<< 2731212)
theorem block2515n419eq : catRows 13068 (row 12 33 33 P) 419 2515 = block2515n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 2515 block2515n209 block2724n210 block2515n209eq block2724n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2934n105 := eval% (catRows 13068 (row 12 33 33 P) 105 2934)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2934n105eq : catRows 13068 (row 12 33 33 P) 105 2934 = block2934n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3039n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3039)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3039n105eq : catRows 13068 (row 12 33 33 P) 105 3039 = block3039n105 := by decide +kernel
def block2934n210 := block2934n105 + (block3039n105 <<< 1372140)
theorem block2934n210eq : catRows 13068 (row 12 33 33 P) 210 2934 = block2934n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 2934 block2934n105 block3039n105 block2934n105eq block3039n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3144n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3144)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3144n105eq : catRows 13068 (row 12 33 33 P) 105 3144 = block3144n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3249n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3249)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3249n105eq : catRows 13068 (row 12 33 33 P) 105 3249 = block3249n105 := by decide +kernel
def block3144n210 := block3144n105 + (block3249n105 <<< 1372140)
theorem block3144n210eq : catRows 13068 (row 12 33 33 P) 210 3144 = block3144n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 3144 block3144n105 block3249n105 block3144n105eq block3249n105eq
def block2934n420 := block2934n210 + (block3144n210 <<< 2744280)
theorem block2934n420eq : catRows 13068 (row 12 33 33 P) 420 2934 = block2934n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 2934 block2934n210 block3144n210 block2934n210eq block3144n210eq
def block2515n839 := block2515n419 + (block2934n420 <<< 5475492)
theorem block2515n839eq : catRows 13068 (row 12 33 33 P) 839 2515 = block2515n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 2515 block2515n419 block2934n420 block2515n419eq block2934n420eq
def block1677n1677 := block1677n838 + (block2515n839 <<< 10950984)
theorem block1677n1677eq : catRows 13068 (row 12 33 33 P) 1677 1677 = block1677n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 1677 block1677n838 block2515n839 block1677n838eq block2515n839eq
def block0n3354 := block0n1677 + (block1677n1677 <<< 21915036)
theorem block0n3354eq : catRows 13068 (row 12 33 33 P) 3354 0 = block0n3354 :=
  PivotSteps.join 13068 (row 12 33 33 P) 1677 1677 0 block0n1677 block1677n1677 block0n1677eq block1677n1677eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3354n104 := eval% (catRows 13068 (row 12 33 33 P) 104 3354)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3354n104eq : catRows 13068 (row 12 33 33 P) 104 3354 = block3354n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3458n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3458)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3458n105eq : catRows 13068 (row 12 33 33 P) 105 3458 = block3458n105 := by decide +kernel
def block3354n209 := block3354n104 + (block3458n105 <<< 1359072)
theorem block3354n209eq : catRows 13068 (row 12 33 33 P) 209 3354 = block3354n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 3354 block3354n104 block3458n105 block3354n104eq block3458n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3563n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3563)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3563n105eq : catRows 13068 (row 12 33 33 P) 105 3563 = block3563n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3668n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3668)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3668n105eq : catRows 13068 (row 12 33 33 P) 105 3668 = block3668n105 := by decide +kernel
def block3563n210 := block3563n105 + (block3668n105 <<< 1372140)
theorem block3563n210eq : catRows 13068 (row 12 33 33 P) 210 3563 = block3563n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 3563 block3563n105 block3668n105 block3563n105eq block3668n105eq
def block3354n419 := block3354n209 + (block3563n210 <<< 2731212)
theorem block3354n419eq : catRows 13068 (row 12 33 33 P) 419 3354 = block3354n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 3354 block3354n209 block3563n210 block3354n209eq block3563n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3773n104 := eval% (catRows 13068 (row 12 33 33 P) 104 3773)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3773n104eq : catRows 13068 (row 12 33 33 P) 104 3773 = block3773n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3877n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3877)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3877n105eq : catRows 13068 (row 12 33 33 P) 105 3877 = block3877n105 := by decide +kernel
def block3773n209 := block3773n104 + (block3877n105 <<< 1359072)
theorem block3773n209eq : catRows 13068 (row 12 33 33 P) 209 3773 = block3773n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 3773 block3773n104 block3877n105 block3773n104eq block3877n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3982n105 := eval% (catRows 13068 (row 12 33 33 P) 105 3982)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3982n105eq : catRows 13068 (row 12 33 33 P) 105 3982 = block3982n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4087n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4087)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4087n105eq : catRows 13068 (row 12 33 33 P) 105 4087 = block4087n105 := by decide +kernel
def block3982n210 := block3982n105 + (block4087n105 <<< 1372140)
theorem block3982n210eq : catRows 13068 (row 12 33 33 P) 210 3982 = block3982n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 3982 block3982n105 block4087n105 block3982n105eq block4087n105eq
def block3773n419 := block3773n209 + (block3982n210 <<< 2731212)
theorem block3773n419eq : catRows 13068 (row 12 33 33 P) 419 3773 = block3773n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 3773 block3773n209 block3982n210 block3773n209eq block3982n210eq
def block3354n838 := block3354n419 + (block3773n419 <<< 5475492)
theorem block3354n838eq : catRows 13068 (row 12 33 33 P) 838 3354 = block3354n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 3354 block3354n419 block3773n419 block3354n419eq block3773n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4192n104 := eval% (catRows 13068 (row 12 33 33 P) 104 4192)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4192n104eq : catRows 13068 (row 12 33 33 P) 104 4192 = block4192n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4296n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4296)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4296n105eq : catRows 13068 (row 12 33 33 P) 105 4296 = block4296n105 := by decide +kernel
def block4192n209 := block4192n104 + (block4296n105 <<< 1359072)
theorem block4192n209eq : catRows 13068 (row 12 33 33 P) 209 4192 = block4192n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 4192 block4192n104 block4296n105 block4192n104eq block4296n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4401n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4401)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4401n105eq : catRows 13068 (row 12 33 33 P) 105 4401 = block4401n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4506n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4506)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4506n105eq : catRows 13068 (row 12 33 33 P) 105 4506 = block4506n105 := by decide +kernel
def block4401n210 := block4401n105 + (block4506n105 <<< 1372140)
theorem block4401n210eq : catRows 13068 (row 12 33 33 P) 210 4401 = block4401n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 4401 block4401n105 block4506n105 block4401n105eq block4506n105eq
def block4192n419 := block4192n209 + (block4401n210 <<< 2731212)
theorem block4192n419eq : catRows 13068 (row 12 33 33 P) 419 4192 = block4192n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 4192 block4192n209 block4401n210 block4192n209eq block4401n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4611n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4611)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4611n105eq : catRows 13068 (row 12 33 33 P) 105 4611 = block4611n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4716n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4716)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4716n105eq : catRows 13068 (row 12 33 33 P) 105 4716 = block4716n105 := by decide +kernel
def block4611n210 := block4611n105 + (block4716n105 <<< 1372140)
theorem block4611n210eq : catRows 13068 (row 12 33 33 P) 210 4611 = block4611n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 4611 block4611n105 block4716n105 block4611n105eq block4716n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4821n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4821n105eq : catRows 13068 (row 12 33 33 P) 105 4821 = block4821n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4926n105 := eval% (catRows 13068 (row 12 33 33 P) 105 4926)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4926n105eq : catRows 13068 (row 12 33 33 P) 105 4926 = block4926n105 := by decide +kernel
def block4821n210 := block4821n105 + (block4926n105 <<< 1372140)
theorem block4821n210eq : catRows 13068 (row 12 33 33 P) 210 4821 = block4821n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 4821 block4821n105 block4926n105 block4821n105eq block4926n105eq
def block4611n420 := block4611n210 + (block4821n210 <<< 2744280)
theorem block4611n420eq : catRows 13068 (row 12 33 33 P) 420 4611 = block4611n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 4611 block4611n210 block4821n210 block4611n210eq block4821n210eq
def block4192n839 := block4192n419 + (block4611n420 <<< 5475492)
theorem block4192n839eq : catRows 13068 (row 12 33 33 P) 839 4192 = block4192n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 4192 block4192n419 block4611n420 block4192n419eq block4611n420eq
def block3354n1677 := block3354n838 + (block4192n839 <<< 10950984)
theorem block3354n1677eq : catRows 13068 (row 12 33 33 P) 1677 3354 = block3354n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 3354 block3354n838 block4192n839 block3354n838eq block4192n839eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5031n104 := eval% (catRows 13068 (row 12 33 33 P) 104 5031)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5031n104eq : catRows 13068 (row 12 33 33 P) 104 5031 = block5031n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5135n105 := eval% (catRows 13068 (row 12 33 33 P) 105 5135)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5135n105eq : catRows 13068 (row 12 33 33 P) 105 5135 = block5135n105 := by decide +kernel
def block5031n209 := block5031n104 + (block5135n105 <<< 1359072)
theorem block5031n209eq : catRows 13068 (row 12 33 33 P) 209 5031 = block5031n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 5031 block5031n104 block5135n105 block5031n104eq block5135n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5240n105 := eval% (catRows 13068 (row 12 33 33 P) 105 5240)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5240n105eq : catRows 13068 (row 12 33 33 P) 105 5240 = block5240n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5345n105 := eval% (catRows 13068 (row 12 33 33 P) 105 5345)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5345n105eq : catRows 13068 (row 12 33 33 P) 105 5345 = block5345n105 := by decide +kernel
def block5240n210 := block5240n105 + (block5345n105 <<< 1372140)
theorem block5240n210eq : catRows 13068 (row 12 33 33 P) 210 5240 = block5240n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 5240 block5240n105 block5345n105 block5240n105eq block5345n105eq
def block5031n419 := block5031n209 + (block5240n210 <<< 2731212)
theorem block5031n419eq : catRows 13068 (row 12 33 33 P) 419 5031 = block5031n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 5031 block5031n209 block5240n210 block5031n209eq block5240n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5450n104 := eval% (catRows 13068 (row 12 33 33 P) 104 5450)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5450n104eq : catRows 13068 (row 12 33 33 P) 104 5450 = block5450n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5554n105 := eval% (catRows 13068 (row 12 33 33 P) 105 5554)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5554n105eq : catRows 13068 (row 12 33 33 P) 105 5554 = block5554n105 := by decide +kernel
def block5450n209 := block5450n104 + (block5554n105 <<< 1359072)
theorem block5450n209eq : catRows 13068 (row 12 33 33 P) 209 5450 = block5450n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 5450 block5450n104 block5554n105 block5450n104eq block5554n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5659n105 := eval% (catRows 13068 (row 12 33 33 P) 105 5659)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5659n105eq : catRows 13068 (row 12 33 33 P) 105 5659 = block5659n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5764n105 := eval% (catRows 13068 (row 12 33 33 P) 105 5764)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5764n105eq : catRows 13068 (row 12 33 33 P) 105 5764 = block5764n105 := by decide +kernel
def block5659n210 := block5659n105 + (block5764n105 <<< 1372140)
theorem block5659n210eq : catRows 13068 (row 12 33 33 P) 210 5659 = block5659n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 5659 block5659n105 block5764n105 block5659n105eq block5764n105eq
def block5450n419 := block5450n209 + (block5659n210 <<< 2731212)
theorem block5450n419eq : catRows 13068 (row 12 33 33 P) 419 5450 = block5450n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 5450 block5450n209 block5659n210 block5450n209eq block5659n210eq
def block5031n838 := block5031n419 + (block5450n419 <<< 5475492)
theorem block5031n838eq : catRows 13068 (row 12 33 33 P) 838 5031 = block5031n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 5031 block5031n419 block5450n419 block5031n419eq block5450n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5869n104 := eval% (catRows 13068 (row 12 33 33 P) 104 5869)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5869n104eq : catRows 13068 (row 12 33 33 P) 104 5869 = block5869n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5973n105 := eval% (catRows 13068 (row 12 33 33 P) 105 5973)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5973n105eq : catRows 13068 (row 12 33 33 P) 105 5973 = block5973n105 := by decide +kernel
def block5869n209 := block5869n104 + (block5973n105 <<< 1359072)
theorem block5869n209eq : catRows 13068 (row 12 33 33 P) 209 5869 = block5869n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 5869 block5869n104 block5973n105 block5869n104eq block5973n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6078n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6078n105eq : catRows 13068 (row 12 33 33 P) 105 6078 = block6078n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6183n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6183)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6183n105eq : catRows 13068 (row 12 33 33 P) 105 6183 = block6183n105 := by decide +kernel
def block6078n210 := block6078n105 + (block6183n105 <<< 1372140)
theorem block6078n210eq : catRows 13068 (row 12 33 33 P) 210 6078 = block6078n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 6078 block6078n105 block6183n105 block6078n105eq block6183n105eq
def block5869n419 := block5869n209 + (block6078n210 <<< 2731212)
theorem block5869n419eq : catRows 13068 (row 12 33 33 P) 419 5869 = block5869n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 5869 block5869n209 block6078n210 block5869n209eq block6078n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6288n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6288)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6288n105eq : catRows 13068 (row 12 33 33 P) 105 6288 = block6288n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6393n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6393)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6393n105eq : catRows 13068 (row 12 33 33 P) 105 6393 = block6393n105 := by decide +kernel
def block6288n210 := block6288n105 + (block6393n105 <<< 1372140)
theorem block6288n210eq : catRows 13068 (row 12 33 33 P) 210 6288 = block6288n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 6288 block6288n105 block6393n105 block6288n105eq block6393n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6498n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6498)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6498n105eq : catRows 13068 (row 12 33 33 P) 105 6498 = block6498n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6603n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6603)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6603n105eq : catRows 13068 (row 12 33 33 P) 105 6603 = block6603n105 := by decide +kernel
def block6498n210 := block6498n105 + (block6603n105 <<< 1372140)
theorem block6498n210eq : catRows 13068 (row 12 33 33 P) 210 6498 = block6498n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 6498 block6498n105 block6603n105 block6498n105eq block6603n105eq
def block6288n420 := block6288n210 + (block6498n210 <<< 2744280)
theorem block6288n420eq : catRows 13068 (row 12 33 33 P) 420 6288 = block6288n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 6288 block6288n210 block6498n210 block6288n210eq block6498n210eq
def block5869n839 := block5869n419 + (block6288n420 <<< 5475492)
theorem block5869n839eq : catRows 13068 (row 12 33 33 P) 839 5869 = block5869n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 5869 block5869n419 block6288n420 block5869n419eq block6288n420eq
def block5031n1677 := block5031n838 + (block5869n839 <<< 10950984)
theorem block5031n1677eq : catRows 13068 (row 12 33 33 P) 1677 5031 = block5031n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 5031 block5031n838 block5869n839 block5031n838eq block5869n839eq
def block3354n3354 := block3354n1677 + (block5031n1677 <<< 21915036)
theorem block3354n3354eq : catRows 13068 (row 12 33 33 P) 3354 3354 = block3354n3354 :=
  PivotSteps.join 13068 (row 12 33 33 P) 1677 1677 3354 block3354n1677 block5031n1677 block3354n1677eq block5031n1677eq
def block0n6708 := block0n3354 + (block3354n3354 <<< 43830072)
theorem block0n6708eq : catRows 13068 (row 12 33 33 P) 6708 0 = block0n6708 :=
  PivotSteps.join 13068 (row 12 33 33 P) 3354 3354 0 block0n3354 block3354n3354 block0n3354eq block3354n3354eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6708n104 := eval% (catRows 13068 (row 12 33 33 P) 104 6708)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6708n104eq : catRows 13068 (row 12 33 33 P) 104 6708 = block6708n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6812n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6812)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6812n105eq : catRows 13068 (row 12 33 33 P) 105 6812 = block6812n105 := by decide +kernel
def block6708n209 := block6708n104 + (block6812n105 <<< 1359072)
theorem block6708n209eq : catRows 13068 (row 12 33 33 P) 209 6708 = block6708n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 6708 block6708n104 block6812n105 block6708n104eq block6812n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6917n105 := eval% (catRows 13068 (row 12 33 33 P) 105 6917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6917n105eq : catRows 13068 (row 12 33 33 P) 105 6917 = block6917n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7022n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7022)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7022n105eq : catRows 13068 (row 12 33 33 P) 105 7022 = block7022n105 := by decide +kernel
def block6917n210 := block6917n105 + (block7022n105 <<< 1372140)
theorem block6917n210eq : catRows 13068 (row 12 33 33 P) 210 6917 = block6917n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 6917 block6917n105 block7022n105 block6917n105eq block7022n105eq
def block6708n419 := block6708n209 + (block6917n210 <<< 2731212)
theorem block6708n419eq : catRows 13068 (row 12 33 33 P) 419 6708 = block6708n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 6708 block6708n209 block6917n210 block6708n209eq block6917n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7127n104 := eval% (catRows 13068 (row 12 33 33 P) 104 7127)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7127n104eq : catRows 13068 (row 12 33 33 P) 104 7127 = block7127n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7231n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7231n105eq : catRows 13068 (row 12 33 33 P) 105 7231 = block7231n105 := by decide +kernel
def block7127n209 := block7127n104 + (block7231n105 <<< 1359072)
theorem block7127n209eq : catRows 13068 (row 12 33 33 P) 209 7127 = block7127n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 7127 block7127n104 block7231n105 block7127n104eq block7231n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7336n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7336)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7336n105eq : catRows 13068 (row 12 33 33 P) 105 7336 = block7336n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7441n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7441)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7441n105eq : catRows 13068 (row 12 33 33 P) 105 7441 = block7441n105 := by decide +kernel
def block7336n210 := block7336n105 + (block7441n105 <<< 1372140)
theorem block7336n210eq : catRows 13068 (row 12 33 33 P) 210 7336 = block7336n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 7336 block7336n105 block7441n105 block7336n105eq block7441n105eq
def block7127n419 := block7127n209 + (block7336n210 <<< 2731212)
theorem block7127n419eq : catRows 13068 (row 12 33 33 P) 419 7127 = block7127n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 7127 block7127n209 block7336n210 block7127n209eq block7336n210eq
def block6708n838 := block6708n419 + (block7127n419 <<< 5475492)
theorem block6708n838eq : catRows 13068 (row 12 33 33 P) 838 6708 = block6708n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 6708 block6708n419 block7127n419 block6708n419eq block7127n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7546n104 := eval% (catRows 13068 (row 12 33 33 P) 104 7546)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7546n104eq : catRows 13068 (row 12 33 33 P) 104 7546 = block7546n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7650n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7650n105eq : catRows 13068 (row 12 33 33 P) 105 7650 = block7650n105 := by decide +kernel
def block7546n209 := block7546n104 + (block7650n105 <<< 1359072)
theorem block7546n209eq : catRows 13068 (row 12 33 33 P) 209 7546 = block7546n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 7546 block7546n104 block7650n105 block7546n104eq block7650n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7755n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7755)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7755n105eq : catRows 13068 (row 12 33 33 P) 105 7755 = block7755n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7860n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7860)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7860n105eq : catRows 13068 (row 12 33 33 P) 105 7860 = block7860n105 := by decide +kernel
def block7755n210 := block7755n105 + (block7860n105 <<< 1372140)
theorem block7755n210eq : catRows 13068 (row 12 33 33 P) 210 7755 = block7755n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 7755 block7755n105 block7860n105 block7755n105eq block7860n105eq
def block7546n419 := block7546n209 + (block7755n210 <<< 2731212)
theorem block7546n419eq : catRows 13068 (row 12 33 33 P) 419 7546 = block7546n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 7546 block7546n209 block7755n210 block7546n209eq block7755n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7965n105 := eval% (catRows 13068 (row 12 33 33 P) 105 7965)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7965n105eq : catRows 13068 (row 12 33 33 P) 105 7965 = block7965n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8070n105 := eval% (catRows 13068 (row 12 33 33 P) 105 8070)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8070n105eq : catRows 13068 (row 12 33 33 P) 105 8070 = block8070n105 := by decide +kernel
def block7965n210 := block7965n105 + (block8070n105 <<< 1372140)
theorem block7965n210eq : catRows 13068 (row 12 33 33 P) 210 7965 = block7965n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 7965 block7965n105 block8070n105 block7965n105eq block8070n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8175n105 := eval% (catRows 13068 (row 12 33 33 P) 105 8175)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8175n105eq : catRows 13068 (row 12 33 33 P) 105 8175 = block8175n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8280n105 := eval% (catRows 13068 (row 12 33 33 P) 105 8280)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8280n105eq : catRows 13068 (row 12 33 33 P) 105 8280 = block8280n105 := by decide +kernel
def block8175n210 := block8175n105 + (block8280n105 <<< 1372140)
theorem block8175n210eq : catRows 13068 (row 12 33 33 P) 210 8175 = block8175n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 8175 block8175n105 block8280n105 block8175n105eq block8280n105eq
def block7965n420 := block7965n210 + (block8175n210 <<< 2744280)
theorem block7965n420eq : catRows 13068 (row 12 33 33 P) 420 7965 = block7965n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 7965 block7965n210 block8175n210 block7965n210eq block8175n210eq
def block7546n839 := block7546n419 + (block7965n420 <<< 5475492)
theorem block7546n839eq : catRows 13068 (row 12 33 33 P) 839 7546 = block7546n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 7546 block7546n419 block7965n420 block7546n419eq block7965n420eq
def block6708n1677 := block6708n838 + (block7546n839 <<< 10950984)
theorem block6708n1677eq : catRows 13068 (row 12 33 33 P) 1677 6708 = block6708n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 6708 block6708n838 block7546n839 block6708n838eq block7546n839eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8385n104 := eval% (catRows 13068 (row 12 33 33 P) 104 8385)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8385n104eq : catRows 13068 (row 12 33 33 P) 104 8385 = block8385n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8489n105 := eval% (catRows 13068 (row 12 33 33 P) 105 8489)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8489n105eq : catRows 13068 (row 12 33 33 P) 105 8489 = block8489n105 := by decide +kernel
def block8385n209 := block8385n104 + (block8489n105 <<< 1359072)
theorem block8385n209eq : catRows 13068 (row 12 33 33 P) 209 8385 = block8385n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 8385 block8385n104 block8489n105 block8385n104eq block8489n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8594n105 := eval% (catRows 13068 (row 12 33 33 P) 105 8594)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8594n105eq : catRows 13068 (row 12 33 33 P) 105 8594 = block8594n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8699n105 := eval% (catRows 13068 (row 12 33 33 P) 105 8699)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8699n105eq : catRows 13068 (row 12 33 33 P) 105 8699 = block8699n105 := by decide +kernel
def block8594n210 := block8594n105 + (block8699n105 <<< 1372140)
theorem block8594n210eq : catRows 13068 (row 12 33 33 P) 210 8594 = block8594n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 8594 block8594n105 block8699n105 block8594n105eq block8699n105eq
def block8385n419 := block8385n209 + (block8594n210 <<< 2731212)
theorem block8385n419eq : catRows 13068 (row 12 33 33 P) 419 8385 = block8385n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 8385 block8385n209 block8594n210 block8385n209eq block8594n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8804n104 := eval% (catRows 13068 (row 12 33 33 P) 104 8804)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8804n104eq : catRows 13068 (row 12 33 33 P) 104 8804 = block8804n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8908n105 := eval% (catRows 13068 (row 12 33 33 P) 105 8908)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8908n105eq : catRows 13068 (row 12 33 33 P) 105 8908 = block8908n105 := by decide +kernel
def block8804n209 := block8804n104 + (block8908n105 <<< 1359072)
theorem block8804n209eq : catRows 13068 (row 12 33 33 P) 209 8804 = block8804n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 8804 block8804n104 block8908n105 block8804n104eq block8908n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9013n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9013)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9013n105eq : catRows 13068 (row 12 33 33 P) 105 9013 = block9013n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9118n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9118)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9118n105eq : catRows 13068 (row 12 33 33 P) 105 9118 = block9118n105 := by decide +kernel
def block9013n210 := block9013n105 + (block9118n105 <<< 1372140)
theorem block9013n210eq : catRows 13068 (row 12 33 33 P) 210 9013 = block9013n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 9013 block9013n105 block9118n105 block9013n105eq block9118n105eq
def block8804n419 := block8804n209 + (block9013n210 <<< 2731212)
theorem block8804n419eq : catRows 13068 (row 12 33 33 P) 419 8804 = block8804n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 8804 block8804n209 block9013n210 block8804n209eq block9013n210eq
def block8385n838 := block8385n419 + (block8804n419 <<< 5475492)
theorem block8385n838eq : catRows 13068 (row 12 33 33 P) 838 8385 = block8385n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 8385 block8385n419 block8804n419 block8385n419eq block8804n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9223n104 := eval% (catRows 13068 (row 12 33 33 P) 104 9223)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9223n104eq : catRows 13068 (row 12 33 33 P) 104 9223 = block9223n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9327n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9327n105eq : catRows 13068 (row 12 33 33 P) 105 9327 = block9327n105 := by decide +kernel
def block9223n209 := block9223n104 + (block9327n105 <<< 1359072)
theorem block9223n209eq : catRows 13068 (row 12 33 33 P) 209 9223 = block9223n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 9223 block9223n104 block9327n105 block9223n104eq block9327n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9432n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9432)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9432n105eq : catRows 13068 (row 12 33 33 P) 105 9432 = block9432n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9537n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9537)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9537n105eq : catRows 13068 (row 12 33 33 P) 105 9537 = block9537n105 := by decide +kernel
def block9432n210 := block9432n105 + (block9537n105 <<< 1372140)
theorem block9432n210eq : catRows 13068 (row 12 33 33 P) 210 9432 = block9432n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 9432 block9432n105 block9537n105 block9432n105eq block9537n105eq
def block9223n419 := block9223n209 + (block9432n210 <<< 2731212)
theorem block9223n419eq : catRows 13068 (row 12 33 33 P) 419 9223 = block9223n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 9223 block9223n209 block9432n210 block9223n209eq block9432n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9642n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9642)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9642n105eq : catRows 13068 (row 12 33 33 P) 105 9642 = block9642n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9747n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9747)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9747n105eq : catRows 13068 (row 12 33 33 P) 105 9747 = block9747n105 := by decide +kernel
def block9642n210 := block9642n105 + (block9747n105 <<< 1372140)
theorem block9642n210eq : catRows 13068 (row 12 33 33 P) 210 9642 = block9642n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 9642 block9642n105 block9747n105 block9642n105eq block9747n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9852n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9852)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9852n105eq : catRows 13068 (row 12 33 33 P) 105 9852 = block9852n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9957n105 := eval% (catRows 13068 (row 12 33 33 P) 105 9957)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9957n105eq : catRows 13068 (row 12 33 33 P) 105 9957 = block9957n105 := by decide +kernel
def block9852n210 := block9852n105 + (block9957n105 <<< 1372140)
theorem block9852n210eq : catRows 13068 (row 12 33 33 P) 210 9852 = block9852n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 9852 block9852n105 block9957n105 block9852n105eq block9957n105eq
def block9642n420 := block9642n210 + (block9852n210 <<< 2744280)
theorem block9642n420eq : catRows 13068 (row 12 33 33 P) 420 9642 = block9642n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 9642 block9642n210 block9852n210 block9642n210eq block9852n210eq
def block9223n839 := block9223n419 + (block9642n420 <<< 5475492)
theorem block9223n839eq : catRows 13068 (row 12 33 33 P) 839 9223 = block9223n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 9223 block9223n419 block9642n420 block9223n419eq block9642n420eq
def block8385n1677 := block8385n838 + (block9223n839 <<< 10950984)
theorem block8385n1677eq : catRows 13068 (row 12 33 33 P) 1677 8385 = block8385n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 8385 block8385n838 block9223n839 block8385n838eq block9223n839eq
def block6708n3354 := block6708n1677 + (block8385n1677 <<< 21915036)
theorem block6708n3354eq : catRows 13068 (row 12 33 33 P) 3354 6708 = block6708n3354 :=
  PivotSteps.join 13068 (row 12 33 33 P) 1677 1677 6708 block6708n1677 block8385n1677 block6708n1677eq block8385n1677eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10062n104 := eval% (catRows 13068 (row 12 33 33 P) 104 10062)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10062n104eq : catRows 13068 (row 12 33 33 P) 104 10062 = block10062n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10166n105 := eval% (catRows 13068 (row 12 33 33 P) 105 10166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10166n105eq : catRows 13068 (row 12 33 33 P) 105 10166 = block10166n105 := by decide +kernel
def block10062n209 := block10062n104 + (block10166n105 <<< 1359072)
theorem block10062n209eq : catRows 13068 (row 12 33 33 P) 209 10062 = block10062n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 10062 block10062n104 block10166n105 block10062n104eq block10166n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10271n105 := eval% (catRows 13068 (row 12 33 33 P) 105 10271)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10271n105eq : catRows 13068 (row 12 33 33 P) 105 10271 = block10271n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10376n105 := eval% (catRows 13068 (row 12 33 33 P) 105 10376)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10376n105eq : catRows 13068 (row 12 33 33 P) 105 10376 = block10376n105 := by decide +kernel
def block10271n210 := block10271n105 + (block10376n105 <<< 1372140)
theorem block10271n210eq : catRows 13068 (row 12 33 33 P) 210 10271 = block10271n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 10271 block10271n105 block10376n105 block10271n105eq block10376n105eq
def block10062n419 := block10062n209 + (block10271n210 <<< 2731212)
theorem block10062n419eq : catRows 13068 (row 12 33 33 P) 419 10062 = block10062n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 10062 block10062n209 block10271n210 block10062n209eq block10271n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10481n104 := eval% (catRows 13068 (row 12 33 33 P) 104 10481)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10481n104eq : catRows 13068 (row 12 33 33 P) 104 10481 = block10481n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10585n105 := eval% (catRows 13068 (row 12 33 33 P) 105 10585)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10585n105eq : catRows 13068 (row 12 33 33 P) 105 10585 = block10585n105 := by decide +kernel
def block10481n209 := block10481n104 + (block10585n105 <<< 1359072)
theorem block10481n209eq : catRows 13068 (row 12 33 33 P) 209 10481 = block10481n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 10481 block10481n104 block10585n105 block10481n104eq block10585n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10690n105 := eval% (catRows 13068 (row 12 33 33 P) 105 10690)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10690n105eq : catRows 13068 (row 12 33 33 P) 105 10690 = block10690n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10795n105 := eval% (catRows 13068 (row 12 33 33 P) 105 10795)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10795n105eq : catRows 13068 (row 12 33 33 P) 105 10795 = block10795n105 := by decide +kernel
def block10690n210 := block10690n105 + (block10795n105 <<< 1372140)
theorem block10690n210eq : catRows 13068 (row 12 33 33 P) 210 10690 = block10690n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 10690 block10690n105 block10795n105 block10690n105eq block10795n105eq
def block10481n419 := block10481n209 + (block10690n210 <<< 2731212)
theorem block10481n419eq : catRows 13068 (row 12 33 33 P) 419 10481 = block10481n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 10481 block10481n209 block10690n210 block10481n209eq block10690n210eq
def block10062n838 := block10062n419 + (block10481n419 <<< 5475492)
theorem block10062n838eq : catRows 13068 (row 12 33 33 P) 838 10062 = block10062n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 10062 block10062n419 block10481n419 block10062n419eq block10481n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10900n104 := eval% (catRows 13068 (row 12 33 33 P) 104 10900)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10900n104eq : catRows 13068 (row 12 33 33 P) 104 10900 = block10900n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11004n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11004)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11004n105eq : catRows 13068 (row 12 33 33 P) 105 11004 = block11004n105 := by decide +kernel
def block10900n209 := block10900n104 + (block11004n105 <<< 1359072)
theorem block10900n209eq : catRows 13068 (row 12 33 33 P) 209 10900 = block10900n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 10900 block10900n104 block11004n105 block10900n104eq block11004n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11109n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11109n105eq : catRows 13068 (row 12 33 33 P) 105 11109 = block11109n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11214n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11214)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11214n105eq : catRows 13068 (row 12 33 33 P) 105 11214 = block11214n105 := by decide +kernel
def block11109n210 := block11109n105 + (block11214n105 <<< 1372140)
theorem block11109n210eq : catRows 13068 (row 12 33 33 P) 210 11109 = block11109n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 11109 block11109n105 block11214n105 block11109n105eq block11214n105eq
def block10900n419 := block10900n209 + (block11109n210 <<< 2731212)
theorem block10900n419eq : catRows 13068 (row 12 33 33 P) 419 10900 = block10900n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 10900 block10900n209 block11109n210 block10900n209eq block11109n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11319n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11319)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11319n105eq : catRows 13068 (row 12 33 33 P) 105 11319 = block11319n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11424n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11424n105eq : catRows 13068 (row 12 33 33 P) 105 11424 = block11424n105 := by decide +kernel
def block11319n210 := block11319n105 + (block11424n105 <<< 1372140)
theorem block11319n210eq : catRows 13068 (row 12 33 33 P) 210 11319 = block11319n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 11319 block11319n105 block11424n105 block11319n105eq block11424n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11529n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11529)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11529n105eq : catRows 13068 (row 12 33 33 P) 105 11529 = block11529n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11634n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11634)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11634n105eq : catRows 13068 (row 12 33 33 P) 105 11634 = block11634n105 := by decide +kernel
def block11529n210 := block11529n105 + (block11634n105 <<< 1372140)
theorem block11529n210eq : catRows 13068 (row 12 33 33 P) 210 11529 = block11529n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 11529 block11529n105 block11634n105 block11529n105eq block11634n105eq
def block11319n420 := block11319n210 + (block11529n210 <<< 2744280)
theorem block11319n420eq : catRows 13068 (row 12 33 33 P) 420 11319 = block11319n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 11319 block11319n210 block11529n210 block11319n210eq block11529n210eq
def block10900n839 := block10900n419 + (block11319n420 <<< 5475492)
theorem block10900n839eq : catRows 13068 (row 12 33 33 P) 839 10900 = block10900n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 10900 block10900n419 block11319n420 block10900n419eq block11319n420eq
def block10062n1677 := block10062n838 + (block10900n839 <<< 10950984)
theorem block10062n1677eq : catRows 13068 (row 12 33 33 P) 1677 10062 = block10062n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 10062 block10062n838 block10900n839 block10062n838eq block10900n839eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11739n104 := eval% (catRows 13068 (row 12 33 33 P) 104 11739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11739n104eq : catRows 13068 (row 12 33 33 P) 104 11739 = block11739n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11843n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11843)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11843n105eq : catRows 13068 (row 12 33 33 P) 105 11843 = block11843n105 := by decide +kernel
def block11739n209 := block11739n104 + (block11843n105 <<< 1359072)
theorem block11739n209eq : catRows 13068 (row 12 33 33 P) 209 11739 = block11739n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 11739 block11739n104 block11843n105 block11739n104eq block11843n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11948n105 := eval% (catRows 13068 (row 12 33 33 P) 105 11948)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11948n105eq : catRows 13068 (row 12 33 33 P) 105 11948 = block11948n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12053n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12053)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12053n105eq : catRows 13068 (row 12 33 33 P) 105 12053 = block12053n105 := by decide +kernel
def block11948n210 := block11948n105 + (block12053n105 <<< 1372140)
theorem block11948n210eq : catRows 13068 (row 12 33 33 P) 210 11948 = block11948n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 11948 block11948n105 block12053n105 block11948n105eq block12053n105eq
def block11739n419 := block11739n209 + (block11948n210 <<< 2731212)
theorem block11739n419eq : catRows 13068 (row 12 33 33 P) 419 11739 = block11739n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 11739 block11739n209 block11948n210 block11739n209eq block11948n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12158n104 := eval% (catRows 13068 (row 12 33 33 P) 104 12158)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12158n104eq : catRows 13068 (row 12 33 33 P) 104 12158 = block12158n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12262n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12262)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12262n105eq : catRows 13068 (row 12 33 33 P) 105 12262 = block12262n105 := by decide +kernel
def block12158n209 := block12158n104 + (block12262n105 <<< 1359072)
theorem block12158n209eq : catRows 13068 (row 12 33 33 P) 209 12158 = block12158n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 12158 block12158n104 block12262n105 block12158n104eq block12262n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12367n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12367)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12367n105eq : catRows 13068 (row 12 33 33 P) 105 12367 = block12367n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12472n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12472)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12472n105eq : catRows 13068 (row 12 33 33 P) 105 12472 = block12472n105 := by decide +kernel
def block12367n210 := block12367n105 + (block12472n105 <<< 1372140)
theorem block12367n210eq : catRows 13068 (row 12 33 33 P) 210 12367 = block12367n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 12367 block12367n105 block12472n105 block12367n105eq block12472n105eq
def block12158n419 := block12158n209 + (block12367n210 <<< 2731212)
theorem block12158n419eq : catRows 13068 (row 12 33 33 P) 419 12158 = block12158n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 12158 block12158n209 block12367n210 block12158n209eq block12367n210eq
def block11739n838 := block11739n419 + (block12158n419 <<< 5475492)
theorem block11739n838eq : catRows 13068 (row 12 33 33 P) 838 11739 = block11739n838 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 419 11739 block11739n419 block12158n419 block11739n419eq block12158n419eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12577n104 := eval% (catRows 13068 (row 12 33 33 P) 104 12577)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12577n104eq : catRows 13068 (row 12 33 33 P) 104 12577 = block12577n104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12681n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12681)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12681n105eq : catRows 13068 (row 12 33 33 P) 105 12681 = block12681n105 := by decide +kernel
def block12577n209 := block12577n104 + (block12681n105 <<< 1359072)
theorem block12577n209eq : catRows 13068 (row 12 33 33 P) 209 12577 = block12577n209 :=
  PivotSteps.join 13068 (row 12 33 33 P) 104 105 12577 block12577n104 block12681n105 block12577n104eq block12681n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12786n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12786)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12786n105eq : catRows 13068 (row 12 33 33 P) 105 12786 = block12786n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12891n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12891)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12891n105eq : catRows 13068 (row 12 33 33 P) 105 12891 = block12891n105 := by decide +kernel
def block12786n210 := block12786n105 + (block12891n105 <<< 1372140)
theorem block12786n210eq : catRows 13068 (row 12 33 33 P) 210 12786 = block12786n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 12786 block12786n105 block12891n105 block12786n105eq block12891n105eq
def block12577n419 := block12577n209 + (block12786n210 <<< 2731212)
theorem block12577n419eq : catRows 13068 (row 12 33 33 P) 419 12577 = block12577n419 :=
  PivotSteps.join 13068 (row 12 33 33 P) 209 210 12577 block12577n209 block12786n210 block12577n209eq block12786n210eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12996n105 := eval% (catRows 13068 (row 12 33 33 P) 105 12996)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12996n105eq : catRows 13068 (row 12 33 33 P) 105 12996 = block12996n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13101n105 := eval% (catRows 13068 (row 12 33 33 P) 105 13101)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13101n105eq : catRows 13068 (row 12 33 33 P) 105 13101 = block13101n105 := by decide +kernel
def block12996n210 := block12996n105 + (block13101n105 <<< 1372140)
theorem block12996n210eq : catRows 13068 (row 12 33 33 P) 210 12996 = block12996n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 12996 block12996n105 block13101n105 block12996n105eq block13101n105eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13206n105 := eval% (catRows 13068 (row 12 33 33 P) 105 13206)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13206n105eq : catRows 13068 (row 12 33 33 P) 105 13206 = block13206n105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13311n105 := eval% (catRows 13068 (row 12 33 33 P) 105 13311)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13311n105eq : catRows 13068 (row 12 33 33 P) 105 13311 = block13311n105 := by decide +kernel
def block13206n210 := block13206n105 + (block13311n105 <<< 1372140)
theorem block13206n210eq : catRows 13068 (row 12 33 33 P) 210 13206 = block13206n210 :=
  PivotSteps.join 13068 (row 12 33 33 P) 105 105 13206 block13206n105 block13311n105 block13206n105eq block13311n105eq
def block12996n420 := block12996n210 + (block13206n210 <<< 2744280)
theorem block12996n420eq : catRows 13068 (row 12 33 33 P) 420 12996 = block12996n420 :=
  PivotSteps.join 13068 (row 12 33 33 P) 210 210 12996 block12996n210 block13206n210 block12996n210eq block13206n210eq
def block12577n839 := block12577n419 + (block12996n420 <<< 5475492)
theorem block12577n839eq : catRows 13068 (row 12 33 33 P) 839 12577 = block12577n839 :=
  PivotSteps.join 13068 (row 12 33 33 P) 419 420 12577 block12577n419 block12996n420 block12577n419eq block12996n420eq
def block11739n1677 := block11739n838 + (block12577n839 <<< 10950984)
theorem block11739n1677eq : catRows 13068 (row 12 33 33 P) 1677 11739 = block11739n1677 :=
  PivotSteps.join 13068 (row 12 33 33 P) 838 839 11739 block11739n838 block12577n839 block11739n838eq block12577n839eq
def block10062n3354 := block10062n1677 + (block11739n1677 <<< 21915036)
theorem block10062n3354eq : catRows 13068 (row 12 33 33 P) 3354 10062 = block10062n3354 :=
  PivotSteps.join 13068 (row 12 33 33 P) 1677 1677 10062 block10062n1677 block11739n1677 block10062n1677eq block11739n1677eq
def block6708n6708 := block6708n3354 + (block10062n3354 <<< 43830072)
theorem block6708n6708eq : catRows 13068 (row 12 33 33 P) 6708 6708 = block6708n6708 :=
  PivotSteps.join 13068 (row 12 33 33 P) 3354 3354 6708 block6708n3354 block10062n3354 block6708n3354eq block10062n3354eq
def block0n13416 := block0n6708 + (block6708n6708 <<< 87660144)
theorem block0n13416eq : catRows 13068 (row 12 33 33 P) 13416 0 = block0n13416 :=
  PivotSteps.join 13068 (row 12 33 33 P) 6708 6708 0 block0n6708 block6708n6708 block0n6708eq block6708n6708eq
def initialWord := block0n13416
theorem initialEq : catRows 13068 (row 12 33 33 P) 13416 0 = initialWord := block0n13416eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 13068 mask 10 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 13068 mask 10 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 13068 mask 10 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 13068 mask 10 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 13068 mask 10 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 13068 mask 10 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 13068 mask 10 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 13068 mask 10 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 13068 mask 10 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 13068 mask 10 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 13068 mask 10 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 13068 mask 10 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 13068 mask 10 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 13068 mask 10 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 13068 mask 10 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 13068 mask 10 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 13068 mask 10 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 13068 mask 10 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 13068 mask 10 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 13068 mask 10 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 13068 mask 10 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 13068 mask 10 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 13068 mask 10 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 13068 mask 10 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 13068 mask 10 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 13068 mask 10 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 13068 mask 10 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 13068 mask 10 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 13068 mask 10 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 13068 mask 10 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 13068 mask 10 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 13068 mask 10 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 13068 mask 10 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 13068 mask 10 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 13068 mask 10 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 13068 mask 10 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 13068 mask 10 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 13068 mask 10 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 13068 mask 10 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 13068 mask 10 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 13068 mask 10 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 13068 mask 10 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 13068 mask 10 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 13068 mask 10 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 13068 mask 10 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 13068 mask 10 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 13068 mask 10 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 13068 mask 10 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 13068 mask 10 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 13068 mask 10 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 13068 mask 10 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 13068 mask 10 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 13068 mask 10 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 13068 mask 10 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 13068 mask 10 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 13068 mask 10 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 13068 mask 10 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 13068 mask 10 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 13068 mask 10 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 13068 mask 10 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 13068 mask 10 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 13068 mask 10 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 13068 mask 10 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 13068 mask 10 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 13068 mask 10 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 13068 mask 10 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 13068 mask 10 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 13068 mask 10 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 13068 mask 10 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 13068 mask 10 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 13068 mask 11 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 13068 mask 11 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 13068 mask 11 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 13068 mask 11 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 13068 mask 11 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 13068 mask 11 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 13068 mask 11 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 13068 mask 11 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 13068 mask 11 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 13068 mask 11 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 13068 mask 11 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 13068 mask 11 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 13068 mask 11 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 13068 mask 11 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 13068 mask 11 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 13068 mask 11 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 13068 mask 11 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 13068 mask 11 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 13068 mask 11 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 13068 mask 11 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 13068 mask 11 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 13068 mask 11 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 13068 mask 11 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 13068 mask 11 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 13068 mask 11 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 13068 mask 11 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 13068 mask 11 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 13068 mask 11 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 13068 mask 11 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 13068 mask 11 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 13068 mask 11 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 13068 mask 11 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 13068 mask 11 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 13068 mask 11 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 13068 mask 11 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 13068 mask 11 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 13068 mask 11 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 13068 mask 11 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 13068 mask 11 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 13068 mask 11 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 13068 mask 11 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 13068 mask 11 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 13068 mask 11 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 13068 mask 11 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 13068 mask 11 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 13068 mask 11 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 13068 mask 11 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 13068 mask 11 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 13068 mask 11 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 13068 mask 11 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 13068 mask 11 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 13068 mask 11 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 13068 mask 11 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 13068 mask 11 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 13068 mask 11 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 13068 mask 11 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 13068 mask 11 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 13068 mask 11 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 13068 mask 11 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 13068 mask 11 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 13068 mask 11 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 13068 mask 11 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 13068 mask 11 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 13068 mask 11 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 13068 mask 11 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 13068 mask 11 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 13068 mask 11 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 13068 mask 11 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 13068 mask 11 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 13068 mask 11 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 13068 mask 11 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 13068 mask 11 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 13068 mask 11 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 13068 mask 11 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 13068 mask 11 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 13068 mask 11 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 13068 mask 11 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 13068 mask 11 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 13068 mask 11 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 13068 mask 11 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 13068 mask 11 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 13068 mask 11 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 13068 mask 11 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 13068 mask 11 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 13068 mask 11 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 13068 mask 11 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 13068 mask 11 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 13068 mask 11 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 13068 mask 11 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 13068 mask 11 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 13068 mask 11 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 13068 mask 11 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 13068 mask 11 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 13068 mask 11 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 13068 mask 11 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 13068 mask 11 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 13068 mask 11 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 13068 mask 11 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 13068 mask 11 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 13068 mask 11 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 13068 mask 11 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 13068 mask 11 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 13068 mask 11 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 13068 mask 11 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 13068 mask 11 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 13068 mask 11 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 13068 mask 11 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 13068 mask 11 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 13068 mask 11 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 13068 mask 11 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 13068 mask 11 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 13068 mask 11 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 13068 mask 11 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 13068 mask 11 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 13068 mask 11 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 13068 mask 11 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 13068 mask 11 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 13068 mask 11 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 13068 mask 11 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 13068 mask 11 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 13068 mask 11 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 13068 mask 11 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 13068 mask 11 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 13068 mask 11 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 13068 mask 11 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 13068 mask 11 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 13068 mask 11 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 13068 mask 11 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 13068 mask 11 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 13068 mask 11 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 13068 mask 11 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 13068 mask 11 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 13068 mask 11 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 13068 mask 11 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 13068 mask 11 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 13068 mask 11 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 13068 mask 11 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 13068 mask 11 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 13068 mask 11 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 13068 mask 11 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 13068 mask 11 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 13068 mask 11 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 13068 mask 11 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 13068 mask 11 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 13068 mask 11 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 13068 mask 11 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 13068 mask 11 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 13068 mask 11 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 13068 mask 11 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 13068 mask 11 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 13068 mask 11 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 13068 mask 11 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 13068 mask 11 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 13068 mask 11 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 13068 mask 11 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 13068 mask 11 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 13068 mask 11 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 13068 mask 11 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 13068 mask 11 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 13068 mask 11 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 13068 mask 11 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 13068 mask 11 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 13068 mask 11 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 13068 mask 11 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 13068 mask 11 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 13068 mask 11 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 13068 mask 11 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 13068 mask 11 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 13068 mask 11 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 13068 mask 11 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 13068 mask 11 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 13068 mask 11 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 13068 mask 11 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 13068 mask 11 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 13068 mask 11 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 13068 mask 11 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 13068 mask 11 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 13068 mask 11 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 13068 mask 11 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 13068 mask 11 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 13068 mask 11 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 13068 mask 11 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 13068 mask 11 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 13068 mask 11 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 13068 mask 11 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 13068 mask 11 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 13068 mask 11 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 13068 mask 11 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 13068 mask 11 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 13068 mask 11 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 13068 mask 11 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 13068 mask 11 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 13068 mask 11 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 13068 mask 11 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 13068 mask 11 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 13068 mask 11 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 13068 mask 11 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 13068 mask 11 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 13068 mask 12 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 13068 mask 12 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 13068 mask 12 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 13068 mask 12 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 13068 mask 12 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 13068 mask 12 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 13068 mask 12 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 13068 mask 12 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 13068 mask 12 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 13068 mask 12 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 13068 mask 12 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 13068 mask 12 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 13068 mask 12 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 13068 mask 12 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 13068 mask 12 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 13068 mask 12 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 13068 mask 12 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 13068 mask 12 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 13068 mask 12 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 13068 mask 12 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 13068 mask 12 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 13068 mask 12 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 13068 mask 12 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 13068 mask 12 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 13068 mask 12 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 13068 mask 12 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 13068 mask 12 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 13068 mask 12 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 13068 mask 12 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 13068 mask 12 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 13068 mask 12 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 13068 mask 12 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 13068 mask 12 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 13068 mask 12 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 13068 mask 12 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 13068 mask 12 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 13068 mask 12 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 13068 mask 12 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 13068 mask 12 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 13068 mask 12 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 13068 mask 12 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 13068 mask 12 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 13068 mask 12 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 13068 mask 12 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 13068 mask 12 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 13068 mask 12 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 13068 mask 12 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 13068 mask 12 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 13068 mask 12 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 13068 mask 12 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 13068 mask 12 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 13068 mask 12 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 13068 mask 12 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 13068 mask 12 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 13068 mask 12 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 13068 mask 12 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 13068 mask 12 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 13068 mask 12 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 13068 mask 12 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 13068 mask 12 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 13068 mask 12 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 13068 mask 12 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 13068 mask 12 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 13068 mask 12 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 13068 mask 12 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 13068 mask 12 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 13068 mask 12 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 13068 mask 12 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 13068 mask 12 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 13068 mask 12 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 13068 mask 12 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 13068 mask 12 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 13068 mask 12 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 13068 mask 12 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 13068 mask 12 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 13068 mask 12 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 13068 mask 12 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 13068 mask 12 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 13068 mask 12 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 13068 mask 12 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 13068 mask 12 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 13068 mask 12 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 13068 mask 12 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 13068 mask 12 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 13068 mask 12 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 13068 mask 12 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 13068 mask 12 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 13068 mask 12 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 13068 mask 12 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 13068 mask 12 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 13068 mask 12 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 13068 mask 12 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 13068 mask 12 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 13068 mask 12 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 13068 mask 12 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 13068 mask 12 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 13068 mask 12 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 13068 mask 12 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 13068 mask 12 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 13068 mask 12 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 13068 mask 12 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 13068 mask 12 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 13068 mask 12 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 13068 mask 12 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 13068 mask 12 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 13068 mask 12 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 13068 mask 12 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 13068 mask 12 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 13068 mask 12 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 13068 mask 12 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 13068 mask 12 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 13068 mask 12 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 13068 mask 12 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 13068 mask 12 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 13068 mask 12 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 13068 mask 12 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 13068 mask 12 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 13068 mask 12 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 13068 mask 12 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 13068 mask 12 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 13068 mask 12 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 13068 mask 12 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 13068 mask 12 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 13068 mask 12 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 13068 mask 12 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 13068 mask 12 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 13068 mask 12 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 13068 mask 12 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 13068 mask 12 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 13068 mask 12 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 13068 mask 12 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 13068 mask 12 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 13068 mask 12 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 13068 mask 12 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 13068 mask 12 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 13068 mask 12 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 13068 mask 12 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 13068 mask 12 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 13068 mask 12 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 13068 mask 12 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 13068 mask 12 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 13068 mask 12 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 13068 mask 12 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 13068 mask 12 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 13068 mask 12 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 13068 mask 12 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 13068 mask 12 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 13068 mask 12 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 13068 mask 12 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 13068 mask 12 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 13068 mask 12 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 13068 mask 12 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 13068 mask 12 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 13068 mask 12 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 13068 mask 13 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 13068 mask 13 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 13068 mask 13 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 13068 mask 13 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 13068 mask 13 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 13068 mask 13 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 13068 mask 13 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 13068 mask 13 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 13068 mask 13 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 13068 mask 13 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 13068 mask 13 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 13068 mask 13 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 13068 mask 13 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 13068 mask 13 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 13068 mask 13 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 13068 mask 13 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 13068 mask 13 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 13068 mask 13 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 13068 mask 13 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 13068 mask 13 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 13068 mask 13 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 13068 mask 13 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 13068 mask 13 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 13068 mask 13 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 13068 mask 13 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 13068 mask 13 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 13068 mask 13 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 13068 mask 13 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 13068 mask 13 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 13068 mask 13 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 13068 mask 13 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 13068 mask 13 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 13068 mask 13 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 13068 mask 13 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 13068 mask 13 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 13068 mask 13 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 13068 mask 13 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 13068 mask 13 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 13068 mask 13 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 13068 mask 13 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 13068 mask 13 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 13068 mask 13 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 13068 mask 13 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 13068 mask 13 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 13068 mask 13 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 13068 mask 13 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 13068 mask 13 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 13068 mask 13 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 13068 mask 13 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 13068 mask 13 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 13068 mask 13 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 13068 mask 13 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 13068 mask 13 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 13068 mask 13 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 13068 mask 13 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 13068 mask 13 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 13068 mask 13 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 13068 mask 13 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 13068 mask 13 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 13068 mask 13 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 13068 mask 13 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 13068 mask 13 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 13068 mask 13 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 13068 mask 13 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 13068 mask 13 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 13068 mask 13 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 13068 mask 13 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 13068 mask 13 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 13068 mask 13 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 13068 mask 13 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 13068 mask 13 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 13068 mask 13 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 13068 mask 13 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 13068 mask 13 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 13068 mask 13 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 13068 mask 13 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 13068 mask 13 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 13068 mask 13 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 13068 mask 13 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 13068 mask 13 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 13068 mask 13 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 13068 mask 13 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 13068 mask 13 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 13068 mask 13 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 13068 mask 13 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 13068 mask 13 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 13068 mask 13 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 13068 mask 13 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 13068 mask 13 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 13068 mask 13 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 13068 mask 13 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 13068 mask 13 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 13068 mask 13 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 13068 mask 13 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 13068 mask 13 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 13068 mask 13 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 13068 mask 13 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 13068 mask 13 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 13068 mask 13 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 13068 mask 13 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 13068 mask 13 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 13068 mask 13 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 13068 mask 13 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 13068 mask 13 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 13068 mask 13 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 13068 mask 13 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 13068 mask 13 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 13068 mask 13 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 13068 mask 13 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 13068 mask 13 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 13068 mask 13 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 13068 mask 13 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 13068 mask 13 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 13068 mask 13 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 13068 mask 13 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 13068 mask 13 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 13068 mask 13 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 13068 mask 13 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 13068 mask 13 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 13068 mask 13 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 13068 mask 13 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 13068 mask 13 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 13068 mask 14 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 13068 mask 14 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 13068 mask 14 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 13068 mask 14 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 13068 mask 14 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 13068 mask 14 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 13068 mask 14 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 13068 mask 14 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 13068 mask 14 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 13068 mask 14 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 13068 mask 14 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 13068 mask 14 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 13068 mask 14 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 13068 mask 14 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 13068 mask 14 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 13068 mask 14 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 13068 mask 14 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 13068 mask 14 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 13068 mask 14 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 13068 mask 14 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 13068 mask 14 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 13068 mask 14 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 13068 mask 14 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 13068 mask 14 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 13068 mask 14 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 13068 mask 14 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 13068 mask 14 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 13068 mask 14 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 13068 mask 14 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 13068 mask 14 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 13068 mask 14 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 13068 mask 14 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 13068 mask 14 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 13068 mask 14 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 13068 mask 14 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 13068 mask 14 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 13068 mask 14 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 13068 mask 14 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 13068 mask 14 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 13068 mask 14 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 13068 mask 14 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 13068 mask 14 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 13068 mask 14 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 13068 mask 14 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 13068 mask 14 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 13068 mask 14 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 13068 mask 14 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 13068 mask 14 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 13068 mask 14 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 13068 mask 14 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 13068 mask 14 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 13068 mask 14 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 13068 mask 14 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 13068 mask 14 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 13068 mask 14 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 13068 mask 14 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 13068 mask 14 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 13068 mask 14 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 13068 mask 14 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 13068 mask 14 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 13068 mask 14 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 13068 mask 14 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 13068 mask 14 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 13068 mask 14 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 13068 mask 14 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 13068 mask 14 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 13068 mask 14 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 13068 mask 14 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 13068 mask 14 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 13068 mask 14 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 13068 mask 14 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 13068 mask 14 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 13068 mask 14 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 13068 mask 14 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 13068 mask 14 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 13068 mask 14 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 13068 mask 14 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 13068 mask 14 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 13068 mask 14 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 13068 mask 14 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 13068 mask 14 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 13068 mask 14 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 13068 mask 14 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 13068 mask 14 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 13068 mask 14 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 13068 mask 14 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 13068 mask 14 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 13068 mask 14 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 13068 mask 14 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 13068 mask 14 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 13068 mask 14 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 13068 mask 14 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 13068 mask 14 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 13068 mask 14 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 13068 mask 14 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 13068 mask 14 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 13068 mask 14 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 13068 mask 14 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 13068 mask 15 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 13068 mask 15 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 13068 mask 15 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 13068 mask 15 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 13068 mask 15 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 13068 mask 15 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 13068 mask 15 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 13068 mask 15 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 13068 mask 15 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 13068 mask 15 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 13068 mask 15 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 13068 mask 15 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 13068 mask 15 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 13068 mask 15 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 13068 mask 15 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 13068 mask 15 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 13068 mask 15 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 13068 mask 15 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 13068 mask 15 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 13068 mask 15 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 13068 mask 15 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 13068 mask 15 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 13068 mask 15 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 13068 mask 15 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 13068 mask 15 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 13068 mask 15 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 13068 mask 15 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 13068 mask 15 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 13068 mask 15 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 13068 mask 15 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 13068 mask 15 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 13068 mask 15 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 13068 mask 15 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 13068 mask 15 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 13068 mask 15 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 13068 mask 15 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 13068 mask 15 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 13068 mask 15 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 13068 mask 15 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 13068 mask 15 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 13068 mask 15 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 13068 mask 15 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 13068 mask 15 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 13068 mask 15 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 13068 mask 15 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 13068 mask 15 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 13068 mask 15 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 13068 mask 15 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 13068 mask 15 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 13068 mask 15 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 13068 mask 15 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 13068 mask 15 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 13068 mask 15 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 13068 mask 15 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 13068 mask 15 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 13068 mask 15 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 13068 mask 15 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 13068 mask 15 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 13068 mask 15 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 13068 mask 15 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 13068 mask 15 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 13068 mask 15 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 13068 mask 15 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 13068 mask 15 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 13068 mask 15 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 13068 mask 15 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 13068 mask 15 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 13068 mask 15 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 13068 mask 15 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 13068 mask 15 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 13068 mask 15 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 13068 mask 15 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 13068 mask 15 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 13068 mask 15 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 13068 mask 15 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 13068 mask 15 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 13068 mask 15 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 13068 mask 15 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 13068 mask 15 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 13068 mask 15 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 13068 mask 16 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 13068 mask 16 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 13068 mask 16 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 13068 mask 16 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 13068 mask 16 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 13068 mask 16 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 13068 mask 16 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 13068 mask 16 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 13068 mask 16 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 13068 mask 16 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 13068 mask 16 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 13068 mask 16 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 13068 mask 16 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 13068 mask 16 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 13068 mask 16 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 13068 mask 16 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 13068 mask 16 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 13068 mask 16 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 13068 mask 16 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 13068 mask 16 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 13068 mask 16 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 13068 mask 16 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 13068 mask 16 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 13068 mask 16 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 13068 mask 16 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 13068 mask 16 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 13068 mask 16 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 13068 mask 16 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 13068 mask 16 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 13068 mask 16 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 13068 mask 16 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 13068 mask 16 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 13068 mask 16 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 13068 mask 16 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 13068 mask 16 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 13068 mask 16 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 13068 mask 16 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 13068 mask 16 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 13068 mask 16 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 13068 mask 16 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 13068 mask 16 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 13068 mask 16 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 13068 mask 16 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 13068 mask 16 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 13068 mask 16 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 13068 mask 16 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 13068 mask 16 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 13068 mask 16 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 13068 mask 16 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 13068 mask 16 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 13068 mask 16 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 13068 mask 16 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 13068 mask 16 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 13068 mask 16 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 13068 mask 16 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 13068 mask 16 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 13068 mask 16 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 13068 mask 16 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 13068 mask 16 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 13068 mask 16 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 13068 mask 16 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 13068 mask 16 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 13068 mask 16 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 13068 mask 16 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 13068 mask 16 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 13068 mask 16 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 13068 mask 17 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 13068 mask 17 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 13068 mask 17 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 13068 mask 17 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 13068 mask 17 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 13068 mask 17 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 13068 mask 17 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 13068 mask 17 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 13068 mask 17 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 13068 mask 17 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 13068 mask 17 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 13068 mask 17 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 13068 mask 17 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 13068 mask 17 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 13068 mask 17 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 13068 mask 17 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 13068 mask 17 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 13068 mask 17 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 13068 mask 17 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 13068 mask 17 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 13068 mask 17 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 13068 mask 17 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 13068 mask 17 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 13068 mask 17 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 13068 mask 17 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 13068 mask 17 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 13068 mask 17 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 13068 mask 17 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 13068 mask 17 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 13068 mask 17 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 13068 mask 17 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 13068 mask 17 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 13068 mask 17 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 13068 mask 17 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 13068 mask 17 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 13068 mask 17 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 13068 mask 17 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 13068 mask 17 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 13068 mask 17 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 13068 mask 17 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 13068 mask 17 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 13068 mask 17 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 13068 mask 17 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 13068 mask 17 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 13068 mask 17 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 13068 mask 17 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 13068 mask 17 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 13068 mask 17 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 13068 mask 17 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 13068 mask 17 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 13068 mask 17 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 13068 mask 17 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 13068 mask 17 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 13068 mask 17 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 13068 mask 18 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 13068 mask 18 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 13068 mask 18 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 13068 mask 18 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 13068 mask 18 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 13068 mask 18 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 13068 mask 18 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 13068 mask 18 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 13068 mask 18 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 13068 mask 18 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 13068 mask 18 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 13068 mask 18 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 13068 mask 18 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 13068 mask 18 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 13068 mask 18 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 13068 mask 18 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 13068 mask 18 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 13068 mask 18 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 13068 mask 18 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 13068 mask 18 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 13068 mask 18 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 13068 mask 18 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 13068 mask 18 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 13068 mask 18 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 13068 mask 18 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 13068 mask 18 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z435 : State := eval% ((advance 13068 mask 18 z434).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step434 : advance 13068 mask 18 z434 = some z435 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z436 : State := eval% ((advance 13068 mask 18 z435).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step435 : advance 13068 mask 18 z435 = some z436 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z437 : State := eval% ((advance 13068 mask 18 z436).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step436 : advance 13068 mask 18 z436 = some z437 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z438 : State := eval% ((advance 13068 mask 18 z437).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step437 : advance 13068 mask 18 z437 = some z438 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z439 : State := eval% ((advance 13068 mask 18 z438).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step438 : advance 13068 mask 18 z438 = some z439 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z440 : State := eval% ((advance 13068 mask 18 z439).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step439 : advance 13068 mask 18 z439 = some z440 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z441 : State := eval% ((advance 13068 mask 18 z440).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step440 : advance 13068 mask 18 z440 = some z441 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z442 : State := eval% ((advance 13068 mask 18 z441).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step441 : advance 13068 mask 18 z441 = some z442 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 : State := eval% ((advance 13068 mask 18 z442).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step442 : advance 13068 mask 18 z442 = some z443 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z444 : State := eval% ((advance 13068 mask 18 z443).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step443 : advance 13068 mask 18 z443 = some z444 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z445 : State := eval% ((advance 13068 mask 18 z444).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step444 : advance 13068 mask 18 z444 = some z445 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z446 : State := eval% ((advance 13068 mask 19 z445).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step445 : advance 13068 mask 19 z445 = some z446 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z447 : State := eval% ((advance 13068 mask 19 z446).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step446 : advance 13068 mask 19 z446 = some z447 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z448 : State := eval% ((advance 13068 mask 19 z447).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step447 : advance 13068 mask 19 z447 = some z448 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z449 : State := eval% ((advance 13068 mask 19 z448).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step448 : advance 13068 mask 19 z448 = some z449 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z450 : State := eval% ((advance 13068 mask 19 z449).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step449 : advance 13068 mask 19 z449 = some z450 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z451 : State := eval% ((advance 13068 mask 19 z450).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step450 : advance 13068 mask 19 z450 = some z451 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z452 : State := eval% ((advance 13068 mask 19 z451).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step451 : advance 13068 mask 19 z451 = some z452 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z453 : State := eval% ((advance 13068 mask 19 z452).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step452 : advance 13068 mask 19 z452 = some z453 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z454 : State := eval% ((advance 13068 mask 19 z453).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step453 : advance 13068 mask 19 z453 = some z454 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z455 : State := eval% ((advance 13068 mask 19 z454).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step454 : advance 13068 mask 19 z454 = some z455 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z456 : State := eval% ((advance 13068 mask 19 z455).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step455 : advance 13068 mask 19 z455 = some z456 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z457 : State := eval% ((advance 13068 mask 19 z456).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step456 : advance 13068 mask 19 z456 = some z457 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z458 : State := eval% ((advance 13068 mask 19 z457).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step457 : advance 13068 mask 19 z457 = some z458 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z459 : State := eval% ((advance 13068 mask 19 z458).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step458 : advance 13068 mask 19 z458 = some z459 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z460 : State := eval% ((advance 13068 mask 19 z459).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step459 : advance 13068 mask 19 z459 = some z460 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z461 : State := eval% ((advance 13068 mask 19 z460).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step460 : advance 13068 mask 19 z460 = some z461 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z462 : State := eval% ((advance 13068 mask 19 z461).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step461 : advance 13068 mask 19 z461 = some z462 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z463 : State := eval% ((advance 13068 mask 19 z462).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step462 : advance 13068 mask 19 z462 = some z463 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z464 : State := eval% ((advance 13068 mask 19 z463).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step463 : advance 13068 mask 19 z463 = some z464 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 : State := eval% ((advance 13068 mask 19 z464).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step464 : advance 13068 mask 19 z464 = some z465 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z466 : State := eval% ((advance 13068 mask 20 z465).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step465 : advance 13068 mask 20 z465 = some z466 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z467 : State := eval% ((advance 13068 mask 20 z466).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step466 : advance 13068 mask 20 z466 = some z467 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z468 : State := eval% ((advance 13068 mask 20 z467).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step467 : advance 13068 mask 20 z467 = some z468 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z469 : State := eval% ((advance 13068 mask 20 z468).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step468 : advance 13068 mask 20 z468 = some z469 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z470 : State := eval% ((advance 13068 mask 20 z469).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step469 : advance 13068 mask 20 z469 = some z470 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z471 : State := eval% ((advance 13068 mask 20 z470).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step470 : advance 13068 mask 20 z470 = some z471 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z472 : State := eval% ((advance 13068 mask 20 z471).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step471 : advance 13068 mask 20 z471 = some z472 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z473 : State := eval% ((advance 13068 mask 20 z472).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step472 : advance 13068 mask 20 z472 = some z473 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z474 : State := eval% ((advance 13068 mask 20 z473).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step473 : advance 13068 mask 20 z473 = some z474 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z475 : State := eval% ((advance 13068 mask 20 z474).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step474 : advance 13068 mask 20 z474 = some z475 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z476 : State := eval% ((advance 13068 mask 20 z475).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step475 : advance 13068 mask 20 z475 = some z476 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z477 : State := eval% ((advance 13068 mask 20 z476).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step476 : advance 13068 mask 20 z476 = some z477 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z478 : State := eval% ((advance 13068 mask 20 z477).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step477 : advance 13068 mask 20 z477 = some z478 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z479 : State := eval% ((advance 13068 mask 20 z478).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step478 : advance 13068 mask 20 z478 = some z479 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z480 : State := eval% ((advance 13068 mask 20 z479).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step479 : advance 13068 mask 20 z479 = some z480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z481 : State := eval% ((advance 13068 mask 20 z480).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step480 : advance 13068 mask 20 z480 = some z481 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z482 : State := eval% ((advance 13068 mask 20 z481).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step481 : advance 13068 mask 20 z481 = some z482 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z483 : State := eval% ((advance 13068 mask 21 z482).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step482 : advance 13068 mask 21 z482 = some z483 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z484 : State := eval% ((advance 13068 mask 21 z483).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step483 : advance 13068 mask 21 z483 = some z484 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z485 : State := eval% ((advance 13068 mask 21 z484).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step484 : advance 13068 mask 21 z484 = some z485 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z486 : State := eval% ((advance 13068 mask 21 z485).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step485 : advance 13068 mask 21 z485 = some z486 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z487 : State := eval% ((advance 13068 mask 21 z486).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step486 : advance 13068 mask 21 z486 = some z487 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z488 : State := eval% ((advance 13068 mask 21 z487).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step487 : advance 13068 mask 21 z487 = some z488 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z489 : State := eval% ((advance 13068 mask 21 z488).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step488 : advance 13068 mask 21 z488 = some z489 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z490 : State := eval% ((advance 13068 mask 21 z489).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step489 : advance 13068 mask 21 z489 = some z490 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z491 : State := eval% ((advance 13068 mask 21 z490).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step490 : advance 13068 mask 21 z490 = some z491 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z492 : State := eval% ((advance 13068 mask 21 z491).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step491 : advance 13068 mask 21 z491 = some z492 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z493 : State := eval% ((advance 13068 mask 21 z492).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step492 : advance 13068 mask 21 z492 = some z493 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 : State := eval% ((advance 13068 mask 21 z493).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step493 : advance 13068 mask 21 z493 = some z494 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z495 : State := eval% ((advance 13068 mask 21 z494).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step494 : advance 13068 mask 21 z494 = some z495 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z496 : State := eval% ((advance 13068 mask 21 z495).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step495 : advance 13068 mask 21 z495 = some z496 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 : State := eval% ((advance 13068 mask 21 z496).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step496 : advance 13068 mask 21 z496 = some z497 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z498 : State := eval% ((advance 13068 mask 22 z497).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step497 : advance 13068 mask 22 z497 = some z498 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z499 : State := eval% ((advance 13068 mask 22 z498).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step498 : advance 13068 mask 22 z498 = some z499 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 : State := eval% ((advance 13068 mask 22 z499).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step499 : advance 13068 mask 22 z499 = some z500 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z501 : State := eval% ((advance 13068 mask 22 z500).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step500 : advance 13068 mask 22 z500 = some z501 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z502 : State := eval% ((advance 13068 mask 22 z501).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step501 : advance 13068 mask 22 z501 = some z502 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 : State := eval% ((advance 13068 mask 22 z502).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step502 : advance 13068 mask 22 z502 = some z503 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 : State := eval% ((advance 13068 mask 22 z503).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step503 : advance 13068 mask 22 z503 = some z504 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 : State := eval% ((advance 13068 mask 22 z504).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step504 : advance 13068 mask 22 z504 = some z505 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 : State := eval% ((advance 13068 mask 22 z505).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step505 : advance 13068 mask 22 z505 = some z506 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z507 : State := eval% ((advance 13068 mask 22 z506).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step506 : advance 13068 mask 22 z506 = some z507 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 : State := eval% ((advance 13068 mask 22 z507).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step507 : advance 13068 mask 22 z507 = some z508 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z509 : State := eval% ((advance 13068 mask 22 z508).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step508 : advance 13068 mask 22 z508 = some z509 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z510 : State := eval% ((advance 13068 mask 22 z509).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step509 : advance 13068 mask 22 z509 = some z510 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z511 : State := eval% ((advance 13068 mask 23 z510).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step510 : advance 13068 mask 23 z510 = some z511 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z512 : State := eval% ((advance 13068 mask 23 z511).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step511 : advance 13068 mask 23 z511 = some z512 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z513 : State := eval% ((advance 13068 mask 23 z512).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step512 : advance 13068 mask 23 z512 = some z513 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z514 : State := eval% ((advance 13068 mask 23 z513).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step513 : advance 13068 mask 23 z513 = some z514 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z515 : State := eval% ((advance 13068 mask 23 z514).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step514 : advance 13068 mask 23 z514 = some z515 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z516 : State := eval% ((advance 13068 mask 23 z515).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step515 : advance 13068 mask 23 z515 = some z516 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z517 : State := eval% ((advance 13068 mask 23 z516).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step516 : advance 13068 mask 23 z516 = some z517 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z518 : State := eval% ((advance 13068 mask 23 z517).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step517 : advance 13068 mask 23 z517 = some z518 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z519 : State := eval% ((advance 13068 mask 23 z518).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step518 : advance 13068 mask 23 z518 = some z519 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z520 : State := eval% ((advance 13068 mask 23 z519).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step519 : advance 13068 mask 23 z519 = some z520 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z521 : State := eval% ((advance 13068 mask 23 z520).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step520 : advance 13068 mask 23 z520 = some z521 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z522 : State := eval% ((advance 13068 mask 24 z521).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step521 : advance 13068 mask 24 z521 = some z522 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z523 : State := eval% ((advance 13068 mask 24 z522).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step522 : advance 13068 mask 24 z522 = some z523 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z524 : State := eval% ((advance 13068 mask 24 z523).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step523 : advance 13068 mask 24 z523 = some z524 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z525 : State := eval% ((advance 13068 mask 24 z524).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step524 : advance 13068 mask 24 z524 = some z525 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 : State := eval% ((advance 13068 mask 24 z525).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step525 : advance 13068 mask 24 z525 = some z526 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z527 : State := eval% ((advance 13068 mask 24 z526).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step526 : advance 13068 mask 24 z526 = some z527 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z528 : State := eval% ((advance 13068 mask 24 z527).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step527 : advance 13068 mask 24 z527 = some z528 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 : State := eval% ((advance 13068 mask 24 z528).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step528 : advance 13068 mask 24 z528 = some z529 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z530 : State := eval% ((advance 13068 mask 24 z529).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step529 : advance 13068 mask 24 z529 = some z530 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z531 : State := eval% ((advance 13068 mask 24 z530).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step530 : advance 13068 mask 24 z530 = some z531 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z532 : State := eval% ((advance 13068 mask 25 z531).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step531 : advance 13068 mask 25 z531 = some z532 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z533 : State := eval% ((advance 13068 mask 25 z532).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step532 : advance 13068 mask 25 z532 = some z533 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z534 : State := eval% ((advance 13068 mask 25 z533).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step533 : advance 13068 mask 25 z533 = some z534 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z535 : State := eval% ((advance 13068 mask 25 z534).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step534 : advance 13068 mask 25 z534 = some z535 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z536 : State := eval% ((advance 13068 mask 25 z535).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step535 : advance 13068 mask 25 z535 = some z536 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z537 : State := eval% ((advance 13068 mask 25 z536).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step536 : advance 13068 mask 25 z536 = some z537 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 : State := eval% ((advance 13068 mask 25 z537).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step537 : advance 13068 mask 25 z537 = some z538 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z539 : State := eval% ((advance 13068 mask 25 z538).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step538 : advance 13068 mask 25 z538 = some z539 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z540 : State := eval% ((advance 13068 mask 25 z539).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step539 : advance 13068 mask 25 z539 = some z540 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 : State := eval% ((advance 13068 mask 26 z540).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step540 : advance 13068 mask 26 z540 = some z541 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z542 : State := eval% ((advance 13068 mask 26 z541).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step541 : advance 13068 mask 26 z541 = some z542 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z543 : State := eval% ((advance 13068 mask 26 z542).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step542 : advance 13068 mask 26 z542 = some z543 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 : State := eval% ((advance 13068 mask 26 z543).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step543 : advance 13068 mask 26 z543 = some z544 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z545 : State := eval% ((advance 13068 mask 26 z544).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step544 : advance 13068 mask 26 z544 = some z545 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z546 : State := eval% ((advance 13068 mask 26 z545).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step545 : advance 13068 mask 26 z545 = some z546 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z547 : State := eval% ((advance 13068 mask 26 z546).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step546 : advance 13068 mask 26 z546 = some z547 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z548 : State := eval% ((advance 13068 mask 26 z547).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step547 : advance 13068 mask 26 z547 = some z548 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z549 : State := eval% ((advance 13068 mask 27 z548).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step548 : advance 13068 mask 27 z548 = some z549 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z550 : State := eval% ((advance 13068 mask 27 z549).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step549 : advance 13068 mask 27 z549 = some z550 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z551 : State := eval% ((advance 13068 mask 27 z550).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step550 : advance 13068 mask 27 z550 = some z551 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z552 : State := eval% ((advance 13068 mask 27 z551).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step551 : advance 13068 mask 27 z551 = some z552 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z553 : State := eval% ((advance 13068 mask 27 z552).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step552 : advance 13068 mask 27 z552 = some z553 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z554 : State := eval% ((advance 13068 mask 27 z553).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step553 : advance 13068 mask 27 z553 = some z554 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z555 : State := eval% ((advance 13068 mask 27 z554).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step554 : advance 13068 mask 27 z554 = some z555 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z556 : State := eval% ((advance 13068 mask 28 z555).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step555 : advance 13068 mask 28 z555 = some z556 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z557 : State := eval% ((advance 13068 mask 28 z556).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step556 : advance 13068 mask 28 z556 = some z557 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z558 : State := eval% ((advance 13068 mask 28 z557).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step557 : advance 13068 mask 28 z557 = some z558 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z559 : State := eval% ((advance 13068 mask 28 z558).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step558 : advance 13068 mask 28 z558 = some z559 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z560 : State := eval% ((advance 13068 mask 28 z559).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step559 : advance 13068 mask 28 z559 = some z560 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z561 : State := eval% ((advance 13068 mask 28 z560).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step560 : advance 13068 mask 28 z560 = some z561 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z562 : State := eval% ((advance 13068 mask 29 z561).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step561 : advance 13068 mask 29 z561 = some z562 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z563 : State := eval% ((advance 13068 mask 29 z562).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step562 : advance 13068 mask 29 z562 = some z563 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z564 : State := eval% ((advance 13068 mask 29 z563).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step563 : advance 13068 mask 29 z563 = some z564 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z565 : State := eval% ((advance 13068 mask 29 z564).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step564 : advance 13068 mask 29 z564 = some z565 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z566 : State := eval% ((advance 13068 mask 29 z565).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step565 : advance 13068 mask 29 z565 = some z566 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z567 : State := eval% ((advance 13068 mask 29 z566).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step566 : advance 13068 mask 29 z566 = some z567 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z568 : State := eval% ((advance 13068 mask 30 z567).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step567 : advance 13068 mask 30 z567 = some z568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z569 : State := eval% ((advance 13068 mask 30 z568).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step568 : advance 13068 mask 30 z568 = some z569 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z570 : State := eval% ((advance 13068 mask 30 z569).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step569 : advance 13068 mask 30 z569 = some z570 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z571 : State := eval% ((advance 13068 mask 30 z570).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step570 : advance 13068 mask 30 z570 = some z571 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z572 : State := eval% ((advance 13068 mask 30 z571).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step571 : advance 13068 mask 30 z571 = some z572 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z573 : State := eval% ((advance 13068 mask 31 z572).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step572 : advance 13068 mask 31 z572 = some z573 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z574 : State := eval% ((advance 13068 mask 31 z573).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step573 : advance 13068 mask 31 z573 = some z574 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z575 : State := eval% ((advance 13068 mask 31 z574).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step574 : advance 13068 mask 31 z574 = some z575 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z576 : State := eval% ((advance 13068 mask 31 z575).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step575 : advance 13068 mask 31 z575 = some z576 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z577 : State := eval% ((advance 13068 mask 31 z576).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step576 : advance 13068 mask 31 z576 = some z577 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z578 : State := eval% ((advance 13068 mask 32 z577).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step577 : advance 13068 mask 32 z577 = some z578 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z579 : State := eval% ((advance 13068 mask 32 z578).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step578 : advance 13068 mask 32 z578 = some z579 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 : State := eval% ((advance 13068 mask 32 z579).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step579 : advance 13068 mask 32 z579 = some z580 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z581 : State := eval% ((advance 13068 mask 32 z580).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step580 : advance 13068 mask 32 z580 = some z581 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 : State := eval% ((advance 13068 mask 33 z581).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step581 : advance 13068 mask 33 z581 = some z582 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z583 : State := eval% ((advance 13068 mask 33 z582).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step582 : advance 13068 mask 33 z582 = some z583 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z584 : State := eval% ((advance 13068 mask 33 z583).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step583 : advance 13068 mask 33 z583 = some z584 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z585 : State := eval% ((advance 13068 mask 33 z584).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step584 : advance 13068 mask 33 z584 = some z585 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z586 : State := eval% ((advance 13068 mask 34 z585).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step585 : advance 13068 mask 34 z585 = some z586 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z587 : State := eval% ((advance 13068 mask 34 z586).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step586 : advance 13068 mask 34 z586 = some z587 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z588 : State := eval% ((advance 13068 mask 34 z587).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step587 : advance 13068 mask 34 z587 = some z588 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z589 : State := eval% ((advance 13068 mask 35 z588).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step588 : advance 13068 mask 35 z588 = some z589 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z590 : State := eval% ((advance 13068 mask 35 z589).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step589 : advance 13068 mask 35 z589 = some z590 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z591 : State := eval% ((advance 13068 mask 35 z590).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step590 : advance 13068 mask 35 z590 = some z591 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z592 : State := eval% ((advance 13068 mask 35 z591).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step591 : advance 13068 mask 35 z591 = some z592 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z593 : State := eval% ((advance 13068 mask 36 z592).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step592 : advance 13068 mask 36 z592 = some z593 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z594 : State := eval% ((advance 13068 mask 36 z593).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step593 : advance 13068 mask 36 z593 = some z594 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 : State := eval% ((advance 13068 mask 36 z594).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step594 : advance 13068 mask 36 z594 = some z595 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z596 : State := eval% ((advance 13068 mask 37 z595).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step595 : advance 13068 mask 37 z595 = some z596 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z597 : State := eval% ((advance 13068 mask 37 z596).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step596 : advance 13068 mask 37 z596 = some z597 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z598 : State := eval% ((advance 13068 mask 37 z597).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step597 : advance 13068 mask 37 z597 = some z598 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z599 : State := eval% ((advance 13068 mask 38 z598).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step598 : advance 13068 mask 38 z598 = some z599 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z600 : State := eval% ((advance 13068 mask 38 z599).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step599 : advance 13068 mask 38 z599 = some z600 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z601 : State := eval% ((advance 13068 mask 39 z600).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step600 : advance 13068 mask 39 z600 = some z601 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z602 : State := eval% ((advance 13068 mask 39 z601).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step601 : advance 13068 mask 39 z601 = some z602 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z603 : State := eval% ((advance 13068 mask 40 z602).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step602 : advance 13068 mask 40 z602 = some z603 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z604 : State := eval% ((advance 13068 mask 40 z603).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step603 : advance 13068 mask 40 z603 = some z604 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z605 : State := eval% ((advance 13068 mask 40 z604).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step604 : advance 13068 mask 40 z604 = some z605 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z606 : State := eval% ((advance 13068 mask 41 z605).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step605 : advance 13068 mask 41 z605 = some z606 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z607 : State := eval% ((advance 13068 mask 41 z606).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step606 : advance 13068 mask 41 z606 = some z607 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z608 : State := eval% ((advance 13068 mask 42 z607).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step607 : advance 13068 mask 42 z607 = some z608 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z609 : State := eval% ((advance 13068 mask 42 z608).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step608 : advance 13068 mask 42 z608 = some z609 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z610 : State := eval% ((advance 13068 mask 43 z609).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step609 : advance 13068 mask 43 z609 = some z610 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z611 : State := eval% ((advance 13068 mask 44 z610).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step610 : advance 13068 mask 44 z610 = some z611 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z612 : State := eval% ((advance 13068 mask 44 z611).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step611 : advance 13068 mask 44 z611 = some z612 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z613 : State := eval% ((advance 13068 mask 45 z612).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step612 : advance 13068 mask 45 z612 = some z613 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z614 : State := eval% ((advance 13068 mask 45 z613).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step613 : advance 13068 mask 45 z613 = some z614 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z615 : State := eval% ((advance 13068 mask 46 z614).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step614 : advance 13068 mask 46 z614 = some z615 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z616 : State := eval% ((advance 13068 mask 47 z615).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step615 : advance 13068 mask 47 z615 = some z616 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z617 : State := eval% ((advance 13068 mask 48 z616).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step616 : advance 13068 mask 48 z616 = some z617 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z618 : State := eval% ((advance 13068 mask 48 z617).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step617 : advance 13068 mask 48 z617 = some z618 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z619 : State := eval% ((advance 13068 mask 49 z618).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step618 : advance 13068 mask 49 z618 = some z619 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z620 : State := eval% ((advance 13068 mask 50 z619).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step619 : advance 13068 mask 50 z619 = some z620 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z621 : State := eval% ((advance 13068 mask 51 z620).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step620 : advance 13068 mask 51 z620 = some z621 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 : State := eval% ((advance 13068 mask 52 z621).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step621 : advance 13068 mask 52 z621 = some z622 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z623 : State := eval% ((advance 13068 mask 53 z622).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step622 : advance 13068 mask 53 z622 = some z623 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z624 : State := eval% ((advance 13068 mask 54 z623).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step623 : advance 13068 mask 54 z623 = some z624 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z625 : State := eval% ((advance 13068 mask 55 z624).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step624 : advance 13068 mask 55 z624 = some z625 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z626 : State := eval% ((advance 13068 mask 56 z625).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step625 : advance 13068 mask 56 z625 = some z626 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z627 : State := eval% ((advance 13068 mask 58 z626).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step626 : advance 13068 mask 58 z626 = some z627 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z628 : State := eval% ((advance 13068 mask 59 z627).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step627 : advance 13068 mask 59 z627 = some z628 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z629 : State := eval% ((advance 13068 mask 60 z628).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step628 : advance 13068 mask 60 z628 = some z629 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z630 : State := eval% ((advance 13068 mask 62 z629).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step629 : advance 13068 mask 62 z629 = some z630 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z631 : State := eval% ((advance 13068 mask 64 z630).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step630 : advance 13068 mask 64 z630 = some z631 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z632 : State := eval% ((advance 13068 mask 66 z631).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step631 : advance 13068 mask 66 z631 = some z632 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z633 : State := eval% ((advance 13068 mask 68 z632).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step632 : advance 13068 mask 68 z632 = some z633 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z634 : State := eval% ((advance 13068 mask 70 z633).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step633 : advance 13068 mask 70 z633 = some z634 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z635 : State := eval% ((advance 13068 mask 72 z634).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step634 : advance 13068 mask 72 z634 = some z635 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z636 : State := eval% ((advance 13068 mask 75 z635).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step635 : advance 13068 mask 75 z635 = some z636 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z637 : State := eval% ((advance 13068 mask 78 z636).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step636 : advance 13068 mask 78 z636 = some z637 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z638 : State := eval% ((advance 13068 mask 82 z637).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step637 : advance 13068 mask 82 z637 = some z638 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z639 : State := eval% ((advance 13068 mask 86 z638).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step638 : advance 13068 mask 86 z638 = some z639 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z640 : State := eval% ((advance 13068 mask 91 z639).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step639 : advance 13068 mask 91 z639 = some z640 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z641 : State := eval% ((advance 13068 mask 96 z640).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step640 : advance 13068 mask 96 z640 = some z641 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z642 : State := eval% ((advance 13068 mask 103 z641).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step641 : advance 13068 mask 103 z641 = some z642 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z643 : State := eval% ((advance 13068 mask 111 z642).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step642 : advance 13068 mask 111 z642 = some z643 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z644 : State := eval% ((advance 13068 mask 122 z643).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step643 : advance 13068 mask 122 z643 = some z644 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z645 : State := eval% ((advance 13068 mask 136 z644).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step644 : advance 13068 mask 136 z644 = some z645 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z646 : State := eval% ((advance 13068 mask 156 z645).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step645 : advance 13068 mask 156 z645 = some z646 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 : State := eval% ((advance 13068 mask 188 z646).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step646 : advance 13068 mask 188 z646 = some z647 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z648 : State := eval% ((advance 13068 mask 250 z647).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step647 : advance 13068 mask 250 z647 = some z648 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z649 : State := eval% ((advance 13068 mask 323 z648).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step648 : advance 13068 mask 323 z648 = some z649 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 13068 mask 1 z649 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 33 33 172 P 13412 ops=true :=
  PivotSteps.verify_of_pass 12 33 33 172 P 13412 ops (by decide) (by decide) initialWord initialEq
    (PivotSteps.append 13068 mask 10 13402 z0 z1 step0 (PivotSteps.append 13068 mask 10 13392 z1 z2 step1 (PivotSteps.append 13068 mask 10 13382 z2 z3 step2 (PivotSteps.append 13068 mask 10 13372 z3 z4 step3 (PivotSteps.append 13068 mask 10 13362 z4 z5 step4 (PivotSteps.append 13068 mask 10 13352 z5 z6 step5 (PivotSteps.append 13068 mask 10 13342 z6 z7 step6 (PivotSteps.append 13068 mask 10 13332 z7 z8 step7 (PivotSteps.append 13068 mask 10 13322 z8 z9 step8 (PivotSteps.append 13068 mask 10 13312 z9 z10 step9 (PivotSteps.append 13068 mask 10 13302 z10 z11 step10 (PivotSteps.append 13068 mask 10 13292 z11 z12 step11 (PivotSteps.append 13068 mask 10 13282 z12 z13 step12 (PivotSteps.append 13068 mask 10 13272 z13 z14 step13 (PivotSteps.append 13068 mask 10 13262 z14 z15 step14 (PivotSteps.append 13068 mask 10 13252 z15 z16 step15 (PivotSteps.append 13068 mask 10 13242 z16 z17 step16 (PivotSteps.append 13068 mask 10 13232 z17 z18 step17 (PivotSteps.append 13068 mask 10 13222 z18 z19 step18 (PivotSteps.append 13068 mask 10 13212 z19 z20 step19 (PivotSteps.append 13068 mask 10 13202 z20 z21 step20 (PivotSteps.append 13068 mask 10 13192 z21 z22 step21 (PivotSteps.append 13068 mask 10 13182 z22 z23 step22 (PivotSteps.append 13068 mask 10 13172 z23 z24 step23 (PivotSteps.append 13068 mask 10 13162 z24 z25 step24 (PivotSteps.append 13068 mask 10 13152 z25 z26 step25 (PivotSteps.append 13068 mask 10 13142 z26 z27 step26 (PivotSteps.append 13068 mask 10 13132 z27 z28 step27 (PivotSteps.append 13068 mask 10 13122 z28 z29 step28 (PivotSteps.append 13068 mask 10 13112 z29 z30 step29 (PivotSteps.append 13068 mask 10 13102 z30 z31 step30 (PivotSteps.append 13068 mask 10 13092 z31 z32 step31 (PivotSteps.append 13068 mask 10 13082 z32 z33 step32 (PivotSteps.append 13068 mask 10 13072 z33 z34 step33 (PivotSteps.append 13068 mask 10 13062 z34 z35 step34 (PivotSteps.append 13068 mask 11 13051 z35 z36 step35 (PivotSteps.append 13068 mask 11 13040 z36 z37 step36 (PivotSteps.append 13068 mask 11 13029 z37 z38 step37 (PivotSteps.append 13068 mask 11 13018 z38 z39 step38 (PivotSteps.append 13068 mask 11 13007 z39 z40 step39 (PivotSteps.append 13068 mask 11 12996 z40 z41 step40 (PivotSteps.append 13068 mask 11 12985 z41 z42 step41 (PivotSteps.append 13068 mask 11 12974 z42 z43 step42 (PivotSteps.append 13068 mask 11 12963 z43 z44 step43 (PivotSteps.append 13068 mask 11 12952 z44 z45 step44 (PivotSteps.append 13068 mask 11 12941 z45 z46 step45 (PivotSteps.append 13068 mask 11 12930 z46 z47 step46 (PivotSteps.append 13068 mask 11 12919 z47 z48 step47 (PivotSteps.append 13068 mask 11 12908 z48 z49 step48 (PivotSteps.append 13068 mask 11 12897 z49 z50 step49 (PivotSteps.append 13068 mask 11 12886 z50 z51 step50 (PivotSteps.append 13068 mask 11 12875 z51 z52 step51 (PivotSteps.append 13068 mask 11 12864 z52 z53 step52 (PivotSteps.append 13068 mask 11 12853 z53 z54 step53 (PivotSteps.append 13068 mask 11 12842 z54 z55 step54 (PivotSteps.append 13068 mask 11 12831 z55 z56 step55 (PivotSteps.append 13068 mask 11 12820 z56 z57 step56 (PivotSteps.append 13068 mask 11 12809 z57 z58 step57 (PivotSteps.append 13068 mask 11 12798 z58 z59 step58 (PivotSteps.append 13068 mask 11 12787 z59 z60 step59 (PivotSteps.append 13068 mask 11 12776 z60 z61 step60 (PivotSteps.append 13068 mask 11 12765 z61 z62 step61 (PivotSteps.append 13068 mask 11 12754 z62 z63 step62 (PivotSteps.append 13068 mask 11 12743 z63 z64 step63 (PivotSteps.append 13068 mask 11 12732 z64 z65 step64 (PivotSteps.append 13068 mask 11 12721 z65 z66 step65 (PivotSteps.append 13068 mask 11 12710 z66 z67 step66 (PivotSteps.append 13068 mask 11 12699 z67 z68 step67 (PivotSteps.append 13068 mask 11 12688 z68 z69 step68 (PivotSteps.append 13068 mask 11 12677 z69 z70 step69 (PivotSteps.append 13068 mask 11 12666 z70 z71 step70 (PivotSteps.append 13068 mask 11 12655 z71 z72 step71 (PivotSteps.append 13068 mask 11 12644 z72 z73 step72 (PivotSteps.append 13068 mask 11 12633 z73 z74 step73 (PivotSteps.append 13068 mask 11 12622 z74 z75 step74 (PivotSteps.append 13068 mask 11 12611 z75 z76 step75 (PivotSteps.append 13068 mask 11 12600 z76 z77 step76 (PivotSteps.append 13068 mask 11 12589 z77 z78 step77 (PivotSteps.append 13068 mask 11 12578 z78 z79 step78 (PivotSteps.append 13068 mask 11 12567 z79 z80 step79 (PivotSteps.append 13068 mask 11 12556 z80 z81 step80 (PivotSteps.append 13068 mask 11 12545 z81 z82 step81 (PivotSteps.append 13068 mask 11 12534 z82 z83 step82 (PivotSteps.append 13068 mask 11 12523 z83 z84 step83 (PivotSteps.append 13068 mask 11 12512 z84 z85 step84 (PivotSteps.append 13068 mask 11 12501 z85 z86 step85 (PivotSteps.append 13068 mask 11 12490 z86 z87 step86 (PivotSteps.append 13068 mask 11 12479 z87 z88 step87 (PivotSteps.append 13068 mask 11 12468 z88 z89 step88 (PivotSteps.append 13068 mask 11 12457 z89 z90 step89 (PivotSteps.append 13068 mask 11 12446 z90 z91 step90 (PivotSteps.append 13068 mask 11 12435 z91 z92 step91 (PivotSteps.append 13068 mask 11 12424 z92 z93 step92 (PivotSteps.append 13068 mask 11 12413 z93 z94 step93 (PivotSteps.append 13068 mask 11 12402 z94 z95 step94 (PivotSteps.append 13068 mask 11 12391 z95 z96 step95 (PivotSteps.append 13068 mask 11 12380 z96 z97 step96 (PivotSteps.append 13068 mask 11 12369 z97 z98 step97 (PivotSteps.append 13068 mask 11 12358 z98 z99 step98 (PivotSteps.append 13068 mask 11 12347 z99 z100 step99 (PivotSteps.append 13068 mask 11 12336 z100 z101 step100 (PivotSteps.append 13068 mask 11 12325 z101 z102 step101 (PivotSteps.append 13068 mask 11 12314 z102 z103 step102 (PivotSteps.append 13068 mask 11 12303 z103 z104 step103 (PivotSteps.append 13068 mask 11 12292 z104 z105 step104 (PivotSteps.append 13068 mask 11 12281 z105 z106 step105 (PivotSteps.append 13068 mask 11 12270 z106 z107 step106 (PivotSteps.append 13068 mask 11 12259 z107 z108 step107 (PivotSteps.append 13068 mask 11 12248 z108 z109 step108 (PivotSteps.append 13068 mask 11 12237 z109 z110 step109 (PivotSteps.append 13068 mask 11 12226 z110 z111 step110 (PivotSteps.append 13068 mask 11 12215 z111 z112 step111 (PivotSteps.append 13068 mask 11 12204 z112 z113 step112 (PivotSteps.append 13068 mask 11 12193 z113 z114 step113 (PivotSteps.append 13068 mask 11 12182 z114 z115 step114 (PivotSteps.append 13068 mask 11 12171 z115 z116 step115 (PivotSteps.append 13068 mask 11 12160 z116 z117 step116 (PivotSteps.append 13068 mask 11 12149 z117 z118 step117 (PivotSteps.append 13068 mask 11 12138 z118 z119 step118 (PivotSteps.append 13068 mask 11 12127 z119 z120 step119 (PivotSteps.append 13068 mask 11 12116 z120 z121 step120 (PivotSteps.append 13068 mask 11 12105 z121 z122 step121 (PivotSteps.append 13068 mask 11 12094 z122 z123 step122 (PivotSteps.append 13068 mask 11 12083 z123 z124 step123 (PivotSteps.append 13068 mask 11 12072 z124 z125 step124 (PivotSteps.append 13068 mask 11 12061 z125 z126 step125 (PivotSteps.append 13068 mask 11 12050 z126 z127 step126 (PivotSteps.append 13068 mask 11 12039 z127 z128 step127 (PivotSteps.append 13068 mask 11 12028 z128 z129 step128 (PivotSteps.append 13068 mask 11 12017 z129 z130 step129 (PivotSteps.append 13068 mask 11 12006 z130 z131 step130 (PivotSteps.append 13068 mask 11 11995 z131 z132 step131 (PivotSteps.append 13068 mask 11 11984 z132 z133 step132 (PivotSteps.append 13068 mask 11 11973 z133 z134 step133 (PivotSteps.append 13068 mask 12 11961 z134 z135 step134 (PivotSteps.append 13068 mask 12 11949 z135 z136 step135 (PivotSteps.append 13068 mask 12 11937 z136 z137 step136 (PivotSteps.append 13068 mask 12 11925 z137 z138 step137 (PivotSteps.append 13068 mask 12 11913 z138 z139 step138 (PivotSteps.append 13068 mask 12 11901 z139 z140 step139 (PivotSteps.append 13068 mask 12 11889 z140 z141 step140 (PivotSteps.append 13068 mask 12 11877 z141 z142 step141 (PivotSteps.append 13068 mask 12 11865 z142 z143 step142 (PivotSteps.append 13068 mask 12 11853 z143 z144 step143 (PivotSteps.append 13068 mask 12 11841 z144 z145 step144 (PivotSteps.append 13068 mask 12 11829 z145 z146 step145 (PivotSteps.append 13068 mask 12 11817 z146 z147 step146 (PivotSteps.append 13068 mask 12 11805 z147 z148 step147 (PivotSteps.append 13068 mask 12 11793 z148 z149 step148 (PivotSteps.append 13068 mask 12 11781 z149 z150 step149 (PivotSteps.append 13068 mask 12 11769 z150 z151 step150 (PivotSteps.append 13068 mask 12 11757 z151 z152 step151 (PivotSteps.append 13068 mask 12 11745 z152 z153 step152 (PivotSteps.append 13068 mask 12 11733 z153 z154 step153 (PivotSteps.append 13068 mask 12 11721 z154 z155 step154 (PivotSteps.append 13068 mask 12 11709 z155 z156 step155 (PivotSteps.append 13068 mask 12 11697 z156 z157 step156 (PivotSteps.append 13068 mask 12 11685 z157 z158 step157 (PivotSteps.append 13068 mask 12 11673 z158 z159 step158 (PivotSteps.append 13068 mask 12 11661 z159 z160 step159 (PivotSteps.append 13068 mask 12 11649 z160 z161 step160 (PivotSteps.append 13068 mask 12 11637 z161 z162 step161 (PivotSteps.append 13068 mask 12 11625 z162 z163 step162 (PivotSteps.append 13068 mask 12 11613 z163 z164 step163 (PivotSteps.append 13068 mask 12 11601 z164 z165 step164 (PivotSteps.append 13068 mask 12 11589 z165 z166 step165 (PivotSteps.append 13068 mask 12 11577 z166 z167 step166 (PivotSteps.append 13068 mask 12 11565 z167 z168 step167 (PivotSteps.append 13068 mask 12 11553 z168 z169 step168 (PivotSteps.append 13068 mask 12 11541 z169 z170 step169 (PivotSteps.append 13068 mask 12 11529 z170 z171 step170 (PivotSteps.append 13068 mask 12 11517 z171 z172 step171 (PivotSteps.append 13068 mask 12 11505 z172 z173 step172 (PivotSteps.append 13068 mask 12 11493 z173 z174 step173 (PivotSteps.append 13068 mask 12 11481 z174 z175 step174 (PivotSteps.append 13068 mask 12 11469 z175 z176 step175 (PivotSteps.append 13068 mask 12 11457 z176 z177 step176 (PivotSteps.append 13068 mask 12 11445 z177 z178 step177 (PivotSteps.append 13068 mask 12 11433 z178 z179 step178 (PivotSteps.append 13068 mask 12 11421 z179 z180 step179 (PivotSteps.append 13068 mask 12 11409 z180 z181 step180 (PivotSteps.append 13068 mask 12 11397 z181 z182 step181 (PivotSteps.append 13068 mask 12 11385 z182 z183 step182 (PivotSteps.append 13068 mask 12 11373 z183 z184 step183 (PivotSteps.append 13068 mask 12 11361 z184 z185 step184 (PivotSteps.append 13068 mask 12 11349 z185 z186 step185 (PivotSteps.append 13068 mask 12 11337 z186 z187 step186 (PivotSteps.append 13068 mask 12 11325 z187 z188 step187 (PivotSteps.append 13068 mask 12 11313 z188 z189 step188 (PivotSteps.append 13068 mask 12 11301 z189 z190 step189 (PivotSteps.append 13068 mask 12 11289 z190 z191 step190 (PivotSteps.append 13068 mask 12 11277 z191 z192 step191 (PivotSteps.append 13068 mask 12 11265 z192 z193 step192 (PivotSteps.append 13068 mask 12 11253 z193 z194 step193 (PivotSteps.append 13068 mask 12 11241 z194 z195 step194 (PivotSteps.append 13068 mask 12 11229 z195 z196 step195 (PivotSteps.append 13068 mask 12 11217 z196 z197 step196 (PivotSteps.append 13068 mask 12 11205 z197 z198 step197 (PivotSteps.append 13068 mask 12 11193 z198 z199 step198 (PivotSteps.append 13068 mask 12 11181 z199 z200 step199 (PivotSteps.append 13068 mask 12 11169 z200 z201 step200 (PivotSteps.append 13068 mask 12 11157 z201 z202 step201 (PivotSteps.append 13068 mask 12 11145 z202 z203 step202 (PivotSteps.append 13068 mask 12 11133 z203 z204 step203 (PivotSteps.append 13068 mask 12 11121 z204 z205 step204 (PivotSteps.append 13068 mask 12 11109 z205 z206 step205 (PivotSteps.append 13068 mask 12 11097 z206 z207 step206 (PivotSteps.append 13068 mask 12 11085 z207 z208 step207 (PivotSteps.append 13068 mask 12 11073 z208 z209 step208 (PivotSteps.append 13068 mask 12 11061 z209 z210 step209 (PivotSteps.append 13068 mask 12 11049 z210 z211 step210 (PivotSteps.append 13068 mask 13 11036 z211 z212 step211 (PivotSteps.append 13068 mask 13 11023 z212 z213 step212 (PivotSteps.append 13068 mask 13 11010 z213 z214 step213 (PivotSteps.append 13068 mask 13 10997 z214 z215 step214 (PivotSteps.append 13068 mask 13 10984 z215 z216 step215 (PivotSteps.append 13068 mask 13 10971 z216 z217 step216 (PivotSteps.append 13068 mask 13 10958 z217 z218 step217 (PivotSteps.append 13068 mask 13 10945 z218 z219 step218 (PivotSteps.append 13068 mask 13 10932 z219 z220 step219 (PivotSteps.append 13068 mask 13 10919 z220 z221 step220 (PivotSteps.append 13068 mask 13 10906 z221 z222 step221 (PivotSteps.append 13068 mask 13 10893 z222 z223 step222 (PivotSteps.append 13068 mask 13 10880 z223 z224 step223 (PivotSteps.append 13068 mask 13 10867 z224 z225 step224 (PivotSteps.append 13068 mask 13 10854 z225 z226 step225 (PivotSteps.append 13068 mask 13 10841 z226 z227 step226 (PivotSteps.append 13068 mask 13 10828 z227 z228 step227 (PivotSteps.append 13068 mask 13 10815 z228 z229 step228 (PivotSteps.append 13068 mask 13 10802 z229 z230 step229 (PivotSteps.append 13068 mask 13 10789 z230 z231 step230 (PivotSteps.append 13068 mask 13 10776 z231 z232 step231 (PivotSteps.append 13068 mask 13 10763 z232 z233 step232 (PivotSteps.append 13068 mask 13 10750 z233 z234 step233 (PivotSteps.append 13068 mask 13 10737 z234 z235 step234 (PivotSteps.append 13068 mask 13 10724 z235 z236 step235 (PivotSteps.append 13068 mask 13 10711 z236 z237 step236 (PivotSteps.append 13068 mask 13 10698 z237 z238 step237 (PivotSteps.append 13068 mask 13 10685 z238 z239 step238 (PivotSteps.append 13068 mask 13 10672 z239 z240 step239 (PivotSteps.append 13068 mask 13 10659 z240 z241 step240 (PivotSteps.append 13068 mask 13 10646 z241 z242 step241 (PivotSteps.append 13068 mask 13 10633 z242 z243 step242 (PivotSteps.append 13068 mask 13 10620 z243 z244 step243 (PivotSteps.append 13068 mask 13 10607 z244 z245 step244 (PivotSteps.append 13068 mask 13 10594 z245 z246 step245 (PivotSteps.append 13068 mask 13 10581 z246 z247 step246 (PivotSteps.append 13068 mask 13 10568 z247 z248 step247 (PivotSteps.append 13068 mask 13 10555 z248 z249 step248 (PivotSteps.append 13068 mask 13 10542 z249 z250 step249 (PivotSteps.append 13068 mask 13 10529 z250 z251 step250 (PivotSteps.append 13068 mask 13 10516 z251 z252 step251 (PivotSteps.append 13068 mask 13 10503 z252 z253 step252 (PivotSteps.append 13068 mask 13 10490 z253 z254 step253 (PivotSteps.append 13068 mask 13 10477 z254 z255 step254 (PivotSteps.append 13068 mask 13 10464 z255 z256 step255 (PivotSteps.append 13068 mask 13 10451 z256 z257 step256 (PivotSteps.append 13068 mask 13 10438 z257 z258 step257 (PivotSteps.append 13068 mask 13 10425 z258 z259 step258 (PivotSteps.append 13068 mask 13 10412 z259 z260 step259 (PivotSteps.append 13068 mask 13 10399 z260 z261 step260 (PivotSteps.append 13068 mask 13 10386 z261 z262 step261 (PivotSteps.append 13068 mask 13 10373 z262 z263 step262 (PivotSteps.append 13068 mask 13 10360 z263 z264 step263 (PivotSteps.append 13068 mask 13 10347 z264 z265 step264 (PivotSteps.append 13068 mask 13 10334 z265 z266 step265 (PivotSteps.append 13068 mask 13 10321 z266 z267 step266 (PivotSteps.append 13068 mask 13 10308 z267 z268 step267 (PivotSteps.append 13068 mask 13 10295 z268 z269 step268 (PivotSteps.append 13068 mask 13 10282 z269 z270 step269 (PivotSteps.append 13068 mask 13 10269 z270 z271 step270 (PivotSteps.append 13068 mask 13 10256 z271 z272 step271 (PivotSteps.append 13068 mask 14 10242 z272 z273 step272 (PivotSteps.append 13068 mask 14 10228 z273 z274 step273 (PivotSteps.append 13068 mask 14 10214 z274 z275 step274 (PivotSteps.append 13068 mask 14 10200 z275 z276 step275 (PivotSteps.append 13068 mask 14 10186 z276 z277 step276 (PivotSteps.append 13068 mask 14 10172 z277 z278 step277 (PivotSteps.append 13068 mask 14 10158 z278 z279 step278 (PivotSteps.append 13068 mask 14 10144 z279 z280 step279 (PivotSteps.append 13068 mask 14 10130 z280 z281 step280 (PivotSteps.append 13068 mask 14 10116 z281 z282 step281 (PivotSteps.append 13068 mask 14 10102 z282 z283 step282 (PivotSteps.append 13068 mask 14 10088 z283 z284 step283 (PivotSteps.append 13068 mask 14 10074 z284 z285 step284 (PivotSteps.append 13068 mask 14 10060 z285 z286 step285 (PivotSteps.append 13068 mask 14 10046 z286 z287 step286 (PivotSteps.append 13068 mask 14 10032 z287 z288 step287 (PivotSteps.append 13068 mask 14 10018 z288 z289 step288 (PivotSteps.append 13068 mask 14 10004 z289 z290 step289 (PivotSteps.append 13068 mask 14 9990 z290 z291 step290 (PivotSteps.append 13068 mask 14 9976 z291 z292 step291 (PivotSteps.append 13068 mask 14 9962 z292 z293 step292 (PivotSteps.append 13068 mask 14 9948 z293 z294 step293 (PivotSteps.append 13068 mask 14 9934 z294 z295 step294 (PivotSteps.append 13068 mask 14 9920 z295 z296 step295 (PivotSteps.append 13068 mask 14 9906 z296 z297 step296 (PivotSteps.append 13068 mask 14 9892 z297 z298 step297 (PivotSteps.append 13068 mask 14 9878 z298 z299 step298 (PivotSteps.append 13068 mask 14 9864 z299 z300 step299 (PivotSteps.append 13068 mask 14 9850 z300 z301 step300 (PivotSteps.append 13068 mask 14 9836 z301 z302 step301 (PivotSteps.append 13068 mask 14 9822 z302 z303 step302 (PivotSteps.append 13068 mask 14 9808 z303 z304 step303 (PivotSteps.append 13068 mask 14 9794 z304 z305 step304 (PivotSteps.append 13068 mask 14 9780 z305 z306 step305 (PivotSteps.append 13068 mask 14 9766 z306 z307 step306 (PivotSteps.append 13068 mask 14 9752 z307 z308 step307 (PivotSteps.append 13068 mask 14 9738 z308 z309 step308 (PivotSteps.append 13068 mask 14 9724 z309 z310 step309 (PivotSteps.append 13068 mask 14 9710 z310 z311 step310 (PivotSteps.append 13068 mask 14 9696 z311 z312 step311 (PivotSteps.append 13068 mask 14 9682 z312 z313 step312 (PivotSteps.append 13068 mask 14 9668 z313 z314 step313 (PivotSteps.append 13068 mask 14 9654 z314 z315 step314 (PivotSteps.append 13068 mask 14 9640 z315 z316 step315 (PivotSteps.append 13068 mask 14 9626 z316 z317 step316 (PivotSteps.append 13068 mask 14 9612 z317 z318 step317 (PivotSteps.append 13068 mask 14 9598 z318 z319 step318 (PivotSteps.append 13068 mask 14 9584 z319 z320 step319 (PivotSteps.append 13068 mask 14 9570 z320 z321 step320 (PivotSteps.append 13068 mask 15 9555 z321 z322 step321 (PivotSteps.append 13068 mask 15 9540 z322 z323 step322 (PivotSteps.append 13068 mask 15 9525 z323 z324 step323 (PivotSteps.append 13068 mask 15 9510 z324 z325 step324 (PivotSteps.append 13068 mask 15 9495 z325 z326 step325 (PivotSteps.append 13068 mask 15 9480 z326 z327 step326 (PivotSteps.append 13068 mask 15 9465 z327 z328 step327 (PivotSteps.append 13068 mask 15 9450 z328 z329 step328 (PivotSteps.append 13068 mask 15 9435 z329 z330 step329 (PivotSteps.append 13068 mask 15 9420 z330 z331 step330 (PivotSteps.append 13068 mask 15 9405 z331 z332 step331 (PivotSteps.append 13068 mask 15 9390 z332 z333 step332 (PivotSteps.append 13068 mask 15 9375 z333 z334 step333 (PivotSteps.append 13068 mask 15 9360 z334 z335 step334 (PivotSteps.append 13068 mask 15 9345 z335 z336 step335 (PivotSteps.append 13068 mask 15 9330 z336 z337 step336 (PivotSteps.append 13068 mask 15 9315 z337 z338 step337 (PivotSteps.append 13068 mask 15 9300 z338 z339 step338 (PivotSteps.append 13068 mask 15 9285 z339 z340 step339 (PivotSteps.append 13068 mask 15 9270 z340 z341 step340 (PivotSteps.append 13068 mask 15 9255 z341 z342 step341 (PivotSteps.append 13068 mask 15 9240 z342 z343 step342 (PivotSteps.append 13068 mask 15 9225 z343 z344 step343 (PivotSteps.append 13068 mask 15 9210 z344 z345 step344 (PivotSteps.append 13068 mask 15 9195 z345 z346 step345 (PivotSteps.append 13068 mask 15 9180 z346 z347 step346 (PivotSteps.append 13068 mask 15 9165 z347 z348 step347 (PivotSteps.append 13068 mask 15 9150 z348 z349 step348 (PivotSteps.append 13068 mask 15 9135 z349 z350 step349 (PivotSteps.append 13068 mask 15 9120 z350 z351 step350 (PivotSteps.append 13068 mask 15 9105 z351 z352 step351 (PivotSteps.append 13068 mask 15 9090 z352 z353 step352 (PivotSteps.append 13068 mask 15 9075 z353 z354 step353 (PivotSteps.append 13068 mask 15 9060 z354 z355 step354 (PivotSteps.append 13068 mask 15 9045 z355 z356 step355 (PivotSteps.append 13068 mask 15 9030 z356 z357 step356 (PivotSteps.append 13068 mask 15 9015 z357 z358 step357 (PivotSteps.append 13068 mask 15 9000 z358 z359 step358 (PivotSteps.append 13068 mask 15 8985 z359 z360 step359 (PivotSteps.append 13068 mask 15 8970 z360 z361 step360 (PivotSteps.append 13068 mask 16 8954 z361 z362 step361 (PivotSteps.append 13068 mask 16 8938 z362 z363 step362 (PivotSteps.append 13068 mask 16 8922 z363 z364 step363 (PivotSteps.append 13068 mask 16 8906 z364 z365 step364 (PivotSteps.append 13068 mask 16 8890 z365 z366 step365 (PivotSteps.append 13068 mask 16 8874 z366 z367 step366 (PivotSteps.append 13068 mask 16 8858 z367 z368 step367 (PivotSteps.append 13068 mask 16 8842 z368 z369 step368 (PivotSteps.append 13068 mask 16 8826 z369 z370 step369 (PivotSteps.append 13068 mask 16 8810 z370 z371 step370 (PivotSteps.append 13068 mask 16 8794 z371 z372 step371 (PivotSteps.append 13068 mask 16 8778 z372 z373 step372 (PivotSteps.append 13068 mask 16 8762 z373 z374 step373 (PivotSteps.append 13068 mask 16 8746 z374 z375 step374 (PivotSteps.append 13068 mask 16 8730 z375 z376 step375 (PivotSteps.append 13068 mask 16 8714 z376 z377 step376 (PivotSteps.append 13068 mask 16 8698 z377 z378 step377 (PivotSteps.append 13068 mask 16 8682 z378 z379 step378 (PivotSteps.append 13068 mask 16 8666 z379 z380 step379 (PivotSteps.append 13068 mask 16 8650 z380 z381 step380 (PivotSteps.append 13068 mask 16 8634 z381 z382 step381 (PivotSteps.append 13068 mask 16 8618 z382 z383 step382 (PivotSteps.append 13068 mask 16 8602 z383 z384 step383 (PivotSteps.append 13068 mask 16 8586 z384 z385 step384 (PivotSteps.append 13068 mask 16 8570 z385 z386 step385 (PivotSteps.append 13068 mask 16 8554 z386 z387 step386 (PivotSteps.append 13068 mask 16 8538 z387 z388 step387 (PivotSteps.append 13068 mask 16 8522 z388 z389 step388 (PivotSteps.append 13068 mask 16 8506 z389 z390 step389 (PivotSteps.append 13068 mask 16 8490 z390 z391 step390 (PivotSteps.append 13068 mask 16 8474 z391 z392 step391 (PivotSteps.append 13068 mask 16 8458 z392 z393 step392 (PivotSteps.append 13068 mask 16 8442 z393 z394 step393 (PivotSteps.append 13068 mask 17 8425 z394 z395 step394 (PivotSteps.append 13068 mask 17 8408 z395 z396 step395 (PivotSteps.append 13068 mask 17 8391 z396 z397 step396 (PivotSteps.append 13068 mask 17 8374 z397 z398 step397 (PivotSteps.append 13068 mask 17 8357 z398 z399 step398 (PivotSteps.append 13068 mask 17 8340 z399 z400 step399 (PivotSteps.append 13068 mask 17 8323 z400 z401 step400 (PivotSteps.append 13068 mask 17 8306 z401 z402 step401 (PivotSteps.append 13068 mask 17 8289 z402 z403 step402 (PivotSteps.append 13068 mask 17 8272 z403 z404 step403 (PivotSteps.append 13068 mask 17 8255 z404 z405 step404 (PivotSteps.append 13068 mask 17 8238 z405 z406 step405 (PivotSteps.append 13068 mask 17 8221 z406 z407 step406 (PivotSteps.append 13068 mask 17 8204 z407 z408 step407 (PivotSteps.append 13068 mask 17 8187 z408 z409 step408 (PivotSteps.append 13068 mask 17 8170 z409 z410 step409 (PivotSteps.append 13068 mask 17 8153 z410 z411 step410 (PivotSteps.append 13068 mask 17 8136 z411 z412 step411 (PivotSteps.append 13068 mask 17 8119 z412 z413 step412 (PivotSteps.append 13068 mask 17 8102 z413 z414 step413 (PivotSteps.append 13068 mask 17 8085 z414 z415 step414 (PivotSteps.append 13068 mask 17 8068 z415 z416 step415 (PivotSteps.append 13068 mask 17 8051 z416 z417 step416 (PivotSteps.append 13068 mask 17 8034 z417 z418 step417 (PivotSteps.append 13068 mask 17 8017 z418 z419 step418 (PivotSteps.append 13068 mask 17 8000 z419 z420 step419 (PivotSteps.append 13068 mask 17 7983 z420 z421 step420 (PivotSteps.append 13068 mask 18 7965 z421 z422 step421 (PivotSteps.append 13068 mask 18 7947 z422 z423 step422 (PivotSteps.append 13068 mask 18 7929 z423 z424 step423 (PivotSteps.append 13068 mask 18 7911 z424 z425 step424 (PivotSteps.append 13068 mask 18 7893 z425 z426 step425 (PivotSteps.append 13068 mask 18 7875 z426 z427 step426 (PivotSteps.append 13068 mask 18 7857 z427 z428 step427 (PivotSteps.append 13068 mask 18 7839 z428 z429 step428 (PivotSteps.append 13068 mask 18 7821 z429 z430 step429 (PivotSteps.append 13068 mask 18 7803 z430 z431 step430 (PivotSteps.append 13068 mask 18 7785 z431 z432 step431 (PivotSteps.append 13068 mask 18 7767 z432 z433 step432 (PivotSteps.append 13068 mask 18 7749 z433 z434 step433 (PivotSteps.append 13068 mask 18 7731 z434 z435 step434 (PivotSteps.append 13068 mask 18 7713 z435 z436 step435 (PivotSteps.append 13068 mask 18 7695 z436 z437 step436 (PivotSteps.append 13068 mask 18 7677 z437 z438 step437 (PivotSteps.append 13068 mask 18 7659 z438 z439 step438 (PivotSteps.append 13068 mask 18 7641 z439 z440 step439 (PivotSteps.append 13068 mask 18 7623 z440 z441 step440 (PivotSteps.append 13068 mask 18 7605 z441 z442 step441 (PivotSteps.append 13068 mask 18 7587 z442 z443 step442 (PivotSteps.append 13068 mask 18 7569 z443 z444 step443 (PivotSteps.append 13068 mask 18 7551 z444 z445 step444 (PivotSteps.append 13068 mask 19 7532 z445 z446 step445 (PivotSteps.append 13068 mask 19 7513 z446 z447 step446 (PivotSteps.append 13068 mask 19 7494 z447 z448 step447 (PivotSteps.append 13068 mask 19 7475 z448 z449 step448 (PivotSteps.append 13068 mask 19 7456 z449 z450 step449 (PivotSteps.append 13068 mask 19 7437 z450 z451 step450 (PivotSteps.append 13068 mask 19 7418 z451 z452 step451 (PivotSteps.append 13068 mask 19 7399 z452 z453 step452 (PivotSteps.append 13068 mask 19 7380 z453 z454 step453 (PivotSteps.append 13068 mask 19 7361 z454 z455 step454 (PivotSteps.append 13068 mask 19 7342 z455 z456 step455 (PivotSteps.append 13068 mask 19 7323 z456 z457 step456 (PivotSteps.append 13068 mask 19 7304 z457 z458 step457 (PivotSteps.append 13068 mask 19 7285 z458 z459 step458 (PivotSteps.append 13068 mask 19 7266 z459 z460 step459 (PivotSteps.append 13068 mask 19 7247 z460 z461 step460 (PivotSteps.append 13068 mask 19 7228 z461 z462 step461 (PivotSteps.append 13068 mask 19 7209 z462 z463 step462 (PivotSteps.append 13068 mask 19 7190 z463 z464 step463 (PivotSteps.append 13068 mask 19 7171 z464 z465 step464 (PivotSteps.append 13068 mask 20 7151 z465 z466 step465 (PivotSteps.append 13068 mask 20 7131 z466 z467 step466 (PivotSteps.append 13068 mask 20 7111 z467 z468 step467 (PivotSteps.append 13068 mask 20 7091 z468 z469 step468 (PivotSteps.append 13068 mask 20 7071 z469 z470 step469 (PivotSteps.append 13068 mask 20 7051 z470 z471 step470 (PivotSteps.append 13068 mask 20 7031 z471 z472 step471 (PivotSteps.append 13068 mask 20 7011 z472 z473 step472 (PivotSteps.append 13068 mask 20 6991 z473 z474 step473 (PivotSteps.append 13068 mask 20 6971 z474 z475 step474 (PivotSteps.append 13068 mask 20 6951 z475 z476 step475 (PivotSteps.append 13068 mask 20 6931 z476 z477 step476 (PivotSteps.append 13068 mask 20 6911 z477 z478 step477 (PivotSteps.append 13068 mask 20 6891 z478 z479 step478 (PivotSteps.append 13068 mask 20 6871 z479 z480 step479 (PivotSteps.append 13068 mask 20 6851 z480 z481 step480 (PivotSteps.append 13068 mask 20 6831 z481 z482 step481 (PivotSteps.append 13068 mask 21 6810 z482 z483 step482 (PivotSteps.append 13068 mask 21 6789 z483 z484 step483 (PivotSteps.append 13068 mask 21 6768 z484 z485 step484 (PivotSteps.append 13068 mask 21 6747 z485 z486 step485 (PivotSteps.append 13068 mask 21 6726 z486 z487 step486 (PivotSteps.append 13068 mask 21 6705 z487 z488 step487 (PivotSteps.append 13068 mask 21 6684 z488 z489 step488 (PivotSteps.append 13068 mask 21 6663 z489 z490 step489 (PivotSteps.append 13068 mask 21 6642 z490 z491 step490 (PivotSteps.append 13068 mask 21 6621 z491 z492 step491 (PivotSteps.append 13068 mask 21 6600 z492 z493 step492 (PivotSteps.append 13068 mask 21 6579 z493 z494 step493 (PivotSteps.append 13068 mask 21 6558 z494 z495 step494 (PivotSteps.append 13068 mask 21 6537 z495 z496 step495 (PivotSteps.append 13068 mask 21 6516 z496 z497 step496 (PivotSteps.append 13068 mask 22 6494 z497 z498 step497 (PivotSteps.append 13068 mask 22 6472 z498 z499 step498 (PivotSteps.append 13068 mask 22 6450 z499 z500 step499 (PivotSteps.append 13068 mask 22 6428 z500 z501 step500 (PivotSteps.append 13068 mask 22 6406 z501 z502 step501 (PivotSteps.append 13068 mask 22 6384 z502 z503 step502 (PivotSteps.append 13068 mask 22 6362 z503 z504 step503 (PivotSteps.append 13068 mask 22 6340 z504 z505 step504 (PivotSteps.append 13068 mask 22 6318 z505 z506 step505 (PivotSteps.append 13068 mask 22 6296 z506 z507 step506 (PivotSteps.append 13068 mask 22 6274 z507 z508 step507 (PivotSteps.append 13068 mask 22 6252 z508 z509 step508 (PivotSteps.append 13068 mask 22 6230 z509 z510 step509 (PivotSteps.append 13068 mask 23 6207 z510 z511 step510 (PivotSteps.append 13068 mask 23 6184 z511 z512 step511 (PivotSteps.append 13068 mask 23 6161 z512 z513 step512 (PivotSteps.append 13068 mask 23 6138 z513 z514 step513 (PivotSteps.append 13068 mask 23 6115 z514 z515 step514 (PivotSteps.append 13068 mask 23 6092 z515 z516 step515 (PivotSteps.append 13068 mask 23 6069 z516 z517 step516 (PivotSteps.append 13068 mask 23 6046 z517 z518 step517 (PivotSteps.append 13068 mask 23 6023 z518 z519 step518 (PivotSteps.append 13068 mask 23 6000 z519 z520 step519 (PivotSteps.append 13068 mask 23 5977 z520 z521 step520 (PivotSteps.append 13068 mask 24 5953 z521 z522 step521 (PivotSteps.append 13068 mask 24 5929 z522 z523 step522 (PivotSteps.append 13068 mask 24 5905 z523 z524 step523 (PivotSteps.append 13068 mask 24 5881 z524 z525 step524 (PivotSteps.append 13068 mask 24 5857 z525 z526 step525 (PivotSteps.append 13068 mask 24 5833 z526 z527 step526 (PivotSteps.append 13068 mask 24 5809 z527 z528 step527 (PivotSteps.append 13068 mask 24 5785 z528 z529 step528 (PivotSteps.append 13068 mask 24 5761 z529 z530 step529 (PivotSteps.append 13068 mask 24 5737 z530 z531 step530 (PivotSteps.append 13068 mask 25 5712 z531 z532 step531 (PivotSteps.append 13068 mask 25 5687 z532 z533 step532 (PivotSteps.append 13068 mask 25 5662 z533 z534 step533 (PivotSteps.append 13068 mask 25 5637 z534 z535 step534 (PivotSteps.append 13068 mask 25 5612 z535 z536 step535 (PivotSteps.append 13068 mask 25 5587 z536 z537 step536 (PivotSteps.append 13068 mask 25 5562 z537 z538 step537 (PivotSteps.append 13068 mask 25 5537 z538 z539 step538 (PivotSteps.append 13068 mask 25 5512 z539 z540 step539 (PivotSteps.append 13068 mask 26 5486 z540 z541 step540 (PivotSteps.append 13068 mask 26 5460 z541 z542 step541 (PivotSteps.append 13068 mask 26 5434 z542 z543 step542 (PivotSteps.append 13068 mask 26 5408 z543 z544 step543 (PivotSteps.append 13068 mask 26 5382 z544 z545 step544 (PivotSteps.append 13068 mask 26 5356 z545 z546 step545 (PivotSteps.append 13068 mask 26 5330 z546 z547 step546 (PivotSteps.append 13068 mask 26 5304 z547 z548 step547 (PivotSteps.append 13068 mask 27 5277 z548 z549 step548 (PivotSteps.append 13068 mask 27 5250 z549 z550 step549 (PivotSteps.append 13068 mask 27 5223 z550 z551 step550 (PivotSteps.append 13068 mask 27 5196 z551 z552 step551 (PivotSteps.append 13068 mask 27 5169 z552 z553 step552 (PivotSteps.append 13068 mask 27 5142 z553 z554 step553 (PivotSteps.append 13068 mask 27 5115 z554 z555 step554 (PivotSteps.append 13068 mask 28 5087 z555 z556 step555 (PivotSteps.append 13068 mask 28 5059 z556 z557 step556 (PivotSteps.append 13068 mask 28 5031 z557 z558 step557 (PivotSteps.append 13068 mask 28 5003 z558 z559 step558 (PivotSteps.append 13068 mask 28 4975 z559 z560 step559 (PivotSteps.append 13068 mask 28 4947 z560 z561 step560 (PivotSteps.append 13068 mask 29 4918 z561 z562 step561 (PivotSteps.append 13068 mask 29 4889 z562 z563 step562 (PivotSteps.append 13068 mask 29 4860 z563 z564 step563 (PivotSteps.append 13068 mask 29 4831 z564 z565 step564 (PivotSteps.append 13068 mask 29 4802 z565 z566 step565 (PivotSteps.append 13068 mask 29 4773 z566 z567 step566 (PivotSteps.append 13068 mask 30 4743 z567 z568 step567 (PivotSteps.append 13068 mask 30 4713 z568 z569 step568 (PivotSteps.append 13068 mask 30 4683 z569 z570 step569 (PivotSteps.append 13068 mask 30 4653 z570 z571 step570 (PivotSteps.append 13068 mask 30 4623 z571 z572 step571 (PivotSteps.append 13068 mask 31 4592 z572 z573 step572 (PivotSteps.append 13068 mask 31 4561 z573 z574 step573 (PivotSteps.append 13068 mask 31 4530 z574 z575 step574 (PivotSteps.append 13068 mask 31 4499 z575 z576 step575 (PivotSteps.append 13068 mask 31 4468 z576 z577 step576 (PivotSteps.append 13068 mask 32 4436 z577 z578 step577 (PivotSteps.append 13068 mask 32 4404 z578 z579 step578 (PivotSteps.append 13068 mask 32 4372 z579 z580 step579 (PivotSteps.append 13068 mask 32 4340 z580 z581 step580 (PivotSteps.append 13068 mask 33 4307 z581 z582 step581 (PivotSteps.append 13068 mask 33 4274 z582 z583 step582 (PivotSteps.append 13068 mask 33 4241 z583 z584 step583 (PivotSteps.append 13068 mask 33 4208 z584 z585 step584 (PivotSteps.append 13068 mask 34 4174 z585 z586 step585 (PivotSteps.append 13068 mask 34 4140 z586 z587 step586 (PivotSteps.append 13068 mask 34 4106 z587 z588 step587 (PivotSteps.append 13068 mask 35 4071 z588 z589 step588 (PivotSteps.append 13068 mask 35 4036 z589 z590 step589 (PivotSteps.append 13068 mask 35 4001 z590 z591 step590 (PivotSteps.append 13068 mask 35 3966 z591 z592 step591 (PivotSteps.append 13068 mask 36 3930 z592 z593 step592 (PivotSteps.append 13068 mask 36 3894 z593 z594 step593 (PivotSteps.append 13068 mask 36 3858 z594 z595 step594 (PivotSteps.append 13068 mask 37 3821 z595 z596 step595 (PivotSteps.append 13068 mask 37 3784 z596 z597 step596 (PivotSteps.append 13068 mask 37 3747 z597 z598 step597 (PivotSteps.append 13068 mask 38 3709 z598 z599 step598 (PivotSteps.append 13068 mask 38 3671 z599 z600 step599 (PivotSteps.append 13068 mask 39 3632 z600 z601 step600 (PivotSteps.append 13068 mask 39 3593 z601 z602 step601 (PivotSteps.append 13068 mask 40 3553 z602 z603 step602 (PivotSteps.append 13068 mask 40 3513 z603 z604 step603 (PivotSteps.append 13068 mask 40 3473 z604 z605 step604 (PivotSteps.append 13068 mask 41 3432 z605 z606 step605 (PivotSteps.append 13068 mask 41 3391 z606 z607 step606 (PivotSteps.append 13068 mask 42 3349 z607 z608 step607 (PivotSteps.append 13068 mask 42 3307 z608 z609 step608 (PivotSteps.append 13068 mask 43 3264 z609 z610 step609 (PivotSteps.append 13068 mask 44 3220 z610 z611 step610 (PivotSteps.append 13068 mask 44 3176 z611 z612 step611 (PivotSteps.append 13068 mask 45 3131 z612 z613 step612 (PivotSteps.append 13068 mask 45 3086 z613 z614 step613 (PivotSteps.append 13068 mask 46 3040 z614 z615 step614 (PivotSteps.append 13068 mask 47 2993 z615 z616 step615 (PivotSteps.append 13068 mask 48 2945 z616 z617 step616 (PivotSteps.append 13068 mask 48 2897 z617 z618 step617 (PivotSteps.append 13068 mask 49 2848 z618 z619 step618 (PivotSteps.append 13068 mask 50 2798 z619 z620 step619 (PivotSteps.append 13068 mask 51 2747 z620 z621 step620 (PivotSteps.append 13068 mask 52 2695 z621 z622 step621 (PivotSteps.append 13068 mask 53 2642 z622 z623 step622 (PivotSteps.append 13068 mask 54 2588 z623 z624 step623 (PivotSteps.append 13068 mask 55 2533 z624 z625 step624 (PivotSteps.append 13068 mask 56 2477 z625 z626 step625 (PivotSteps.append 13068 mask 58 2419 z626 z627 step626 (PivotSteps.append 13068 mask 59 2360 z627 z628 step627 (PivotSteps.append 13068 mask 60 2300 z628 z629 step628 (PivotSteps.append 13068 mask 62 2238 z629 z630 step629 (PivotSteps.append 13068 mask 64 2174 z630 z631 step630 (PivotSteps.append 13068 mask 66 2108 z631 z632 step631 (PivotSteps.append 13068 mask 68 2040 z632 z633 step632 (PivotSteps.append 13068 mask 70 1970 z633 z634 step633 (PivotSteps.append 13068 mask 72 1898 z634 z635 step634 (PivotSteps.append 13068 mask 75 1823 z635 z636 step635 (PivotSteps.append 13068 mask 78 1745 z636 z637 step636 (PivotSteps.append 13068 mask 82 1663 z637 z638 step637 (PivotSteps.append 13068 mask 86 1577 z638 z639 step638 (PivotSteps.append 13068 mask 91 1486 z639 z640 step639 (PivotSteps.append 13068 mask 96 1390 z640 z641 step640 (PivotSteps.append 13068 mask 103 1287 z641 z642 step641 (PivotSteps.append 13068 mask 111 1176 z642 z643 step642 (PivotSteps.append 13068 mask 122 1054 z643 z644 step643 (PivotSteps.append 13068 mask 136 918 z644 z645 step644 (PivotSteps.append 13068 mask 156 762 z645 z646 step645 (PivotSteps.append 13068 mask 188 574 z646 z647 step646 (PivotSteps.append 13068 mask 250 324 z647 z648 step647 (PivotSteps.append 13068 mask 323 1 z648 z649 step648 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex13068

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness13068 : BoundedSquare 12 33 :=
  LiftTwo.bounded 12 33 Ex13068.P 13412 Ex13068.ops (by decide) (by decide) Ex13068.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness13068
