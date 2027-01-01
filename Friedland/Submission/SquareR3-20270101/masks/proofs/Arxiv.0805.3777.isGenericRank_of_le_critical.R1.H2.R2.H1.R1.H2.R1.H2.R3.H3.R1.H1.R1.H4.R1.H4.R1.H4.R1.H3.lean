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
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c))) (mm : ℕ) (heq : geometric (a*(b*c)) (r*(a+(b+c))) = mm) (startWord : ℕ)
    (he : catRows (a*(b*c)) (row a b c P) (r*(a+(b+c))) 0 = startWord)
    (hp : pass (a*(b*c)) mm m
      (startWord,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  simp only [short,grouped,he,heq]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex13690
def P : Array Point := #[(865,92310251974,123025659338),(395,135897905563,87869294358),(777,127561497294,49114843482),(912,111593817614,76757124627),(431,10124816539,26535546274),(42,82997343222,78922510511),(266,64919932832,1249987924),(989,88420812557,17774537261),(524,117404092727,44115212980),(498,30882441999,108823781400),(415,98853865055,96066398830),(941,14049001088,43352143671),(803,33094153737,84951948796),(850,108972168761,4448149328),(311,43681886593,22632854775),(992,113499368985,133785723167),(489,13152016454,41160609400),(367,20543337572,53089689655),(598,98162863200,77263468184),(914,5234592584,39211509261),(930,80818916293,64917985789),(224,127277947390,33202338028),(517,77036765599,8305410542),(143,92780615769,22797170004),(289,317814272,72400420827),(144,86433827635,11719508702),(774,82414068518,52839568136),(98,80874604128,46538374720),(634,52053695703,57119738594),(819,47637766578,13351556169),(257,136725320726,126962798022),(932,4793381685,66491128707),(546,2600620613,113116899594),(723,129684780645,136570830461),(830,25643926526,46438597996),(617,15969175164,64958480408),(924,27828096650,94987531347),(151,110497290322,57972328340),(318,124816409191,38817160145),(102,2917774005,100223413662),(748,58172048158,123210201355),(76,15550358491,125222623780),(921,37949912939,86614699256),(871,30365437258,53964062427),(701,86208461968,136606238728),(339,48537689728,90157804923),(484,23347737066,8963260778),(574,68981652032,12059291364),(104,6301280647,99634824339),(363,15446785135,5244407286),(445,136147556097,1652754538),(324,27450322249,51960842976),(626,48361904070,71109516984),(656,102668610360,61374313028),(935,113688712707,68376535127),(210,128429418729,80695085818),(566,23921973744,93262665207),(1007,93190899326,56767671714),(454,129722678291,47603971161),(887,7590703336,134089471076),(534,93581531827,38650868694),(267,116643617886,105592750162),(64,43645260410,56550035279),(825,36633812844,48069037823),(1012,82107803957,9083909094),(562,64087004009,119494497175),(938,24333591724,98152280680),(15,64481219149,120377706770),(96,58760653067,62387903443),(737,81175303023,93426011536),(861,72476734284,13751144899),(409,42595385951,53674581998),(728,50031788356,26871375586),(845,113338355421,7048029632),(804,37184178445,133131275170),(685,73673346851,29194753369),(641,2967061163,19857416585),(2,100751146138,26219184879),(627,43289292293,53508455106),(506,7469017371,74567684994),(848,36697572811,20731749553),(889,30643894181,133593868019),(342,132122499736,135704819511),(250,49314071836,19275389769),(983,41275218355,53961557308),(334,50136886093,92936063746),(721,131384242222,122076881431),(892,89730214269,66663169430),(65,85271311669,127471701748),(196,95057694869,46762667123),(582,52872325510,68004508551),(228,59049297222,68711672963),(245,89459456220,92921895740),(823,346703133,29526607396),(146,28323492234,83935725828),(1003,45950062768,34064731696),(557,30752308485,42991354176),(459,86857543751,131879520890),(94,53464334138,123467591868),(83,123310014200,113036063569),(328,80203253764,5677194682),(897,59590685448,19435188227),(521,51675094361,38115615362),(502,98233152792,109962272635),(112,58271849990,112338758115),(309,93510825602,78937225869),(565,7340125045,95753643063),(299,60841110728,110408032205),(724,34634127980,10610422000),(128,24487825496,12025675768),(561,70636598583,118182587006),(341,68225321472,8227071159),(835,76914445524,30349762287),(554,105673278225,4855435394),(209,120259381325,1290415601),(994,64591627408,119223562199),(618,40054624088,44876348449),(913,63727594488,25176683348),(602,107588316557,20618615212),(295,123792639456,89630364736),(456,111558240240,130827861025),(925,27552805403,70314292001),(611,135500042296,121900760634),(818,90035561638,70994983312),(1022,12792868261,77453799585),(325,102381061278,90583638637),(590,133704572803,110785009879),(248,51602869362,105304001093),(298,94272588813,135721577650),(189,44742757715,99112203361),(194,25784375798,122090315225),(842,94550661242,29010864569),(192,3241642982,74258542043),(34,115879268380,85474739939),(628,71621851980,113463761619),(673,15513688002,68601573490),(962,13702921067,111005542797),(488,88512230670,55715319943),(71,116816738332,79918302939),(92,35658605392,116967297204),(696,136101242955,111088370211),(776,13667535770,90282281795),(134,118006826952,3802141494),(154,55502873365,24656313763),(40,11285624010,70018455427),(863,34453564087,36809014921),(987,64054631617,10018809291),(717,110809402706,118083726398),(1010,116461385699,129974332643),(910,18281480081,42198141040),(700,71526525570,59152351843),(401,89409507665,109024135860),(858,50014639348,5942857889),(990,116458507841,86602841918),(538,35023053706,21197915629),(283,3656046887,39680995395),(535,4476634134,114802116422),(832,91077941502,5729592254),(242,74129715534,8340234232),(221,130200701917,57901873244),(883,130424815723,65029691294),(604,126991307183,119786472457),(846,7943274823,97074707824),(430,102419335985,90544866893),(594,98617615567,20180747394),(282,88508952994,136624148765),(462,96613080308,57349718342)]
def ops : ℕ := 0x8001000c00400180050020007002400a002c011003000d004000e004c00f00480140054016005c0190060020007001b006801e0077fff007c02300840220098025009002700a802b00b002800a402d00b802f00c403200cc03500d003600c003700e003900f803b00e803c00f403f010804301000440114041011c04801280460130049012c04dfffc051013c0500138052014c0540154057015805901700580168060017405e017c061016c066018c062019006501a0069019c06c01a806d01ac06f01c007401c7fff01cc06e01c807501d807701e407801ec07f01f007e020407d020008801e8083021008702180850238089020808b022808c023c08d02400940248093025809102540970260099026809b027009e02740a4027c0a3fffc0a202940a0029c0a802840a602b00a902bc0aa02b80ab02b40b002c40b202cc0b602d00b502dc0b902e00bb02f40ba02f00be03000bf030c0c50307fff03100c203200c703240ca03180cc03380cf03400d103500cd032c0d2034c0d503580db035c0da03640d803740e003780dc038c0e103940e2039c0df03a00e403a40eb03980ec03b40ea03b80ef03c80f0fffc0f103e40fe03d80f303e80f503d00f703f40f8040010103ec10203f00ff0414104041c109041810a040c10b043010d04381080444115044810f044c1100453fff045c1160460119046c11a047411c0478120047c12204841240494123049c12604a412c04a812804bc12b04b813004b413104d413204cc13404d813804dc13904f013e04e813b04fc14104f41400508143fffc1440514146051c148053014a054014b052414e054814d054414f054c15505501580558159056c157057015e057415a058415f058016205901650598163059c16905ac16805b3fff05a816e05bc17005b417205c417305d017705e817505ec17905d817805f017d05f817f0608180060418306101850620189062c186061c18d0640193064418f0638192065c18a065018cfffc1950660199065819b067019d066819f06781a106881a006901a5068c1a706b41a806a81ab06981a906c41ac06c01ae06d41b306c81af06dc1b406e01b906dbfff06ec1ba06f41bf06f01be07001c207041c307101c807141c6071c1c9072c1cc07341cf07281ce07481d407541d607441d707401d307601db07701da07641dd07781e007841e2077c1e307a01e607901e70797fff07a41ea07ac1ef07d41ed07b81f007b01f107cc1f407c81f607e01fd07dc1f907e81fb07f01fe08001ff0804202080c2080810205082c206081c209082bfff083020d083820f08442130854210084821408582170874218086c219086821c08782210890222088021f088c226089c228089422a08ac22908b422f08c022c08c823308b823508c423708d823408e424608e3fff08f023e08ec23a08f423f0900242090c24409142470904248092824e092424c092c24d093c25009482510950256094c255095c25e096425c09682580977fff096c260098425f09882630990266099c26909a026a099426d09ac26c09c827009d027309b826f09d827709d427109e027909e827b09f028009f427e0a042820a1427f0a242830a102880a182870a2828d0a2c28c0a3828ffffc2900a482910a542930a502960a602970a6829d0a6429f0a7029e0a6c2a00a882a30a842a40a942a70a982a80aa42ab0ab42aa0ab02ae0acbfff0ac02af0ad02b30ad82b50ac42b80adc2b90ae82bc0af42be0aec2bf0b002c20b042c30b1c2c50b102c90b182cd0b202cb0b402ca0b302cf0b382d20b4c2d10b5c2d40b542d60b602d90b742da0b6c2dc0b802df0b842e2fffc2e30b782e40b9c2e50b982e80bac2ea0ba42ee0bb02ed0bc02ef0bc82f10bdc2f30bd02f60bd42f80be42fb0bf02fd0be82ff0bf83000c07fff0c083030c203040c2c3060c1430d0c283070c3830f0c303090c403130c443120c503160c603150c643170c6831b0c7031e0c743200c8831f0c843230ca03240ca83250c9c3290cac3260cb832c0cb432ffffc3300cd43320cc43330cd83380cf43340cdc3390cec33a0cf833f0d0433c0d003430d183420d243440d303470d3c3450d2034a0d3834b0d4034d0d443530d503560d603520d6bfff0d5435b0d5c3590d7835c0d8035f0d743620d8c3610d983640d9c3690d9436b0db43680db836c0dc036f0dc43730dd43740dd836a0dc83780ddc37c0de837b0de437e0df437f0e043800e0bfff0e103830e183870e2438b0e203850e283900e4438d0e3038e0e583920e4c38f0e503970e5439c0e6039a0e6439d0e7839b0e8039f0e943a20e843a30e903a60e9c3a90ea83a8fffc3ab0eb43ac0ec03af0ec83ae0ecc3b40edc3b10ed83b90eec3b50ef83ba0ef03bd0ee03bf0f083c00f0c3c10f243c50f103ca0f183c80f1c3cb0f303ce0f343cf0f403d10f483d30f503d5fffc3d60f603dd0f5c3d90f6c3dc0f7c3da0f783e10f803e30fa03e20f943e40f983ea0f9c3eb0fb03e90fb43f10fbc3ee0fd03f70fc03f30fc83f50fe4401fffc3f60fe03fb0fe83fc0ff43ff0ff8404100040210184031014408102440a103040b101c410103440e105c413103c412104441d10504151058419106041a106c41c107841f1080421109c42210b0423fffc42410a4425109842f10c442d10c842a10d043310d843710e043910e843510f843d10f0442110043b10fc441111044311144461128447112044b11304491137fff1138452113c453114045111584571154458116445a115045b117045d118045f1178462118c4611190465119c468119846911ac46a11b046d11c046e11c846f11cc47111e047411d447c11d847911ec47a120047e11dc481fffc47d11fc48312084841214486121c488122848c122448b1240491123848f12484941234497124c4951258499126c4a212604a012684a612844a5fffc4a312904a812ac4a712a84ad12b84af12b04a912c84b4156855b156455d157055f15785611580562159056c158c565159856715a456815a856d15ac56f15b857115c057415cc57215d457915e84b0fffc57715f057815d857f160058115f458215f8585160c5841618588161c589163858b162858c163458f16485911640593165c59616505981664595166c59c167bfff166859f16745a216845a316905a6169c5a516a05a916a85ab16b45ac16b85b116bc5b016cc5b216d05b616d45b716e05b916e85bc16ec5be16f45bf17045c417005c217185c317245c717205ca172c4b112cffff17305cd17385cf17405d217445d317505d517585d9175c5d817685de17745dc177c5db17805e117885e417985e3179c5e917ac5e517b45e817d05ec17bbfff17c44b517c05ef17c85f617cc5f717e05f517e45fb17e85fc17f85fd17fc6001808601181c60418186051820603182460b1838611182860d184060c184c61218506161860615186461a185c61c186c4b71877fff188061e187c622188462318986241894628189c62d18b062a18a462b18b862f18c063a18c463318c863518d863818dc63918f863b18f0640190863d190c63f191bfff190464b1910645191c64a192064d1930649193864f19446501950652194c6561960657196c655196865c197865d197c662198c66119906601994666199c66e19a866819b066b19a466f19d04b6fffc66d19c467219cc67619d467019dc67b1a0067819e867c19e46831a0867d1a046861a1c67f1a2c6851a106881a2468a1a3868d1a406931a446921a3068f1a53fff1a546961a646971a6869b1a6069d1a7069f1a8069e1a846a51a886a41a9c6a61aa06a91aa86ab1ab46ac1ab86b01abc6b21ac46b31ad46b41ad86b71ae06b91ae86bf1af06bb1af46c11af86c01b0c4b8fffc6c21b106c71b246c51b3c6d41b286cb1b186cd1b306ce1b446d31b486d71b646d01b546d81b6c6d61b686dc1b786e31b746df1b806e11b886e51ba06e41b9bfff1ba46eb1bb06e71bbc6ea1bc06ee1bc86f31bc46f51bd06fc1bd86fa1bdc6f81bec6f91bfc6fe1c046fd1c0c7021c007041c147071c2070e1c247061c2c70f1c4470a1c347101c4c7191c507151c584ba1c7471e1c33fff1c687171c707181c7c71b1c9c7201c847221c8c7261c907281ca47251cb072b1cb872d1ca87331cbc7301cc47351cc87361cd07391cec73a1cfc738fffc7431cf073d1d0473e1d007451d087441d1c7461d2474a1d347481d3074e1d4074f1d447551d2c7531d487541d5875e1d647571d6075b1d6875d1d7c7611d807621d8c7651d9c76a1d907661dac4b91da7fff1db07681db47721dbc7711db87751dc07741dcc7771dd87781de477c1de877b1df87801dfc77d1e107861e0c7851e207891e2878c1e1c78b1e0878e1e4078dfffc78f1e487911e4c7941e587951e5c7991e6079a1e6c79c1e7c79d1e787a01e847a41e8c7a21e947a71ea07a91eac7ac1eb47aa1ebc7ae1ec47b21ec07b41ecc7b61ed47b71ee07b91ef07bd1f004bbfffc7ba1eec7be1efc7c41f147c11f087c31f187ce1f247c71f207ca1f307cd1f3c7d01f547d21f507d11f587d71f4c7d91f707da1f607dd1f6c7df1f807e31f787ea1f847e2fffc7e51f907e61fa47e71fac7ec1fa07f11fbc7ed1fb87f31fc87f51fd07f81fd87f71fec7fd1fe47fa20047fc20007fe1ffc80220108032014806201c808202480b202880d203880c203c4c52040814fffc8112048816205c81920788132068818207081d207c82220808232084825206c824209c829209882820ac82d20b082a20b882f20c083220d483120cc834fffc83620e083920ec83720f883c210483f20f484621008432108844211484821308492128847213484e214c84b213c8502144855215885221508572170858216885d216c8592178864218086321884bc2184865219c86621a3fff21a486a21b086b21b886f21b487121c087921cc87521d087221d887721ec87821f487a21f087f21f888622008822204888220c885222bfff221c88f222488c222c88d224888e2240891224c89422588972254899226089c226889e227c8a222908a0226c8a1229489d228c8aa229c8ab22988a822bc8ae22c48ad22c08ac22c88b622d08b522cc4c6fffc4c722dc8b922e88b822ec8bd22f08bf22f88c123088c0230c8c423148c6231c8cb23248ca23208cc23348d323488cf23408d123508d523588d723648dd23704ca236c8dafffc8d823808de23888e1238c8df239c8e423988e523a08e923a88eb23b08ed23b88f223bc8f123d48f023d08f823e88f723e48ff23d890123ec8fe23f48fc24009082408903241090524244ccfffc906241c90b243090f2428910243891124349132450916245c91224689192478915246c91c24749212488924248c9202498925247c92724a092a24a492c24b7fff24ac93024b893624c892f24c493524d093324e093924f093724e893b24f894024fc9412510943251c9422514946252094a252c949253c94d2540952254494c255494e254c9582550957256c95925744c8fffc956256895c257c95e2580961258c965259096625a4968259c96e25b096b25b496a25bc97025c497525c897325d097825dc97b25d897a25f897925fc97c260097dfffc98226049832620986261498c263498a263898b263c99626409922650993266499b26449952660997267099a268499d267899f268c9a526809a226989a826a89a926909ab26b89b026b49af269c4c9fffc9b126c89b426d49b726e49bc26cc9b626ec9ba26f89b826fc9c027089bd27109c1271c9c327149c627249c827289cd27389d0272c9cf27509cc275c9d52763fff27589da27649dc276c9de2774ab2277cab32ad4ab92ad8ab42aecab82adcaba2af0abd2af8abf2b0cac02b04ac22b10ac52b18acb2b1cac82b24aca2b30acd2b38ad12b3cad02b48ad62b4cad527844cb2b53fff1334adb2b60ad72b64adc2b78add2b68ae02b7cae22b84ae42b8cae72b98ae92bb8ae82bacaec2bbcaed2b94af52ba8af12bc8af02bd0af32bd8af82be7fff2becaf71338afd2be8afe2bf0aff2c00b012c08b042c14b032c18b072c24b082c28b0b2c30b0f2c34b0e2c48b102c5cb112c4cb182c50b192c54b162c68b1c2c74b1b2c7cb1e2c84b202c88b2327904d0fffcb242c94b262c9cb282ca4b2a2cacb2e2cb4b312cbcb2c2cc0b332cc8b372ce4b342cd4b362cf0b382cecb3d2cf8b3f2ce8b422d00b412d0cb442d18b472d14b492d20b4bfffcb4a2d30b4d2d40b522d38b4f2d50b512d4cb572d58b592d54b582d68b5b2d7cb5c2d78b5d2d88b602d8cb662d84b642d94b6a2da0b6b2da4b672db0b6d2dbcb702dd4b732db8b7427804cf2dc7fff2de4b762df0b722ddcb7b2df8b7d2de0b7a2e08b7f2e04b832e00b842e1cb892e14b862e28b882e2cb8c2e34b8e2e44b922e4cb962e40b8f2e54b972e60b9a2e50b9bfffcb992e70b9d2e78b9f2e94ba22e84ba32e90ba02e9cba62ea8ba82ea4bac2eacbae2eb4bb02eccbaf2ec8bb12ed0bb52edcbb62ee0bba2eecbbe2efcbbc2ef4bb92f00bc32f04bc227884d1fffcbc42f14bc82f18bc72f28bc92f30bce2f34bcb2f3cbd02f44bd42f48bd32f54bd72f58bda2f60bdb2f74bde2f70bdf2f64be62f9cbea2f80be12f88be32f97fff2fa0be42fa4beb2fb8bec2fb4bf02fbcbf72fc4bf32fd0bf22fe8bf92fd4bf62fe0c002fecbfc2ff4c012ffcc033008c053028bfe3018c04301cc08302cc093034c103038c0c303cc113048c17279c4d2fffcc15304cc143058c183064c1a307cc1c306cc203078c213074c253088c233098c2b309cc293090c2830b0c2d30b8c2f30c0c3130ccc3230d0c2a30d8c3830dffff30ecc3930f0c3e30f4c3a3104c353108c3f3114c473118c48310cc493100c443130c4a3138c4d3140c4b313cc523144c55314cc543158c593160c573170c5b3168c5d3178c5f3180c613190c6227944d3fffc9ec318cc673198c6831b0c6531a4c6a31acc6e31b4c6f31c0c7131d0c7231ccc7631d4c7731e4c7831f0c7b31fcc8431e8c7e31f4c803208c853218c873204c8b32249e6320cc8afffcc903220c8c3238c8d3248c8f324cc913250c963254c973260c9a326cc99327cc9c3278ca03284c9d3288ca33294ca63290ca732a8ca832acca932b0cae32b4cb132bccb027ac49c32d0cb5fffccb232e4cb332e8cb832d8cbd32dccbb32f0cbe3304cbf330ccc03308cc43314cc73320cc63324ccd3328ccc332ccd03338ccf3344cd23350cd63357fff335ccd93360cd33368cdd3370cde336cce13388ce4338ccdf3380ce533a0ce633a4ce733b0cef33acced33a8cee33c4cf533c0cf233dccf333d8cf433e0cf933f4cfa33eccfc33fccfe3400d0227a44d4fffcd013410d033418d05341cd083428d0b343cd093430d103438d0d3444d12344cd14345cd153460d1a3470d193458d1e346cd1d347cd203490d21348cd223494d26349ffff34a8d2834a4d2c34b4d2f34b8d3034c4d3434ccd3534c8d2b34dcd3634e4d3a34ecd3834f0d4234f8d3d3500d3f3514d41350cd483510d473518d49352cd4d3530d4f3528d503548d53278c4d7fffcd513554d543538d5b3558d573570d583564d5d357cd613568d633578d643598d623594d60359cd6835a4d6a35acd6c35b4d6f35c0d6e35c4d7335d0d7635c8d77fffcd7a35e0d7c35e4d7535f8d7f3600d7d3604d8235ecd863614d833624d873610d883628d8b3640d8d3630d8e364cd8f3644d923658d943660d95365cd9a3670d99366cd9e3680d9d3688d9f27a04d5fffcda41358da33694da73698dac3684da836a4dab36bcdaa36b4dae36ccdb536c4db036c8db436d8db736e4db836e8dbb36f0dbe36f4dbf3700dc23704dc33713fff1360dc53718dc73728dcb3720dcf3730dcd3724dce3750dd03748dd33754dd63744dd8375cdd93768ddb377cddc3784dde3774de0378cde23794de43798de737a0dea37acde937b0ded37c8dee27a84dbfffcdef27b8df037c4df637dcdf337d0dfa37d4dfb37e4df837f0dfd37f8dff3808e033804e003814e043820e063828e073844e093834e0c382ce123838e133840e0ffffc9f03850e153858e183864e1a3870e1d3878e1f386ce173888e243884e203894e28388ce2a38a4e2b38b0e2638bce2d38c8e2738cce3638c4e2e38d0e3038d4e3738e4e3e38e0e3b38f0e4127b44d9fffce3a3910e3d38fce40390ce473918e423924e453928e4d3920e4b3930e4f3938e533944e503948e543958e553964e573960e5b3968e5d3980e63397ce5c397bfff3984e643988e663994e6839a4e6739ace6a39b0e6d39bce7039cce7839d8e6e39c4e7239e4e7439dce7c39d4e7a39ece7e3a14e7d39fce813a0ce823a1ce803a18e883a24e8f3a40e843a28e9327e44ddfffc4dc3a34e8c3a2ce8e3a44e923a50e953a68e983a58e973a64e9b3a80e9d3a70e9e3a84e9f3a8cea23a90ea83a94ea73a98eb13aa4eaa3aaceac3ab4eae3abffff3ac04df3acceb23ad0eb83ad4eba3aecebe3ad8eb73ae4ebf3af0ebd3b00ec13b08ec63b0cec43b1cec53b24eca3b20ecb3b40ed23b44ecc3b34ece3b4cecf3b54ed43b5ced83b84ed63b6ceda27bc4defffced93b8cee53ba0ee73b98eec3ba8ee93bb4eeb3b90eee3bbcef03bc8ef13bccef53bd8ef73bd0ef83bf4efa3becefe3bf0eff3c04ef93c0cf0b3c08f003c28f043c14f09fffcf073c20f063c30f123c38f0d3c3cf103c44f133c60f163c50f153c64f173c68f1c3c6cf1d3c78f1f3c84f253c8cf263c88f273c80f243ca4f2b3ca0f2d3cb0f2e3cd0f303ca8f2f27c84dafffcf353cc84e13cc4f373ce4f383cecf3a3cd8f3d3cf0f403cccf413cf8f433cfcf423d10f473d20f453d18f493d2cf523d50f4a3d58f573d6cf533d64f553d6bfff13810103d7100f402d00c4050edc40390114035012404d016405501740690184079019407501c406d020407d0214089025408d026409102740a102a40b502940ad02c40b903040cd03140c8f5d27f04ebfffd03440d903540dd04340e103940e903b40f103e40f504240fd04141010444115046412d047412104a4135049413d050413104e41450524155057414d0594163fff415905a417505e416d05c418105f4189061418d069419106b41a1066419506741a906c41b907241b507141bd07341c107a41d107541dd07b41d908041f107e420907841f507f42110864214f5e27f44e2fffd08310a0edd422108a421d081422d089423908d423108f42410914249095424d0944259097426109f4269099426d09c428509d42810a442890a342950a6429d0aa3d63fff42ad0a942b90ac42a042b42c10b242bd0ad42c50b342d10b542d90b742e10b942e90bb42f10bd42f90bf43010c443190c5431d0c143090c943210cd43290cb43310cf43390d04344f6027f84eafffd0d6434d0d2435c9fa43510d543650d843690dd436d0dc437d0de43890e043850e343990ed43910e743a50e543ad0ea43bd0ee43b10f143c10f243d90f343dffff27fd0f443f50f843d50fb43e50fa43f90ff44010fc44091044415101441910744211034429109443110b4439111443d1124441113445511744651164471114447511b448511a448d1184478f6228104e3fffd11f3d7d12244811264491127449512844a512a44ad12c44b512f44c113344c512e44d113644d513744e113a44f113b44e514144f913d44fd14045091434513fff4531146452514545211474528ede453514b453914f45451524541154455915a454d1584555159456d15c457515f457916045851634589164459916c459516745a116945a916e45ad17045b4f6128004ec45bd171fffd17245cd17445d517845ed17d45dd17645e517f45e917e4601182460d184461d18846151864629189462d18c460518e463518f464119246451934663fff46511954675197466d199465919c46791a2468119f468d1a546911a746a519a46991aa46a11ab46b11ae46bd1ad46c51b346d51b046d11b246d91b846e91b746e51bb46f11bd46f91bf4700f6428044f013b49d2fffd1c1470d1c547211c247111c9471d1ca47411cb47351d247311d1473d1d347391d6475d1d447551d847691e447651df476d1dd47791dc47891e047844effffd1e347a09fb47951e747a51e647a91ec47b51ee47bd1f047c51f247d11f347d91f547dd1f947e91fd47f11f847fd1fb48011fe4805202480d20448152064821207482d20c482520a4838f6628084f5484bfff280d2114835215484d20f485d21a48512184879216486521b487121f488521d4881223489122248a52254899228489d22f48a922c48ad22e48b523148c1234fffd237281523248d923348e523a48f123848f923b48fd24448f5241490d2484915242491924749352494939250490124a494d24c492d251493d25449592594955258495d252496d25c4974f6528384f1fffd25e2819261497d260498926349912664995269499d26a49b126b49b926d49bd27049a127149c927349d927449e527849d527749ed27c49f928049e927d4a04a07fffd2834a1d2854a092844a192884a2528d4a2d28a4a3928c4a3d2924a412934a5d2914a512984a5529a4a5929c4a6529d4a6d29e4a812a64a7d2a14a892a34a9d2a54aa12a94aad2ac4ab4f6328204f228292ae4acd2aa4ac12affffd2b14ad92b24ad12b54add2bc4ae12bb4ae52ba4af52bf4af92c04b052c24b0d2c64b112c54b1d2c84b292cd4b2d2cc4b492cf4b3bfff4b412d34b50a094b5d2d14b592d54b612d94b692db4b752dc4b7d2e04b852de4b892e34b912e54ba12e64b9d2ea4bb12e94bad2f34bbd2ed4bc12f24bc52f64bd12f54bf12f84bdd2f94be8f6928304f64becf674bf52fffffd2fe4c013024c0d3014c113054c2930b4c1d3084c3130d4c253064c393114c553104c3d3124c5d3144c613164c6531b4c7131d4c7d31a4c7bfff4c8cf6a4c853204c893264c913284c9d32a4c9532f4ca53304cad32c4cb932d4cc53334cc93344cdd3354ced3364ce533d4cf133a4cf933f4d013414d0d3424d193474d113454d2134f4d2cf6b283c4f34d29349fffd34c4d4134d4d4934e4d4d3514d5d3564d5135a4d553594d7135b4d793584d813634d8535f4d893644d9d3684d953664da536d4dad36e4db136a4dbffff4dc93704dc53764dcd3744de53754de13774df537a4df137b4df937f4e013844e213864e053894e0d3854e2d38a4e3538c4e1d38f4e393914e553924e413944e4d3964e5d3984e7539c4e6cf6d282c4ee2848f6e4e693a0fffd3994e7d3a14e793a24e913a64e953a34ea13a94ea93ab4eb53ac4eb93af4ec13b44ecd3b54edd3b14ee13b24ee93b64ee53bb4ef53bc4ef8a20fffcf784efd3c04f093c14f0d3c54f113c74f193c84f253cd4f2d3d04f453ca4f393cf4f493d34f553d74f513d64f613da4f653db4f753dc4f853df4f813de4f8d3e24f993e44f9d3e54fa0f7128404f9fffcf774fa8f7b4fa53eb28853ec4fb93ed4fc93ef4fc13f34fdd3f44fd53fa4fe13fc4fd93fb4fe53fe4ffd402500140150114054ff5403501d4065029409502ffff287cf795030f6c5035408503940f504d41150494105055417506541b505141a507d41c5061423507941d5085420508942450a1426509542a50ad42c509d42950b942d50bd43250c143350c4f7d28884f450f143d50fffff50f9440510544751094445119445510d44a512d448513144f512544e51414535135452515945a514545851514625155459515d45b517945f51754645187fff5195466518d45c519d46951a1565559946d559156855a956755b156955c156b55b556f55b957255cd57655c557755d557455e557855e957f55f158555f957b560d57d560558751bcf7a28784f83dfd58051abfff3df15885619582562558b562958d5631584563d5905639592565d593564559456555985665596567159b567559a567d5a156895a356795a45694f80fffd5a051c15a83d355a756a55aa56ad5a656c15ad56b15ae56bd5b256d95b356d15b156d55b856dd5c356ed5b956f95ba56f55c056f15bf57055c5571d5c657295c257255c457215cc51acf7e288c4fcfffd46e572d5d057395d157355d457495d357555cf575d5d957695d6576d5dc57615dd57815de577d5e157895e4578d5e657955eb57a95e757b95e857a55ec57bd5edfffd5f257c15f157d15f357d943858015f957ed5f757d55f857e95fc57f55fe58055ff5811602581560358196075821609582960b583160d584560f584960e5841616584d614585561751b0f8528a04fbfffcf735860a0d51c561a586561c587561b588d61e588161f58996245885627589562b58a162a588962e58a562c58b563058c562f58cd63258d163558e563758e14723e04a2458dbfff58f163a58f563f58ed640590563e590d642591164659156475921649593164a592d64f594564d594164e594d6545949655595965f5961657596d65a5971661597965951ccf6828444befffd475289565d59896635981668599d669599166659a966559b166b59b966f59c966d59c567359c167559d167659dd67959e167a59ed67d59f968059fd68159f3fff28a568451d16855a0d6865a1d68a5a256885a0968f5a3168e5a456905a3568b5a496955a516935a616975a6969c5a6d6965a6569d5a7969f5a816a15a8d6a25a916a55aa96a95a9d6a651e0f82289c4f7fffd6ab5ab96ad5aa16ac5abd6b35ac16b15ad96b25ad56b45add6bd5ae56b85af16bb5afd6ba5af96c25b156c35b016c15b1d6c85b116c65b316c95b2d6ce5b296cffffd6d45b356d05b456d25b5d6da5b4d6d55b616d65b656df5b716db5b756e05b796e15b8d6e25b996e45b956e75ba16e95bad6ea5bb16ee5bb56f15bbd6f55bc16f25bd96f45be56f851dcf8628b04fdfffd4765bcd6fb5bdcf835bf16fd5be96fe5bfd7005c057035c117025c157065c1d7085c2570a5c2d70e5c3d70c5c357115c417135c497145c557165c617175c6ffff5c64f885c694795c7171d5c7971f5c857205c897235c917255c997275ca57285cad72d5cb172a5cb97315ccd7345cbd7325cd97305ced7355cdd7385ce573c5d0d73a5cf573f5d0174151e8f8428504fa5cfbfff5d14f8951f17465d117485d0974b5d1d7495d297545d397515d317525d357565d3d7535d417595d557575d6175c5d6975b5d7575e5d7d7615d817635d88f8bfffd47b5d917655d9d7665da176b5dbd76a5da576c5dc176d5dd176e5dc57775dc97765dd57735de97785de577b5df977c5df57815dfd7825e0d7805e157875e117865e257885e3178b51f4f8728ac4ff5e35790fffd78f5e297915e397935e497945e557985e5d7965e6979b5e717995e7579e5e7d7a25e857a05e8d7a45ea17a55e997ab5e9d7aa5ea57ad5eb97b15eb17b4fffd7b05ebd7b65ec97b35ed57b75ee57ba5ee17bb5ef17c05efd7be5ef57c35f097c15f117c65f157c85f1d7c95f297cb5f317ce5f357d35f3d7d05f497d15f517d95f5d7d55f597d851f8f8a28984fe3e3147f5f697dcfffd7df5f6d7dd5f857e25f797e45f8d7e05f957e65fa17eb5f9d7e95fa97ee5fb17ed5fe57ef5fc17f45fc57f55fcd7f25fd97fa5fdd7fb6003fff3e354805ff17f86005802600d7fe5ff58045ffd80560198086025807602980b603980c60358106045812603d815604d81460598176061822606581b6071823607581a607d81e60858245218f8f28b4500fffd8255211827608182660a182960a982d60b182b60c582e60c182f60c983360d183560d983760e183960e983b60f183e60f583f6109841610184a612d8446117fff5205843611d84d6131849612184f611984e614d85161418546149855616185661698576171859618185b6179861617585f61898656191866619d86961b1868618d86b61bd86e61c586d5220f9128a8504fffd87261a987061cd87461dd87561d987861ed87961f987c61e987f61f588062058836209884621588b6221887621988c622988f622588d624189162398936249894fffd897625589a6259898626589c628989f627589e62818a362a18a562858a6626d8ac629d8a462a98a962ad8ad62b98af62c18b162cd8b662d58b262d18b862e58b762e98bc62f58c0520cf8e28b850ffffd48262ed8c162f98bf63098c5630d8c463198c863258c763298cb63318d263458cd63398cf63418d363598d4635d8d963718d563618db63758df63698e6638ffff52298de63818e463858ec63898e863b58e563ad8e963a98e763bd8f063b98f363c58f263d58f463e18f763d98f963e98fc63ed8fe63fd9006409901641d8fd640d9046419909642190c5230f9228bc510521ffff641590a642d90d6439911643d9136449914644191564619176459919646991b647191d648591f648191e64899236499924649d935649592964a992c64ad93464a3fff64bd92d522d93064b993164c993664cd93764e193d64e993964ed93c650193f650594364f99466509944651d9496521945652d94a654194f654594d6531952653995365559565224f9428c85025238f9cfffd958655195a656595c657595b6579957657d96165899606591963659d965659996865b196965a996d65c196f65b996b65c597265cd97565d197765d8f9ffffd49065ed97865e597d65f997a65f197f6601981660d982661198566199876625988662d98e662998c665598d6659997666199f667599b666999e668199966899a166719a4668d9a5523cf9028c0514fffcf9e6698a43669d9aa66a19ab66bd9a966b19ad66b99b066c59b266cd9b466d99ba66ed9bd66f99c067159bc66fd9c167099c367199c4671d9ca67319c8672ca333e77fff673d9d267399c967359d0674d9d467459d567699d667659d767759d8676d9dc678d9df67859e467819e6679d9e267959e867ad9e967a99ed67b99ec67c59ef67c19f267cd9f45234fa02910501663d436fffcedf50d199067d99f968119f567dd9fa6821a096829a05682d9fd6831a066845abf681dabd6839ac16af9ac56b01ac36b09ac66b25ac86b1dac46b29acc3e8d4915249a0d6b2dace683ffff6b35ad06b3dad16b49ad36b5dad46b55ad66b65ae06b61adb6b8dadd6b69ae46b7dade6b89adc6b95ae76b99ae86ba9ae96badaec6bb5af06bc999150e4ee0261042efffda10524da126bc5aef6bb9af36bd5afa6bd1af66be1afb6bddaf96bf5b016c01afc6c09afe6bfdb046c15b036c25b0a6c1db0b6c31b0e6c21b0d6c3db116c4bfff5261a1368b9b136c41b146c55b176c71b186c79b166c69b206c65b1f6c6db1d6c89b216c91b236c99b256ca1b2a6c9db2c6cb5b2e6ca5b2f6cc5b306ccdb346cd9b356cddb326ceda145250fa228d05116cebfff3e85a156ce5b386d05b3c6cf5b3e6d01b426d15b3f6d11b436d19b486d1db496d29b4b6d31b4d6d39b4f6d45b546d5db526d55b536d59b5c6d61b596d74fa5fffda176d6db5f6d81b5e6d8db5a6d85b6a6d89b646d95b676db5b666da1b6c6da5b6e6dc9b6f6dadb766dc1b746dc5b736dddb786de9b796dedb7c6df5b7e6e01b7f6e05b826e15a2f525cfa72918512685bfff6e0db886e11b896e19b876e29b8c6e35b8b6e45b936e39b8f6e41b976e55b926e51b9c6e59b986e7db996e75ba16e6dba76e81ba46e79ba56e89ba36e99a2afffdba96ea9bab6ea1bad6eb9bac6ebdbb36ec1bb16ec9bb46ed5bb66ee1bb96ee9bb76eedbbc6ef9bc26f0dbc06ef5bc16f15bc46f21bc66f1dbca6f35bc96f2dbce6f31bd06f4da2b5254fa4291451368b3fff6f45bcf6f51bd56f49bd86f71bd66f69bd96f5dbdd6f7dbdb6f81bde6f89be16f8dbe56f99be96f9dbea6fadbed6fa1bec6fbdbee6fc9bf36fc1bf16fd3fff68a5bf76ff1bf56fedbf66fe1bf96ffdbfe6fe9bfd7001c037015c027011c017019c087029c0c701dc0b7045c0e7035c12703dc147059c10704dc187055c177065c1a706dc227075a2d5258fa92868516fffc5157079c1f707149c70a1c20708dc257091c21709dc2970a9c2670adc2c70bdc2d70c5c3070ddc3270cdc3470d5c3670e1c3f70f5c3b70e5c3c7109c3e70ebfff145dc415265c437101c497111c477115c467121c4c7129c4d712dc50713dc4e7151c517149c577155c567165c587171c5a7179c5f716dc5d7189c657181c647185c69718dc677199a305268fa6291c5183ebffff71a99de71a1a3171b549b71adc6f71b1c7071b9c7171c9c7371d1c7671d5c7971e9c7b71ddc7c71f5c7e7201c817209c7f720dc857219c877211c897223fff7228fa8723949e722da1968c9c907231c9b7235c917249c8f724dc947255c967261c997279c977269c9c728dc9f7281ca27291ca572a1ca67285cab729dcac72a5caa72b9cad72bda335274fac28c4519fffdcb352849f372c1cb572c9cb772c5cb872edcb672e9cb972f1cb472f9cbf72f5cc07311cc1730dcc67315cc77329ccd7321cc97331cce7349ccb7359cd0733ffff527dcd4734dcd127c5cd57361cd77365cda7371cdd736dcde7381cdf7385ce37391ce273a5ce87395ce673adcec73b9cea73b5cf173bdcf273cdcf073d5cf473d9cf773e1cfa73eda345288faa292451bfffd4a068d9cfc67f9cf973f5cfe73fdd007405d027415d037411d08741dd067425d0b7435d0e7429d0f744dd107451d117455d12745dd167461d1b7465d1c7485a37fffd4ae7469d1f67edd207475d1e7489d247495d26748dd2874add2774a5d2d74a9d2e74b1d2f74c1d3274cdd3574d9d3474ddd3874edd3f74e9d3974f1d3d74f9d41751dd40750da3852c0fab292051a750bfff52add447515d467521d4b7529d4d7525d4c7541d52753dd557539d517551d577571d59754dd5a7561d5b7575d5f7579d607585d627591d63759dd6575994adfffdd6875a5d6e75add6a75b1d7275cdd6f75c1d7175e1d6d75d1d7775d5d7975e9d7675f9d7f75f1d8175f5d8a7601d827619d83761dd84762dd887625d857631d8d7639d8f7641a3552c4fae292851d764dd91fffda397649d957651d977659d98766dd9a7665d9c767dd9d7679da17699da37695daa7689da87691dad769dda976addac76cddae76bddb176c1db476e1a4efffddb576c9db676dddba76e5dbb76f1dbd76f9dc37701dbf771ddca7705dc27719dcc7725dcd7721dcf772ddd17739dd07751dd2774ddd87755dd97771dd6775ddda7785dde776da4f52e4fc2292c51efffcfc168e9ddf7775de37781de4779ddec7799de27795de877a5deb77c1ded77bddf177c9df577d1dfa77b9df977cddf777d9df877f1dfd77fddfb77f9e007807fff3f0da50780de067811e077809e057825e0a7821e0c782de0e7835e117841e157849e16784de147861e1a7879e177865e1b7875e1f7871e207889e237885e247895e2778a1e2678ada5152b0fc4293451cfffd9b778a5a5378b1e2a78b54b678b9e3078bde3178cde3278dde3678f9e3978d5e3b78fde3878e9e3c78f5e427901e437905e447915e477919e487929e49792da547933fff79354b2793de4e66d5e507945e54794de527955e58796de567975e577969e5e7985e5c7981e5f7989e66798de647995e6779a1e6a79a5e6f79ade6e79b1e6d79d5e7279dda5252ccfb1293050379c1e74fffd4b52939a1c79cde7c79e1e7179e9e7979fde7679ede7d7a05e827a01e837a11e867a15e887a1de8b7a25e8c7a29e8e7a35e907a3de927a45e937a54a51fffde9869554ba7a51e977a65e9a7a6de967a71ea17a75e9e7a7dea07a91ea67a95ea27aa9ea87aadea77ab1eae7ab5eb17abdeb07aa5eb27ad1eb57acdeb67addeb87aedeb97af1a7452ecfc529a0520fffd4b47ae9a1b6869ebf7b09ebe7b05ebd7b01ec37b11eca7b25ec57b2decc7b35ecf7b49ed07b45ece7b4ded77b620177b51ed57b65ed6807a019805a01b8069eda807d4af68f3fff6962023807602080860188072025808a02480a2029809a02780ae02d80ba03080be02a80b203180ee03280f603380f2041810a03f8102036811204380fa0477b71a1852dcf6f28544bd12fffff8125a1d52f20467b6e045812204c812e04d812a050813e052814604e814e0558152056815e061816205b81a6062818e060819e0648196068819a06e81b1eddfffd4d168f44c181aa07181b606b81ca07381be07481de07581da07981c207d81e207a81ee08081f2085821a088821e08b822608e822a090823208d824a091823e09382520957b79a5652e0fca29a451f274c9f4fffca35284ca3628dca3928e8a4f28e0a3c2940a532954a54295ca562948a582974a5c2964a5b29b0a6a29c4a6f29b8a6d29c8a6b29c0a7629cca7429d7fff29dca5a28eca1727d49d126b0987258893d24608f323388a9221085f20e88151fc07cb1e987811d707371c486ed1b206a319f865918d060f17a85c5168057b8266097826209b7b7da5b5348fc829e85217bb99f8fffdee2825a09a827609c828609e827e0a082ae0a282aa0ac82960ae82be0b182c20b282b60b482ce0b582de0ba82da0b982e20bb82fa0bf830a0bd82f1a738311ee07b860c1fffe0c0830e0c5833e0c683420ca834a0d783460c7834e0d883520d5835a0d9836a0dc83820db838a0dd83860e4837a0e5837e0e3839a0e783aa0e883ae0f87b95a015294f4c27d849d6975ee8fffe0e983b20ef83e60f583f20f683ea0f483de0ff83ee0fd8402101840e0fe840a10484161068422107842610a842e10c843610e843e110844611e847ffff8471a5c7b8e114846611b846a1208476121848a1258492123849e12884a612684aa12c84b612b84c213284ba13184be13384d213584da14384fa13f84e61418502144851a1457b91a5a5350fc929e4522fffcfc666e1a3b6965eef7bc2142851e148852a149853614b853e14e85321518542152854e156855615e855e154856215a8566165856e164859a169858e168859def2fffcfad68fda6185b1ef366e616d85aa16e85be17185ae17485ca17385c217685e217785e617585ee17c85ea17d85fa17f8602188860e18a862e189863218e863618f86461927bc5a755354fcc29f05237bd5ef68655a77fffda40865e1908652199864def88662196866e19c867e19e86761a8866a1a0868a1a486961a186ba1a386ca1b586c61ad86c21af86d21b386e7fff69e1ef968f9efb86d9ef486de1ba86e21bb86f21bf86fa1c186f61c287021c4870e1c587221c787361d787261c6874a1d3872a1d487561d687621d9876a1dc876e1dd877e1de7bdda76534cfc729fc5355359efcfffdefd87861e087921e3879a1e2879e1e587a21ea87b21eb87a61ef87ca1f787e61f887b61ee87ee1fa87f61fc87fa20288021ff8806203881620788114d0fffdefa8819eff883220d8826208882a20b883a2108846212883e2178872214884e21d8886222888221e887e2238896224889a22788a222988aa22b88b622e88be23088ca2347c01a7a535cfcb29e05243f37fff7bf9a1e88b22357c1223888da23388c623788e623c890a24189122438916246891e24a892224b892624c893e24d8942251894e257893a256894a2548954fd1fffe25a7c05a79896625b8961f0689722678976268897a2708986269899a26b89aa26d89b226e89ca27389c627489be27989d627689de27b89ea278965627d8a0e27c8a0a27e7c09a7c5360fcf29ec5257c0df0b89fffff5375f088a022818a1a28c8a3628b8a3e28e8a422918a562978a4a2968a4e2948a6229a8a7229d8a6629e8a6e2a08a7e2a195c22a28a9257295bffff5371f057c25f078a9a2a58a9e2b18aa22b28aae2b08ad62b38ade2b48ada2b88aee2b98afe2ba8af22bd8afa2c18b025738b0a2c495da5748b0e59796525718b162c996662c67c31a98537cfce2a34534fffd4d98b1df0a8b222ca8b322cb8b362d08b562d78b662d88b5a2db8b6a2dc8b762e08b7a2e18b7e2e28b962e495de5798b8e596966259a966e5b996ea5bc977bfff536e2e68ba1f0d8b9e2e98bb22ea8bae2ed8bba2fa8bc22ef8bc62fb8bca2fc95e257d95d657a95ee57f960257c95fa5e096765a0977e5e296ee5bf9672583961659e97862fe7c55aa35378ff12a3853f3f53fff29f5f138c05f0e536a2f58bf62ff8c023028c0e3088c123058c263068c1e30b8c2a3138c3630e8c3e30c8c423118c7e3148c5a3208c8a3218c8e3248c94a7efffdf147c594bd3d3a3298c9a3278ca232a8cae32c8cbe32e8cb63158bda2d18a8e287898a23d88621f3873a1a9861215f84ea11583c20cb829a0818172037961a58196fa3317c5da7e5380fd02a00527fffd4a352994a750dd4bf50d54be53014c1531d4c253854c453914e353894e653e14f6539d4f753e54fa53f14fb53f54f553fd500541151f54054fe547151b546951dfffd50653a94c652a1485518143a50593f14f313a74e0935d4ce13134bb92c94a9127f496923548411eb47191a145f115744c910d43a10c34279079415102f961259f978e3307c61a7d5478fd22a04526fffcfb2540df197c69502541dec68cd1f1b8cce3328cde582961e588962658b962a58e96325a1968e58f96965a496aa5a296a65bd96a25a797025e497065c3970952254b3fff3e4d4c37c75f1c7c7a3357c7e3368cea33c96b65ab96b25a696ba5b196c25af97125b396d25c597225c6972a5c997325c797965d0979a5cb973a5cd97465e898123387c85a5e5414fb42978505fffcfd57c3d5216a023397c825d27c9233b973e5d48d02344974e5d597625d9975a5e997aa5e797b25ef97ae5ee97d25ed97d65f197c25f697ce5f297de5f897e5523fffcfb38d19f2267fdf257c9a34597fa34997ea34a97ee606980e607981660898325fd982660d983a60a984260f982e6119856617984e61298526169862619987261b98763477c8da815494fd32a085296a09a577ca3fff8d223518d2e34e8d3634c8d4234f986a61f9882628988a61e98a662b98b262398aa62d98ba62f98ca63398c663598c263498da63998de63898f7fff69eda628d49f298d4e3548d5a3588d6635598ea35798fe64098ee63c991263e9906642990e645991e648993664f993a6519942653994a656995e654995665c9962ac8996a35c7c9da9c5480fe62a3c5386883fff7ce14e53f5e35a7cf235b8d7a65b8d76659998a65e997e65d99826639986669999266699aa665999e66d99d266899da66c99ca67399d667999e267799edf2afffcfb053a1a5f8d7df3a8d8636499ea67c99fe36a9a0667d9a0a6839a1a68099fa6859a126879a226899a3a68b9a2a68c9a3668f9a4a6919a5e6999a6269a9a7a69d9a823657cada7f5490fd62a0c52a549bfff7cf631b8c69f3f7cfa3178db636f8cfe3698c4a3708dae36e8db23728dc63738dd63748dda3788dee37c8dde3798df637a8e0a37e8dfe3808e1a3818e41f2dfffe38f53b1f397d0a3838e3a3958e463928e5a3938e123608d0631c8bde2d28ab2288898e23e88661f4873e1aa861616084ee11683c60cc829e08281760389a8aac99a6e39d7ceda8354acfd82a1452cfffdf41542669c7d026a114da3897d123948e626a48e666a39a9a6a59a7e6a79abe6a89ab26a99aaa6b39ab66ab9aba6b09ac66b29ad26bc9ada6b79af66bf9afbfff14a150a7d15f468e5e39b8e69ee99b026c28e7e6c19b166c39b1e6ca9b126c69b226c99b326cb9b366ce9b3e6d29b466d09b5e6d3ab32acaabb6aeeab2eacd9b626d59b5239e7d1da84549cfeb2a485397d2ffff7d0da8769923a27d226d68e726db9b666e58e923a09b726e19b8a6e39b9a6e49b9e6e89ba66ea9bb66ee9bae6ef9bc26f29bc6af0abc6b13abbeb15ac53fff6a15a608e85f4a7d25f2c8e9e3a39bce6ec9bd23a59bda6f59be26f79c1a6f99bee6fa9bf67019bf27009c1e7089bfa7099c2a70b9c32b16ac4aaf2abceace9c36b379c3a3a67d35a9a5504fe92a40537fffda228ed5a1f7d3a3b88ab63a98ea27119c4a70f9c527109c4e7169c627179c827159c6a7199c7a71f9c8e71d9c6e7259c727219c8a72b9cbe72c9cb67309cc5a867d79a638eabfff8ed23b78ece3b99c9a72e9cd27329cd67369cde7339ce673a9ce273b9cf673e9cf273f9d027419d0a7439d167449d227469d1e74ac11e7529d5ab819d463b67d75a215314f7228644c07d9ffff8eedf4f9d2df5f8eea3bf8ef27509d527539d627559d6e7579d6a7599d7275e9d7e75d9d827619d8e7629d9a7649d9e765ac62b38ace6b3bad76b82ae0ffff8ef9f627d85f608ef67689da63c19daa3c09dae76c9dbe7759dee76d9dea7799de27709dfa77c9dde7849e027769df677f9e0eb3aad72b62acf2b17abd2acfc08ab849e063c27ea1a9954a0fe72a4453d54abfff7d8e3c38f123c58f1e3c98f1a3cc8f227869e227829e1e78b9e367859e3a7899e2a78c9e3e7909e6a7919e527959e4a79bc09e79e9e7e79cabd679dc087fff54ba3668f29f648eba3da8f3a3cf8f2e3cd9e8e7a29e827a49e9a7a19e9e7a59ea27ab9eaa7ac9ea67ad9eba7b19f0e7b69efead0ab47050c11b048c137023c132b5f9ec23d97d95a9d550cfe82a5453cfffda657da950d7da23db8f567c49f027c19f0a7c68f723dd9f1e7c89f267c59f2e7cd9f2a7cc9f3ab87ad7ab85c0a2b3eae9b06bc1c6c3aad8ec3bc1b706cc2d553f7dbbfff8f61f6967f23de9f3e3e29f427d29f463e19f4e7d49f5a7d89f567db9f5e7dcab4e7e49f66b1dad0aaf8ad86b60ae32ba8c1cb090c24f06ec127024c246b889f6a3df7e0da665420fb62980507fffe3e37cc23e49f9e7de8f827e59f9a7e99faa7ed9fa27ec9fbe7eb9fc27f39fd67f29fba7f49fc67f79fda7f99fe27fd9fea7fea00e7fc9fee7ffa026800a007fff8fa23e9a0423fda011f2ea02a80ba03680ca03a811a03e812a04e816a052815a0227e39ece7999dd274f9caa7059b826bb9a5a6719932627980a5dd96e2593c24aba7a06a4017d99a9b5500fea2a5853e7ccbfff54b5f6c7daca973f6a38a8ebdf31a05e818a06e81da06681ea07281fa08e820a092821a08a826a096828c1d6829a0b7096c26a830a0cb0b8c36b0b6c2dffff3f6df8453b4a167e15f507db64028ffa831a0be82ea0ce835a0da837a0ee834a0e2839a0fa83da0f283aa0fe840ab4aaf6a1070dbc37b0b9c25306fc12b025c2f2bb1a10a4007f31a9e5508fec2a4c53a7e0bfffa10e3ffa116847a126846a11284aa12e403a136852a152853a122855acf6856a15eb67a166b86aeb6bcbc2feba9af3b0dcc2eebaac3830ffc387100c40bfff8f964087dbe858a16a85ba17a85da182866a17285fa186863a1a2b3fa192867a196af7ab5a862ae26b19aeaec3ead92bacc493105c3770bdc25f073c13b029c392bcda1aa4047e19aa15514fef2a60541fffd50c8f41a677dc646ca1a686ba1b686fa1b286e901646da1ca870af32879af4ab1aaebabcfa1cebf0af42bd1c0aebd3c263106c41ebf4c40714cc4a3125c499fa7fffd50b69063e7901e409a1ea424a1e287ba1f287da1fa880a1feb41ac72881ab52afcae2eb40aec2c3daf57127ad9abf1c4a7103c37f0bac257070c12f026c4aac3fa20a40a7ea5a8954a4fdc2a2052f69affff902e8837eaa8847e1e410908a42aa24288891c2885a21a887a22688aa23288ba236ad7abe688ead16bd6afd6bafafcabf7afdac3cafcec62b102c60b10640e6a2bfff7e21f73903240691c6423a23e891a24a893a272897a25689da282894a27a7dfabeec5fab62b43ad1ec43aed6bf8af52bb2ae2ab65ad1ab1bac06adcc4b2c61a27e4277eb5a68543cfb5297c5067bae3ab6a81fcda26240ffffe3eaa28a8a1a28e8a4a29a8a8a29e8aaac9a8a9a2ae8adabf6b21ac828a5ac7ac20afeac1eb076c1cb06ec1ab066c18b05ec16b057fff7eb2426690a449a2b28aea2bdee6a30e425a2c28c4a2ca8b1a2ce8b4ac8a8b7a30aad9abfac63ad22b4bb192c44aed2bf9af5ebb6ae36b68ad2ab23ac02adbc526c21a3a64477eada9f5510fed2a5053b7e24f958fae8c5fffe8c68f9a3ed8fba8c9a31e8cb8fb28b5a33a8c8ae56b25a32ab92ae46b90ae3e8cfaff2c46b19ac65b10ac67b22ac89b1a2c69b21ac85b2124297f38fb8fffe42b912e8cc91ba42da3428cda3468d2a34e8d5a35a8d4ac7eb44ae3aad5abeaccfaecebd8b1b2c45b07ebfdaf66bb7ae5ab69ad32b27ac0aaddc52ec88a36e3f27e2da4353acf9728f84e5fffd4ca8e2e3b08f4df2f53263ef8e163f0904a3f490a23d4904e416904642c90ba430903642f90c6435912244a913244d913a46f9142451914a44f91ca47391d154991de4767e3bfff5292478915643290523f58f463ac8e1e3628cf63188bce2ce8aa6284897e23a88561f0872e1a6860615c84de11283b60c8828e07e8166034c4aec6ba3624757dc9a235320f7628604c46a89f8d91e7fff7dc247aa36a8dca35e8e8a39e8ea91f2c87b1aac8bb232cceb236c47b23acd2b746cd6b752cd1c412dd2c38b12ec52b14fc53714ec543151c54ffff7f424539151f76680247da3ae8ecad268eda3bab6aaee2b93a4c6bfbac92affab6abdaaf6ecd5b122c8fb1b7194b08f155c4c310bc39b0c1c273077c14b02dc6e2dd6a43247e7e31aa65518ff02a6854268a15118fc7fffa3c2437a4364b6a3be8f2a43e911a43a910a44ab71adc2b6fadbab6dadb2b6baffac22b34ecd9b242c92b482cd0b352d1db35ed1bb46ad19b46243491effff53c1a45a3668f3a456913a55a47fa452d1fa46add3b75edadb622d63b4fad1eb3d2cd8b2aac93b1bac49b092bffaf72bbaae52b72ad36b28ac0eadec6e6e41a4d64b77eb9a6e5438fb7298c50afffdfcf92028b8920e8f1915e48192e291ca3d2ae1a45eadfaf7abbbaf82bb9af76c01b002cb8b2dec91b2d6cb4b2cecb2b2c6cb0b2becaeb2b6cacb2aed1cb2a6484fffdfb091624bb92f6916a37e43ba462919a4cab06a716b2bb756b75ae6ab50aef2d22b00acdbaf7ec97b1cac4db0a2c03af96bbfae5eb76ad46b2cac1eae2c65acb6a4ce4b97f49a8854c4fdd2a1052bfffe936a4e64bca4d2937a55ecbca562d21b3724baa4eace1b58ad64b59ad67b596d68b5a6d6eb5c2d6fc5ead6dc5e2d6ac5db175c5d3173c5cb171c5c316fc5bbfff92fa4bfa3e293ca56a9c8adceb98ad3a9a0a4e2b9baef6c6fb76ac04aca6b04af86d23b12acdab2e6c94c663193b097156c4c7109c39f0c2c277078c14f02ec5eed6ca5664c07ec9aa55528ff42a6c5433ee7fff90ce4157de243890da439a2f68e6a5ee8b6af8a93ba4fa95ba68a93faf92c07b1c6c09b1cf10cc656c75c66ac74c65f199c6eb1bbc70b22ac7171bcc6f8ff37f47fff916a4c2906648294968dd9ebe940a476960a68695ea5f6cdea68ed89b49acf5b4fedaeb492ddbc67719bc5df152c4b7108c38f0bec267074c13f02ac6f6e42a71e4c47ebda6d5448fbb2988509fffd52f54c0fd97711f8a7e4241790ea7b29ede7b9b01a7b59ed27ba9efabc0b09ac0ab0a6c27b0b31a0c712c2ec79f19cc7971bfc78f1e2c7871e0c77f1dec775547fffcfbc7d314cb7e464867dd2504a2e68f5a576cf7a47a9a4a5fed41a726d2bb62edb0b7df228b766dfac7031a3c5fb159c4d310fc3ab0c5c28307bc15b031c7b6e66a7ba5057f4da8f54ccfe02a1c52efffdf8f8fce41e8fd9f92906e41a907641890f241f916e4599172485918245f921e488931a45693064c8931648a930e4e4931e4e293864e0937e4de93764c9936df7993724e5fffe4ca7d4648b917643d90723f78f4a3ad8e223638cfa3198bd22cf8aaa285898223b885a1f187321a7860a15d84e211383ba0c9829207f816a035c8a6e69a69e4e87e4da4453d0f9b29084e9fffe95ca585f52a6069a5b3cecf6a6a2cddb3e6cfaa69acfbb3e2cfdb3f2d06b40ecffc8b2d00b4071eac67ecfec89f22dc8af1e4c94b230c94324fc93b24dc931f53fffe8faa72a97ea4f69ecb256c4bb37e942b2eac70b412d71b762d25b4f6d87b7e2dacb90322eb7db1ebc7071a1c5f3157c4cb10dc3a30c3c27b079c15302fc96ae65a6b25267f55a8c54d4fe52a30533fffcf4f90fa463917a4619196464919a462923648e92a64a8929e4a692964a4928e4a292864a0927e49e927649c926e49a9266498925e4969256494924e4929244fee939e4e393a64ccfffe489919e44190863f98f5e3b28e363688d0e31e8be62d48abe28a8996240886e1f687461ac861e16284f611883ce0ce82a6084817e03ac71ae1ba7aa4ac7d59a0252a4f5027dc49e6a9ffff55329417e5a8f67dd68f992aa943b0bec53a512c51b0aec2ab13adbfb132dbdb6f2dbbb6eadb9b6e2db7b6dadb5b6d2db3b6cadb1b912dafb876e8bba2bfff54c9f777e524f1a516980a6a9993a61a9a9b99ee45b882dfbb77adc0b632d6bb50ad27b41ece2b2f6c98b1dac50b0c2c0baf9abc1ae72b77ad4ab2dac22ae3c8cee8ca7425287f51aaa5538ff82a7c546a1dffff6a38fe1a3868ba939a900a37a8fca3de925a3fe8fea3ee903a42e91fa486922a6ae91ba57e9ada6ba9afa72e9b0a6c69eda7be9f4a976a34a7d69eba967fff3f7a502a8d9a8ba7c69cca6d6982a596946a4928fda38a8bca26e876a14682ca01e7e29ef67989dce74e9ca67049b7e6ba9a56670992e62698065dc96de592c946ddca96e5277f65aae5534ff52a7054afffd5145455fb57ece4427ec684e941e904a306947b1e2923a52294db13ec05b1e6c7ac722ce0c9ff27ec7a6ce4c8c7255c9e7278c9df276c9d7274c9cf272c9c55487d53fff7e554cf94a69847df6468a4829b4a59ed43a7c29ceb7f2e1fa8e2d8db5cae46c94f22fb9af1e6c71f1a2c5f7158c4cf10ec3a70c4c27f07ac157030c9eee8ea97a5067ed1a695440fbd299050b7e67fff93a9a4992ae9b3b502d44b40ad46b526d2993aed45b51ed4ab546d50b536d4bc8d3236ca07254c9f6d48ca83259ca7b29dc9eb29bca6b299ca63297ca59fb76a42440fffe52a92ba9b6b26ac55b426d28b2fed73b77edc2b7fae23b9aad8fb92327cc95f232ba3f1e8c70f19ec5e7154c4bf10ac3970c0c26f076c14702cca72d53a8e64ef7e5da4653a4f9628f44e4691ffff7e615167b1e48ca302490a41a927a4a2907b4aa92ba49ad2cb4bece3b4c6d33c84b1ecc84320fc83b20dc83320bc82b209c823207c81b205c813203c809f3554d3fff69224f294b1fd7a6e297ca58a9c6a42ad76a8d69f2b7fee1cb926d90ca7f280c95b235b9b71efc72b1a5c60315bc4db111c3b30c7c28b07dc163033c852e90a96a5007ed9a6c544cfba2984508fffe9f3a8eaa3fa8ded75b4bad78b4cad8eb646d94a8eed8ab64ed92b656d96c8ded98c963211ca872a2ca0f2a3cb1725bcb0f2c2cb072c0caff2becaf72bccaeffffa5a6a5ca736983a7dac96b396d05b65ed4fb2eed74b6fadfdb782e21b91ee91ca93282c977238c84f1eec7271a4c5ff15ac4d7110c3af0c6c28707cc15f032cb12e6ca8f252b7f59aa4552cff22a64540fffdf5592c2d4e7d5ed9ab776de3b532d99b90ee4a92bee52b932e4bb936e4eca972a7cb1b2c8cb27337cb1f335cb33333cccb331ccc332fccbb32dccb332bcca9f9d7f62501b15252dfffec9bb5e6d9bb42ad54b302de2b70edf9b93ee1eb9a32caca9b284c97f23ac8571f0c72f1a6c60715cc4df112c3b70c8c28f07ec167034ccd2e8da7e24ad7d61a0352a8f5127e049f7d67fff5331f1091a646b3dc28e5a52a985a52e987b276988b266c9eb27f318c8e72a8cb2f2cdcc4f312cc47310cc3f30ecc3730ccc2f30acc27308cc1f306cc14ffc7f7e50953bbfff94ba98a7c46929a8f6963a73ee00b952a62ccdae24b9bb2d1cab3287c97323dc8631f3c73b1a9c61315fc4eb115c3c30cbc29b081c173037cc52e93a7e64cd7de9a245334f74286c4c2fffdf9a7e6e96493b2968555696aa59ace9b55ece7a5b6d9eb676d2db796de4b88ade8b8aee2ab896e28b89ee26bae6eb8badeeb6bad6eb4baceeb2bac6eb0babffff54f9fb9a6ca503a7de9d1a97deeca626e94b9c2e51b8a6e01b79adc1b672d77b54ad30b422ce6b2fac9cb1dec52b0b6c08af8ebbeae66b74ad3eb2aac16ae0cce2ebaa8fa52f7f75aa8553cff62a745446a35f9e7f83fff92c696ca4be4eda5ca949a5ba96fb30acc1c98acc3b3132cec97b315cc5b35ecd7735ccd6f35acd67358cd5f356cd57354cd4f352cd47350cd3df34fffda6a7eea4b2942296ba6de9d3a532a61a7eee03ba4aebccce731ab9bf2d0caaf286c98723cc85f1f2c7371a8c60f15ec4e7114c3bf0cac297080c16f036cd7ee2ca9025307f69a9254d8fe22a245307f6ffff932ede194c6e05b79ee04b80ae09b822e0bb81ee0dcceb362b82b3accc5f33bccf33a8ce9f3a6ce973a4ce8f3a2ce873a0ce7f39ece7739cce6f39ace65fb8fffe4eeb42e50ab556de9b5ead9fb81adc4b94ee95b8cb363ccfb319b9c72cfcaa7285c98323bc85b1f1c7331a7c60b15dc4e3113c3bb0c9c29307fc16b035ceaaebba9825367f71a9654dcfe42a2c5328ff3fff8fea43f8fe24ce910e4b393424d393c24cf94624f393d250b943250f943650e94425359562513955a5559552553954a551954254f953a54d953254b952bfff94ca51193da4d192d248f91aa44490823fb8f5a3b18e323678d0a31d8be22d38aba289899223f886a1f587421ab861a16184f211783ca0cd82a2083817a039ccfee72a9965577dedaa95540ff72a785457ccffff54e64d294ea94ea6ee92ca6f69d4a756d0db432d0ecbdb2f5cbd32f3cbcb2f1cbc32efcbbb2edcbb32ebcbab2e9cba32e7cb9b2e5cb932e3cb8b2e1cb83fff54edfbb94d2514a6e6950b8b69d2a5d6a41a7fb3adba5b360ccf731bb9e72d7caab28dc9a3243c87b1f9c7531afc62b165c50311bc3db0d1c2b3087c18b03dcbf2ec3a99255d7cd9aab5548ff92a80547a546973689bfffa5da97a935298ca6f2902a4069d7a5c29d8a76e9daa766a22a8869d6a87ea1ea876a1ca86ea1aa866a18a85ea16a856a14a84ea12a846a10a83ffff94cea63a90da25a7fe9dea6ea98da5c694fa4aa905a3828bba25a871a132827a00a7dd9ee27939dba7499c926ff9b6a6b59a4266b991a62197f25d796ca58dcea6e97a88255b7ef1aad5550ffb2a88549fffe445664a98ba5529557b9e98fa63ad56b5f2d7bb83ae2eb832e30b8c6e55b962ec0b942e9eb95aebebb82edfbb7aeddbb72edbbb6aed9bb62ed7bb5aed5bb529dc6a4dfdea7f6512a892a42a99bfffbaf6e98b9cee57b8bee10b7aedc6b686d7eb566d34b43ece8b316ca0b1eec56b0c6c0caf9ebc2ae76b78ad4eb2eac26ae4cd92ee1a6424467ba999450ecee22624430a64a993fffe53ba7029bfa6529c3a786996a77e9c4a6faa01a7eaa00a80ea04a7f2a45a912a6aa99ea8baa2aa89aa22a87aa1aa85aa12a83aa0aa81aa02a7fa9fbfff94e6a68a91ea27a80a9dda706991a5d2952a4b6908a38e8bea266874a13e82aa0167e09eee7969dc674c9c9e7029b766b89a4e66e992662497fe5da96d6590cd02ee2aa4655e7efdaac554cffa2a84548945553db9d6e76fffee74b9dee33cc86e78b9fee7ab9eee7ccd973aecd1b3b5cd873afd063417d05b415d053413d04b411d04340fd03b40dd03340bd02b409d023fff54ea517b68eceab722dedb84ae35bafee99b9733b0bb8f366cd0731ccbdf2d2cab7288c98f23ec8671f4c73f1aac617160c4ef116c3c70ccc29f082c177038d072e7daa365597e81ab355690012a8c54fa656979fffe977a66e99aa666998a65e9e0a78a9e3a7929e6a9b2a48aa32ab6a81aa8faaceab2aac6ab0aabeaaeaab6aacaaaeaaaaaa6aa8aa9eaa6aa96aa4aa8ffffaa4aa6da92aa23a8269e7a70a99ca5e2953a4ba909a3928bfa26a875a14282ba01a7e19ef27979dca74d9ca27039b7a6b99a5266f992a62598025db96da591d07ae37aad255f7f8dab255650002a9c54e7df3fff5545f5a946a537a7a2a69cdaea6ba67eda2b6833facfe73f8cfdf3f6ceaf3f4cfcf3f2cfc73f0cfbf3eecfb73eccfaf3eacfa73e8cf9f3e6cf973e4cf8ffff7f8651953bdf5b94e2a8eba6a99dd066a4ea9bf3b2bb07368cd0f31ecbe72d4cabf28ac997240c86f1f6c7471acc61f162c4f7118c3cf0cec2a7084c17f03acfd6ee4aad655a7dfdab655750042aa05522877fff9359f7ea8964daa4c2a26ce42a2ab5f738db71738bce2b389ce23387ce1b385ce13383ce0b381ce0337fcdfb37dcdf337bcdeb379cde3377cddb375cdd0aab94faa6e7e87fff9582a93ba76a49d06f3fdaae33b3bb0b369cd1331fcbeb2d5cac328bc99b241c8731f7c74b1adc623163c4fb119c3d30cfc2ab085c18303bce3aee7a8a24d57e01a275338f7528704c3fffe53cb96ae9cba6ee9fba82ea6d076ea1d08b421ba8b41fd1a3467d19b465d06b463d18b461d18345fd17b45dd17345bd16b459d163457d15b455d153453d14bfff94fedc7b83edeab966e7ebb12e34d0833fbbb973b1ce33367cd0b31dcbe32d3cabb289c99323fc86b1f5c7431abc61b161c4f3117c3cb0cdc2a3083c17b039d1a6ea3aaea5617f01aaf5558ffd2a9054ba8a7fff945aa30a8aea2e9476a2cba06decba92ec6bba2f10bc3ef0ebc36f0cbc2ef0abc26f08bc1ef06bc16f04bc0ef02bc06f00bbfeefebbf6efcbbeeefabbe6ab79503fffa92e4d7a81ea32aa56ee9bb1eea7ba0ae5db8e2e13b7badc9b692d7fb56ad35b442cebb31aca1b1f2c57b0cac0dafa2bc3ae7ab79ad52b2fac2aae5d1aaf11a9c251c7ef5a70545cfbe299450c6937fff93624f5a8be4f8a8b6ec9bbc2e36bbbaeedbbb2eebbbaaf16bdf2f7bbb9af79bde2f77bddaf75bdd2f73bdcaf71bdc2f6fbdbaf6dbdb2f6bbdaaf69bda255c94f5a6ffffe4d9aa42a72bc4aef3bb22ea9ba12e5fb8eae15b7c2dcbb69ad81b572d37b44acedb322ca3b1fac59b0d2c0fafaabc5ae82b7bad5ab31ac32ae7d192f7aa91a4f77e71a4a53c4f9828fc4e6fffe4fa7f8aa0ba796541a836a05cffee11d0933fcd1af48ed1b348cd22f48ad227488d21f486d217484d20f482d207480d1ff47ed1f747cd1ef47ad1e7478d1dffff7efaa7193e6a9692d69e9d1baa4cd09f402bdf73b8ce4f36ecd27324cbff2dacacb290c9af246c8871fcc75f1b2c637168c50f11ec3e70d4c2bf08ac197040d236f13aae65637f99ab15560fff2a9854da94ea73fffea74a9daf157f0aeccbceaea5bbc6f37bcdaf35bb16f33bccaf31bcc2f2fbcbaf2dbcb2f2bbcaaf29bca2f27bc9af25bc92f23bc8af21bc82f1fbc7aabcfffdfc1a93ef7ea832a75bc52eefbb2aeaaba02e5bb8eee16b7c6dccb69ed82b562d38b44eceeb326ca4b1fec5ab0d6c10afaebc6ae86b7cad5eb32ac36ae8d23ef34aa525447f9da9554f0fe32a285317f9251b950aa0effff44ca67aa50d126e60d11f446d117444d10f442d107440d0ff43ed0f743cd0ef43ad0e7438d0df436d0d7434d0cf432d0c7430d0bf42ed0b7fff7f1a51f93eea97a82b490d1b6a4dd08f3febce33b4ce3f36acd17320cbef2d6cac728cc99f242c8771f8c74f1aec627164c4ff11ac3d70d0c2af086c18703cd122f81aafa5647f95ab555710032aa8551fffdfc4947aa51a9e32b5b576a7bd24f492d2474b5d25b4b3d2cb4b1d2c34afd2bb4add2b34abd2ab4a9d2a34a7d29b4a5d2934a3d28b4a1d28349fd27b49dd271feb959ffffa956a98ab03494d1bf44ad097400bdff3b6ce4736ccd1f322cbf72d8cacf28ec9a7244c87f1fac7571b0c62f166c50711cc3df0d2c2b7088c18f03ed2deecea9e65207f15a715460fbf299850d7e8bfff93f2a58a9533ddba173dbcf6b3d9cf633d7cf5b3d5cf533d3cf4b3d1cf433cfcf3b3cdcf333cbcf2b3c9cf233c7cf1b3c5cf133c3cf0b3c1cf033bfcef9fe89596a9dfffeabdd2db495d1c344bd09b401bb2f3b7ce4b36dcd23323cbfb2d9cad328fc9ab245c8831fbc75b1b1c633167c50b11dc3e30d3c2bb089c19303fcf72f82a95e4fe7e95a4c53ccf9a29044e8fffe5457f21a94bb3ef18a822f39bcf6f5ebd76f5cbd6ef5abd66f58bd5ef56bd56f54bd4ef52bd46f50bd3ef4ebd36f4cbd2ef4abd26f48bd1ef46bd16f44bd0ffff6a5e5217e8ef83aa66f3fbc6aef5bb42eabba1ae61b8f2e17b7cadcdb6a2d83b57ad39b452cefb32aca5b202c5bb0dac11afb2bc7ae8ab7dad62b33ac3aae9d2e2f60aafe5667f0dab4556d0022aa4550fffe523948af5fbbd2f87a9def80be12fcdbf32fcbbf2afc9bf22fc7bf1afc5bf12fc3bf0afc1bf02fbfbefafbdbef2fbbbeeafb9bee2fb7bedafb5bed2fb3beca568aa6bfff93fef88bd8af3bbc66ef7bb4aeadba22e63b8fae19b7d2dcfb6aad85b582d3bb45acf1b332ca7b20ac5db0e2c13afbabc9ae92b7fad6ab35ac42aebd1c6fcea9ea5247f1da725464fc0299c50ebd8ffffbd92f89bf3f4bbd2eb4b9d40b501d4034ffd2d34fdd3f34fbd3eb4f9d3e34f7d3db4f5d3d34f3d3cb4f1d3c34efd3bb4edd3b34ebd3ab4e9d3a34e7d39bfffbc72f3ebd9af8bd2f3497d1cb44dd0a3403cf7b3b9ce5336fcd2b325cc032dbcadb291c9b3247c88b1fdc7631b3c63b169c51311fc3eb0d5c2c308bc19b041d416fd1ab0a5697fb1ab755790052ab0553951aa33fffea9bd3874e0d37f4ded3774dcd36f4dad3674d8d35f4d6d3574d4d34f4d2d3474d0d33f4ced3374ccd32f4cad3274c8d31f4c6d3174c4d30f4c2d307fff951ea9ed41aa31d2f7498d1cf44ed0a7404cf7f3bace57370cd2f326cc072dccadf292c9b7248c88f1fec7671b4c63f16ac517120c3ef0d6c2c708cc19f042d38afd2ab0e56a7f25ab8557d0062ab4554aa7efd5aa82ff8bfdeff6fffef85bfceff2bfc6ff0bfbefeebfb6fecbfaefeabfa6fe8bf9efe6bf96fe4bf8efe2bf86fe0bf7efdebf76fdcbf6efdabf66fd8bf5eac1fffefd0a94af86bd86f3cbc5eef2bb36ea8ba0ee5eb8e6e14b7bedcab696d80b56ed36b446cecb31eca2b1f6c58b0cec0eafa6bc4ae7eb7aad56b30ac2eae6d412ff5aa725437fa9a9154e0fdf2a1852dfffdfca7fb9fed8046010803dfe9803600c802e00a7fbe008801e0068016004800e00280060007ffdffe7ff5ffc7fedffa7fe5ff87fddff67fd5ff47fcdff27fc7fff7fc1fcb7e7df817d71f377c49eed7b21ea379f9e5978d1e0f77a9dc57681d7b7559d317431ce77309c9d71e1c5370b9c096f91bbf6e69b756d41b2b6c19ae1d3faff4aaee5628025ab0555cffe2a9454c7e9af41fffefaebeb6facbeaefaabea6fa8be9efa6be96fa4be8efa2be86fa0be7ef9ebe76f9cbe6ef9abe66f98be5ef96be56f94be4ef92be46f90be3ef8ebe3600ebfe6fd3fffef8abd96f40bc6eef6bb46eacba1ee62b8f6e18b7cedceb6a6d84b57ed3ab456cf0b32eca6b206c5cb0dec12afb6bc8ae8eb7ead66b34ac3eaead40efafa95a4fd7e91a4b53c8f9929004e7fffea7caa8752cd4af52ad4a7528d49f526d497524d48f522d487520d47f51ed47751cd46f51ad467518d45f516d457514d44f512d447510d43f50ed43750cd42ffffaa8aa7dd4234e3d2fb499d1d344fd0ab405cf833bbce5b371cd33327cc0b2ddcae3293c9bb249c8931ffc76b1b5c64316bc51b121c3f30d7c2cb08dc1a3043d4b6fd4ab1656c804daba55850082abc5569527fffd54b507d54354fd53b54dd53354bd52b549d523547d51b545d513543d50b541d50353fd4fb53dd4f353bd4eb539d4e3537d4db535d4d3533d4cb531d4c3fff952352ed4274e4d2ff49ad1d7450d0af406cf873bcce5f372cd37328cc0f2decae7294c9bf24ac897200c76f1b6c64716cc51f122c3f70d8c2cf08ec1a7044d546fb0ab1256b8049ab955810072ab8555fffeffac07b01dc07301bc06b019c063017c05b015c053013c04b011c04300fc03b00dc03300bc02b009c023007c01b005c013003c00b001c002fffbffaffdbff3fffbfeefd6bec6f8cbd9ef42bc76ef8bb4eeaeba26e64b8fee1ab7d6dd0b6aed86b586d3cb45ecf2b336ca8b20ec5eb0e6c14afbebcaae96b80ad6eb36ac46aecd54f01fab1a56d8051abb55890092ac0557ffff578d5df576d5d7574d5cf572d5c7570d5bf56ed5b756cd5af56ad5a7568d59f566d597564d58f562d587560d57f55ed57755cd56f55ad567558d55f556d557fffd55352fd42b4e5d30349bd1db451d0b3407cf8b3bdce63373cd3b329cc132dfcaeb295c9c324bc89b201c7731b7c64b16dc523123c3fb0d9c2d308fc1ab045d5e7020ab1e56e8055abc558d00a2ac4558
open Friedland.Binary.PivotSteps
def mask : ℕ := eval% (geometric 13690 14028)
set_option maxHeartbeats 0 in
theorem maskEq : geometric 13690 14028 = mask := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0n109 := eval% (catRows 13690 (row 10 37 37 P) 109 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0n109eq : catRows 13690 (row 10 37 37 P) 109 0 = block0n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block109n110 := eval% (catRows 13690 (row 10 37 37 P) 110 109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block109n110eq : catRows 13690 (row 10 37 37 P) 110 109 = block109n110 := by decide +kernel
def block0n219 := block0n109 + (block109n110 <<< 1492210)
theorem block0n219eq : catRows 13690 (row 10 37 37 P) 219 0 = block0n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 0 block0n109 block109n110 block0n109eq block109n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block219n109 := eval% (catRows 13690 (row 10 37 37 P) 109 219)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block219n109eq : catRows 13690 (row 10 37 37 P) 109 219 = block219n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block328n110 := eval% (catRows 13690 (row 10 37 37 P) 110 328)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block328n110eq : catRows 13690 (row 10 37 37 P) 110 328 = block328n110 := by decide +kernel
def block219n219 := block219n109 + (block328n110 <<< 1492210)
theorem block219n219eq : catRows 13690 (row 10 37 37 P) 219 219 = block219n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 219 block219n109 block328n110 block219n109eq block328n110eq
def block0n438 := block0n219 + (block219n219 <<< 2998110)
theorem block0n438eq : catRows 13690 (row 10 37 37 P) 438 0 = block0n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 0 block0n219 block219n219 block0n219eq block219n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block438n109 := eval% (catRows 13690 (row 10 37 37 P) 109 438)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block438n109eq : catRows 13690 (row 10 37 37 P) 109 438 = block438n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block547n110 := eval% (catRows 13690 (row 10 37 37 P) 110 547)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block547n110eq : catRows 13690 (row 10 37 37 P) 110 547 = block547n110 := by decide +kernel
def block438n219 := block438n109 + (block547n110 <<< 1492210)
theorem block438n219eq : catRows 13690 (row 10 37 37 P) 219 438 = block438n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 438 block438n109 block547n110 block438n109eq block547n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block657n109 := eval% (catRows 13690 (row 10 37 37 P) 109 657)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block657n109eq : catRows 13690 (row 10 37 37 P) 109 657 = block657n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block766n110 := eval% (catRows 13690 (row 10 37 37 P) 110 766)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block766n110eq : catRows 13690 (row 10 37 37 P) 110 766 = block766n110 := by decide +kernel
def block657n219 := block657n109 + (block766n110 <<< 1492210)
theorem block657n219eq : catRows 13690 (row 10 37 37 P) 219 657 = block657n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 657 block657n109 block766n110 block657n109eq block766n110eq
def block438n438 := block438n219 + (block657n219 <<< 2998110)
theorem block438n438eq : catRows 13690 (row 10 37 37 P) 438 438 = block438n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 438 block438n219 block657n219 block438n219eq block657n219eq
def block0n876 := block0n438 + (block438n438 <<< 5996220)
theorem block0n876eq : catRows 13690 (row 10 37 37 P) 876 0 = block0n876 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 438 0 block0n438 block438n438 block0n438eq block438n438eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block876n109 := eval% (catRows 13690 (row 10 37 37 P) 109 876)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block876n109eq : catRows 13690 (row 10 37 37 P) 109 876 = block876n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block985n110 := eval% (catRows 13690 (row 10 37 37 P) 110 985)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block985n110eq : catRows 13690 (row 10 37 37 P) 110 985 = block985n110 := by decide +kernel
def block876n219 := block876n109 + (block985n110 <<< 1492210)
theorem block876n219eq : catRows 13690 (row 10 37 37 P) 219 876 = block876n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 876 block876n109 block985n110 block876n109eq block985n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1095n109 := eval% (catRows 13690 (row 10 37 37 P) 109 1095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1095n109eq : catRows 13690 (row 10 37 37 P) 109 1095 = block1095n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1204n110 := eval% (catRows 13690 (row 10 37 37 P) 110 1204)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1204n110eq : catRows 13690 (row 10 37 37 P) 110 1204 = block1204n110 := by decide +kernel
def block1095n219 := block1095n109 + (block1204n110 <<< 1492210)
theorem block1095n219eq : catRows 13690 (row 10 37 37 P) 219 1095 = block1095n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 1095 block1095n109 block1204n110 block1095n109eq block1204n110eq
def block876n438 := block876n219 + (block1095n219 <<< 2998110)
theorem block876n438eq : catRows 13690 (row 10 37 37 P) 438 876 = block876n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 876 block876n219 block1095n219 block876n219eq block1095n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1314n109 := eval% (catRows 13690 (row 10 37 37 P) 109 1314)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1314n109eq : catRows 13690 (row 10 37 37 P) 109 1314 = block1314n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1423n110 := eval% (catRows 13690 (row 10 37 37 P) 110 1423)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1423n110eq : catRows 13690 (row 10 37 37 P) 110 1423 = block1423n110 := by decide +kernel
def block1314n219 := block1314n109 + (block1423n110 <<< 1492210)
theorem block1314n219eq : catRows 13690 (row 10 37 37 P) 219 1314 = block1314n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 1314 block1314n109 block1423n110 block1314n109eq block1423n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1533n110 := eval% (catRows 13690 (row 10 37 37 P) 110 1533)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1533n110eq : catRows 13690 (row 10 37 37 P) 110 1533 = block1533n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1643n110 := eval% (catRows 13690 (row 10 37 37 P) 110 1643)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1643n110eq : catRows 13690 (row 10 37 37 P) 110 1643 = block1643n110 := by decide +kernel
def block1533n220 := block1533n110 + (block1643n110 <<< 1505900)
theorem block1533n220eq : catRows 13690 (row 10 37 37 P) 220 1533 = block1533n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 1533 block1533n110 block1643n110 block1533n110eq block1643n110eq
def block1314n439 := block1314n219 + (block1533n220 <<< 2998110)
theorem block1314n439eq : catRows 13690 (row 10 37 37 P) 439 1314 = block1314n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 1314 block1314n219 block1533n220 block1314n219eq block1533n220eq
def block876n877 := block876n438 + (block1314n439 <<< 5996220)
theorem block876n877eq : catRows 13690 (row 10 37 37 P) 877 876 = block876n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 876 block876n438 block1314n439 block876n438eq block1314n439eq
def block0n1753 := block0n876 + (block876n877 <<< 11992440)
theorem block0n1753eq : catRows 13690 (row 10 37 37 P) 1753 0 = block0n1753 :=
  PivotSteps.join 13690 (row 10 37 37 P) 876 877 0 block0n876 block876n877 block0n876eq block876n877eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1753n109 := eval% (catRows 13690 (row 10 37 37 P) 109 1753)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1753n109eq : catRows 13690 (row 10 37 37 P) 109 1753 = block1753n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1862n110 := eval% (catRows 13690 (row 10 37 37 P) 110 1862)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1862n110eq : catRows 13690 (row 10 37 37 P) 110 1862 = block1862n110 := by decide +kernel
def block1753n219 := block1753n109 + (block1862n110 <<< 1492210)
theorem block1753n219eq : catRows 13690 (row 10 37 37 P) 219 1753 = block1753n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 1753 block1753n109 block1862n110 block1753n109eq block1862n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1972n109 := eval% (catRows 13690 (row 10 37 37 P) 109 1972)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1972n109eq : catRows 13690 (row 10 37 37 P) 109 1972 = block1972n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2081n110 := eval% (catRows 13690 (row 10 37 37 P) 110 2081)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2081n110eq : catRows 13690 (row 10 37 37 P) 110 2081 = block2081n110 := by decide +kernel
def block1972n219 := block1972n109 + (block2081n110 <<< 1492210)
theorem block1972n219eq : catRows 13690 (row 10 37 37 P) 219 1972 = block1972n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 1972 block1972n109 block2081n110 block1972n109eq block2081n110eq
def block1753n438 := block1753n219 + (block1972n219 <<< 2998110)
theorem block1753n438eq : catRows 13690 (row 10 37 37 P) 438 1753 = block1753n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 1753 block1753n219 block1972n219 block1753n219eq block1972n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2191n109 := eval% (catRows 13690 (row 10 37 37 P) 109 2191)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2191n109eq : catRows 13690 (row 10 37 37 P) 109 2191 = block2191n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2300n110 := eval% (catRows 13690 (row 10 37 37 P) 110 2300)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2300n110eq : catRows 13690 (row 10 37 37 P) 110 2300 = block2300n110 := by decide +kernel
def block2191n219 := block2191n109 + (block2300n110 <<< 1492210)
theorem block2191n219eq : catRows 13690 (row 10 37 37 P) 219 2191 = block2191n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 2191 block2191n109 block2300n110 block2191n109eq block2300n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2410n110 := eval% (catRows 13690 (row 10 37 37 P) 110 2410)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2410n110eq : catRows 13690 (row 10 37 37 P) 110 2410 = block2410n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2520n110 := eval% (catRows 13690 (row 10 37 37 P) 110 2520)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2520n110eq : catRows 13690 (row 10 37 37 P) 110 2520 = block2520n110 := by decide +kernel
def block2410n220 := block2410n110 + (block2520n110 <<< 1505900)
theorem block2410n220eq : catRows 13690 (row 10 37 37 P) 220 2410 = block2410n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 2410 block2410n110 block2520n110 block2410n110eq block2520n110eq
def block2191n439 := block2191n219 + (block2410n220 <<< 2998110)
theorem block2191n439eq : catRows 13690 (row 10 37 37 P) 439 2191 = block2191n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 2191 block2191n219 block2410n220 block2191n219eq block2410n220eq
def block1753n877 := block1753n438 + (block2191n439 <<< 5996220)
theorem block1753n877eq : catRows 13690 (row 10 37 37 P) 877 1753 = block1753n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 1753 block1753n438 block2191n439 block1753n438eq block2191n439eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2630n109 := eval% (catRows 13690 (row 10 37 37 P) 109 2630)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2630n109eq : catRows 13690 (row 10 37 37 P) 109 2630 = block2630n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2739n110 := eval% (catRows 13690 (row 10 37 37 P) 110 2739)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2739n110eq : catRows 13690 (row 10 37 37 P) 110 2739 = block2739n110 := by decide +kernel
def block2630n219 := block2630n109 + (block2739n110 <<< 1492210)
theorem block2630n219eq : catRows 13690 (row 10 37 37 P) 219 2630 = block2630n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 2630 block2630n109 block2739n110 block2630n109eq block2739n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2849n109 := eval% (catRows 13690 (row 10 37 37 P) 109 2849)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2849n109eq : catRows 13690 (row 10 37 37 P) 109 2849 = block2849n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block2958n110 := eval% (catRows 13690 (row 10 37 37 P) 110 2958)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2958n110eq : catRows 13690 (row 10 37 37 P) 110 2958 = block2958n110 := by decide +kernel
def block2849n219 := block2849n109 + (block2958n110 <<< 1492210)
theorem block2849n219eq : catRows 13690 (row 10 37 37 P) 219 2849 = block2849n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 2849 block2849n109 block2958n110 block2849n109eq block2958n110eq
def block2630n438 := block2630n219 + (block2849n219 <<< 2998110)
theorem block2630n438eq : catRows 13690 (row 10 37 37 P) 438 2630 = block2630n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 2630 block2630n219 block2849n219 block2630n219eq block2849n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3068n109 := eval% (catRows 13690 (row 10 37 37 P) 109 3068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3068n109eq : catRows 13690 (row 10 37 37 P) 109 3068 = block3068n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3177n110 := eval% (catRows 13690 (row 10 37 37 P) 110 3177)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3177n110eq : catRows 13690 (row 10 37 37 P) 110 3177 = block3177n110 := by decide +kernel
def block3068n219 := block3068n109 + (block3177n110 <<< 1492210)
theorem block3068n219eq : catRows 13690 (row 10 37 37 P) 219 3068 = block3068n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 3068 block3068n109 block3177n110 block3068n109eq block3177n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3287n110 := eval% (catRows 13690 (row 10 37 37 P) 110 3287)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3287n110eq : catRows 13690 (row 10 37 37 P) 110 3287 = block3287n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3397n110 := eval% (catRows 13690 (row 10 37 37 P) 110 3397)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3397n110eq : catRows 13690 (row 10 37 37 P) 110 3397 = block3397n110 := by decide +kernel
def block3287n220 := block3287n110 + (block3397n110 <<< 1505900)
theorem block3287n220eq : catRows 13690 (row 10 37 37 P) 220 3287 = block3287n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 3287 block3287n110 block3397n110 block3287n110eq block3397n110eq
def block3068n439 := block3068n219 + (block3287n220 <<< 2998110)
theorem block3068n439eq : catRows 13690 (row 10 37 37 P) 439 3068 = block3068n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 3068 block3068n219 block3287n220 block3068n219eq block3287n220eq
def block2630n877 := block2630n438 + (block3068n439 <<< 5996220)
theorem block2630n877eq : catRows 13690 (row 10 37 37 P) 877 2630 = block2630n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 2630 block2630n438 block3068n439 block2630n438eq block3068n439eq
def block1753n1754 := block1753n877 + (block2630n877 <<< 12006130)
theorem block1753n1754eq : catRows 13690 (row 10 37 37 P) 1754 1753 = block1753n1754 :=
  PivotSteps.join 13690 (row 10 37 37 P) 877 877 1753 block1753n877 block2630n877 block1753n877eq block2630n877eq
def block0n3507 := block0n1753 + (block1753n1754 <<< 23998570)
theorem block0n3507eq : catRows 13690 (row 10 37 37 P) 3507 0 = block0n3507 :=
  PivotSteps.join 13690 (row 10 37 37 P) 1753 1754 0 block0n1753 block1753n1754 block0n1753eq block1753n1754eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3507n109 := eval% (catRows 13690 (row 10 37 37 P) 109 3507)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3507n109eq : catRows 13690 (row 10 37 37 P) 109 3507 = block3507n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3616n110 := eval% (catRows 13690 (row 10 37 37 P) 110 3616)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3616n110eq : catRows 13690 (row 10 37 37 P) 110 3616 = block3616n110 := by decide +kernel
def block3507n219 := block3507n109 + (block3616n110 <<< 1492210)
theorem block3507n219eq : catRows 13690 (row 10 37 37 P) 219 3507 = block3507n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 3507 block3507n109 block3616n110 block3507n109eq block3616n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3726n109 := eval% (catRows 13690 (row 10 37 37 P) 109 3726)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3726n109eq : catRows 13690 (row 10 37 37 P) 109 3726 = block3726n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3835n110 := eval% (catRows 13690 (row 10 37 37 P) 110 3835)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3835n110eq : catRows 13690 (row 10 37 37 P) 110 3835 = block3835n110 := by decide +kernel
def block3726n219 := block3726n109 + (block3835n110 <<< 1492210)
theorem block3726n219eq : catRows 13690 (row 10 37 37 P) 219 3726 = block3726n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 3726 block3726n109 block3835n110 block3726n109eq block3835n110eq
def block3507n438 := block3507n219 + (block3726n219 <<< 2998110)
theorem block3507n438eq : catRows 13690 (row 10 37 37 P) 438 3507 = block3507n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 3507 block3507n219 block3726n219 block3507n219eq block3726n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block3945n109 := eval% (catRows 13690 (row 10 37 37 P) 109 3945)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3945n109eq : catRows 13690 (row 10 37 37 P) 109 3945 = block3945n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4054n110 := eval% (catRows 13690 (row 10 37 37 P) 110 4054)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4054n110eq : catRows 13690 (row 10 37 37 P) 110 4054 = block4054n110 := by decide +kernel
def block3945n219 := block3945n109 + (block4054n110 <<< 1492210)
theorem block3945n219eq : catRows 13690 (row 10 37 37 P) 219 3945 = block3945n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 3945 block3945n109 block4054n110 block3945n109eq block4054n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4164n109 := eval% (catRows 13690 (row 10 37 37 P) 109 4164)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4164n109eq : catRows 13690 (row 10 37 37 P) 109 4164 = block4164n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4273n110 := eval% (catRows 13690 (row 10 37 37 P) 110 4273)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4273n110eq : catRows 13690 (row 10 37 37 P) 110 4273 = block4273n110 := by decide +kernel
def block4164n219 := block4164n109 + (block4273n110 <<< 1492210)
theorem block4164n219eq : catRows 13690 (row 10 37 37 P) 219 4164 = block4164n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 4164 block4164n109 block4273n110 block4164n109eq block4273n110eq
def block3945n438 := block3945n219 + (block4164n219 <<< 2998110)
theorem block3945n438eq : catRows 13690 (row 10 37 37 P) 438 3945 = block3945n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 3945 block3945n219 block4164n219 block3945n219eq block4164n219eq
def block3507n876 := block3507n438 + (block3945n438 <<< 5996220)
theorem block3507n876eq : catRows 13690 (row 10 37 37 P) 876 3507 = block3507n876 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 438 3507 block3507n438 block3945n438 block3507n438eq block3945n438eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4383n109 := eval% (catRows 13690 (row 10 37 37 P) 109 4383)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4383n109eq : catRows 13690 (row 10 37 37 P) 109 4383 = block4383n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4492n110 := eval% (catRows 13690 (row 10 37 37 P) 110 4492)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4492n110eq : catRows 13690 (row 10 37 37 P) 110 4492 = block4492n110 := by decide +kernel
def block4383n219 := block4383n109 + (block4492n110 <<< 1492210)
theorem block4383n219eq : catRows 13690 (row 10 37 37 P) 219 4383 = block4383n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 4383 block4383n109 block4492n110 block4383n109eq block4492n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4602n109 := eval% (catRows 13690 (row 10 37 37 P) 109 4602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4602n109eq : catRows 13690 (row 10 37 37 P) 109 4602 = block4602n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4711n110 := eval% (catRows 13690 (row 10 37 37 P) 110 4711)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4711n110eq : catRows 13690 (row 10 37 37 P) 110 4711 = block4711n110 := by decide +kernel
def block4602n219 := block4602n109 + (block4711n110 <<< 1492210)
theorem block4602n219eq : catRows 13690 (row 10 37 37 P) 219 4602 = block4602n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 4602 block4602n109 block4711n110 block4602n109eq block4711n110eq
def block4383n438 := block4383n219 + (block4602n219 <<< 2998110)
theorem block4383n438eq : catRows 13690 (row 10 37 37 P) 438 4383 = block4383n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 4383 block4383n219 block4602n219 block4383n219eq block4602n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4821n109 := eval% (catRows 13690 (row 10 37 37 P) 109 4821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4821n109eq : catRows 13690 (row 10 37 37 P) 109 4821 = block4821n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block4930n110 := eval% (catRows 13690 (row 10 37 37 P) 110 4930)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4930n110eq : catRows 13690 (row 10 37 37 P) 110 4930 = block4930n110 := by decide +kernel
def block4821n219 := block4821n109 + (block4930n110 <<< 1492210)
theorem block4821n219eq : catRows 13690 (row 10 37 37 P) 219 4821 = block4821n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 4821 block4821n109 block4930n110 block4821n109eq block4930n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5040n110 := eval% (catRows 13690 (row 10 37 37 P) 110 5040)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5040n110eq : catRows 13690 (row 10 37 37 P) 110 5040 = block5040n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5150n110 := eval% (catRows 13690 (row 10 37 37 P) 110 5150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5150n110eq : catRows 13690 (row 10 37 37 P) 110 5150 = block5150n110 := by decide +kernel
def block5040n220 := block5040n110 + (block5150n110 <<< 1505900)
theorem block5040n220eq : catRows 13690 (row 10 37 37 P) 220 5040 = block5040n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 5040 block5040n110 block5150n110 block5040n110eq block5150n110eq
def block4821n439 := block4821n219 + (block5040n220 <<< 2998110)
theorem block4821n439eq : catRows 13690 (row 10 37 37 P) 439 4821 = block4821n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 4821 block4821n219 block5040n220 block4821n219eq block5040n220eq
def block4383n877 := block4383n438 + (block4821n439 <<< 5996220)
theorem block4383n877eq : catRows 13690 (row 10 37 37 P) 877 4383 = block4383n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 4383 block4383n438 block4821n439 block4383n438eq block4821n439eq
def block3507n1753 := block3507n876 + (block4383n877 <<< 11992440)
theorem block3507n1753eq : catRows 13690 (row 10 37 37 P) 1753 3507 = block3507n1753 :=
  PivotSteps.join 13690 (row 10 37 37 P) 876 877 3507 block3507n876 block4383n877 block3507n876eq block4383n877eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5260n109 := eval% (catRows 13690 (row 10 37 37 P) 109 5260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5260n109eq : catRows 13690 (row 10 37 37 P) 109 5260 = block5260n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5369n110 := eval% (catRows 13690 (row 10 37 37 P) 110 5369)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5369n110eq : catRows 13690 (row 10 37 37 P) 110 5369 = block5369n110 := by decide +kernel
def block5260n219 := block5260n109 + (block5369n110 <<< 1492210)
theorem block5260n219eq : catRows 13690 (row 10 37 37 P) 219 5260 = block5260n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 5260 block5260n109 block5369n110 block5260n109eq block5369n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5479n109 := eval% (catRows 13690 (row 10 37 37 P) 109 5479)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5479n109eq : catRows 13690 (row 10 37 37 P) 109 5479 = block5479n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5588n110 := eval% (catRows 13690 (row 10 37 37 P) 110 5588)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5588n110eq : catRows 13690 (row 10 37 37 P) 110 5588 = block5588n110 := by decide +kernel
def block5479n219 := block5479n109 + (block5588n110 <<< 1492210)
theorem block5479n219eq : catRows 13690 (row 10 37 37 P) 219 5479 = block5479n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 5479 block5479n109 block5588n110 block5479n109eq block5588n110eq
def block5260n438 := block5260n219 + (block5479n219 <<< 2998110)
theorem block5260n438eq : catRows 13690 (row 10 37 37 P) 438 5260 = block5260n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 5260 block5260n219 block5479n219 block5260n219eq block5479n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5698n109 := eval% (catRows 13690 (row 10 37 37 P) 109 5698)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5698n109eq : catRows 13690 (row 10 37 37 P) 109 5698 = block5698n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5807n110 := eval% (catRows 13690 (row 10 37 37 P) 110 5807)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5807n110eq : catRows 13690 (row 10 37 37 P) 110 5807 = block5807n110 := by decide +kernel
def block5698n219 := block5698n109 + (block5807n110 <<< 1492210)
theorem block5698n219eq : catRows 13690 (row 10 37 37 P) 219 5698 = block5698n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 5698 block5698n109 block5807n110 block5698n109eq block5807n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block5917n110 := eval% (catRows 13690 (row 10 37 37 P) 110 5917)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5917n110eq : catRows 13690 (row 10 37 37 P) 110 5917 = block5917n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6027n110 := eval% (catRows 13690 (row 10 37 37 P) 110 6027)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6027n110eq : catRows 13690 (row 10 37 37 P) 110 6027 = block6027n110 := by decide +kernel
def block5917n220 := block5917n110 + (block6027n110 <<< 1505900)
theorem block5917n220eq : catRows 13690 (row 10 37 37 P) 220 5917 = block5917n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 5917 block5917n110 block6027n110 block5917n110eq block6027n110eq
def block5698n439 := block5698n219 + (block5917n220 <<< 2998110)
theorem block5698n439eq : catRows 13690 (row 10 37 37 P) 439 5698 = block5698n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 5698 block5698n219 block5917n220 block5698n219eq block5917n220eq
def block5260n877 := block5260n438 + (block5698n439 <<< 5996220)
theorem block5260n877eq : catRows 13690 (row 10 37 37 P) 877 5260 = block5260n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 5260 block5260n438 block5698n439 block5260n438eq block5698n439eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6137n109 := eval% (catRows 13690 (row 10 37 37 P) 109 6137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6137n109eq : catRows 13690 (row 10 37 37 P) 109 6137 = block6137n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6246n110 := eval% (catRows 13690 (row 10 37 37 P) 110 6246)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6246n110eq : catRows 13690 (row 10 37 37 P) 110 6246 = block6246n110 := by decide +kernel
def block6137n219 := block6137n109 + (block6246n110 <<< 1492210)
theorem block6137n219eq : catRows 13690 (row 10 37 37 P) 219 6137 = block6137n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 6137 block6137n109 block6246n110 block6137n109eq block6246n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6356n109 := eval% (catRows 13690 (row 10 37 37 P) 109 6356)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6356n109eq : catRows 13690 (row 10 37 37 P) 109 6356 = block6356n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6465n110 := eval% (catRows 13690 (row 10 37 37 P) 110 6465)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6465n110eq : catRows 13690 (row 10 37 37 P) 110 6465 = block6465n110 := by decide +kernel
def block6356n219 := block6356n109 + (block6465n110 <<< 1492210)
theorem block6356n219eq : catRows 13690 (row 10 37 37 P) 219 6356 = block6356n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 6356 block6356n109 block6465n110 block6356n109eq block6465n110eq
def block6137n438 := block6137n219 + (block6356n219 <<< 2998110)
theorem block6137n438eq : catRows 13690 (row 10 37 37 P) 438 6137 = block6137n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 6137 block6137n219 block6356n219 block6137n219eq block6356n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6575n109 := eval% (catRows 13690 (row 10 37 37 P) 109 6575)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6575n109eq : catRows 13690 (row 10 37 37 P) 109 6575 = block6575n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6684n110 := eval% (catRows 13690 (row 10 37 37 P) 110 6684)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6684n110eq : catRows 13690 (row 10 37 37 P) 110 6684 = block6684n110 := by decide +kernel
def block6575n219 := block6575n109 + (block6684n110 <<< 1492210)
theorem block6575n219eq : catRows 13690 (row 10 37 37 P) 219 6575 = block6575n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 6575 block6575n109 block6684n110 block6575n109eq block6684n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6794n110 := eval% (catRows 13690 (row 10 37 37 P) 110 6794)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6794n110eq : catRows 13690 (row 10 37 37 P) 110 6794 = block6794n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block6904n110 := eval% (catRows 13690 (row 10 37 37 P) 110 6904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6904n110eq : catRows 13690 (row 10 37 37 P) 110 6904 = block6904n110 := by decide +kernel
def block6794n220 := block6794n110 + (block6904n110 <<< 1505900)
theorem block6794n220eq : catRows 13690 (row 10 37 37 P) 220 6794 = block6794n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 6794 block6794n110 block6904n110 block6794n110eq block6904n110eq
def block6575n439 := block6575n219 + (block6794n220 <<< 2998110)
theorem block6575n439eq : catRows 13690 (row 10 37 37 P) 439 6575 = block6575n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 6575 block6575n219 block6794n220 block6575n219eq block6794n220eq
def block6137n877 := block6137n438 + (block6575n439 <<< 5996220)
theorem block6137n877eq : catRows 13690 (row 10 37 37 P) 877 6137 = block6137n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 6137 block6137n438 block6575n439 block6137n438eq block6575n439eq
def block5260n1754 := block5260n877 + (block6137n877 <<< 12006130)
theorem block5260n1754eq : catRows 13690 (row 10 37 37 P) 1754 5260 = block5260n1754 :=
  PivotSteps.join 13690 (row 10 37 37 P) 877 877 5260 block5260n877 block6137n877 block5260n877eq block6137n877eq
def block3507n3507 := block3507n1753 + (block5260n1754 <<< 23998570)
theorem block3507n3507eq : catRows 13690 (row 10 37 37 P) 3507 3507 = block3507n3507 :=
  PivotSteps.join 13690 (row 10 37 37 P) 1753 1754 3507 block3507n1753 block5260n1754 block3507n1753eq block5260n1754eq
def block0n7014 := block0n3507 + (block3507n3507 <<< 48010830)
theorem block0n7014eq : catRows 13690 (row 10 37 37 P) 7014 0 = block0n7014 :=
  PivotSteps.join 13690 (row 10 37 37 P) 3507 3507 0 block0n3507 block3507n3507 block0n3507eq block3507n3507eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7014n109 := eval% (catRows 13690 (row 10 37 37 P) 109 7014)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7014n109eq : catRows 13690 (row 10 37 37 P) 109 7014 = block7014n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7123n110 := eval% (catRows 13690 (row 10 37 37 P) 110 7123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7123n110eq : catRows 13690 (row 10 37 37 P) 110 7123 = block7123n110 := by decide +kernel
def block7014n219 := block7014n109 + (block7123n110 <<< 1492210)
theorem block7014n219eq : catRows 13690 (row 10 37 37 P) 219 7014 = block7014n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 7014 block7014n109 block7123n110 block7014n109eq block7123n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7233n109 := eval% (catRows 13690 (row 10 37 37 P) 109 7233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7233n109eq : catRows 13690 (row 10 37 37 P) 109 7233 = block7233n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7342n110 := eval% (catRows 13690 (row 10 37 37 P) 110 7342)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7342n110eq : catRows 13690 (row 10 37 37 P) 110 7342 = block7342n110 := by decide +kernel
def block7233n219 := block7233n109 + (block7342n110 <<< 1492210)
theorem block7233n219eq : catRows 13690 (row 10 37 37 P) 219 7233 = block7233n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 7233 block7233n109 block7342n110 block7233n109eq block7342n110eq
def block7014n438 := block7014n219 + (block7233n219 <<< 2998110)
theorem block7014n438eq : catRows 13690 (row 10 37 37 P) 438 7014 = block7014n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 7014 block7014n219 block7233n219 block7014n219eq block7233n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7452n109 := eval% (catRows 13690 (row 10 37 37 P) 109 7452)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7452n109eq : catRows 13690 (row 10 37 37 P) 109 7452 = block7452n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7561n110 := eval% (catRows 13690 (row 10 37 37 P) 110 7561)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7561n110eq : catRows 13690 (row 10 37 37 P) 110 7561 = block7561n110 := by decide +kernel
def block7452n219 := block7452n109 + (block7561n110 <<< 1492210)
theorem block7452n219eq : catRows 13690 (row 10 37 37 P) 219 7452 = block7452n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 7452 block7452n109 block7561n110 block7452n109eq block7561n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7671n109 := eval% (catRows 13690 (row 10 37 37 P) 109 7671)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7671n109eq : catRows 13690 (row 10 37 37 P) 109 7671 = block7671n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7780n110 := eval% (catRows 13690 (row 10 37 37 P) 110 7780)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7780n110eq : catRows 13690 (row 10 37 37 P) 110 7780 = block7780n110 := by decide +kernel
def block7671n219 := block7671n109 + (block7780n110 <<< 1492210)
theorem block7671n219eq : catRows 13690 (row 10 37 37 P) 219 7671 = block7671n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 7671 block7671n109 block7780n110 block7671n109eq block7780n110eq
def block7452n438 := block7452n219 + (block7671n219 <<< 2998110)
theorem block7452n438eq : catRows 13690 (row 10 37 37 P) 438 7452 = block7452n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 7452 block7452n219 block7671n219 block7452n219eq block7671n219eq
def block7014n876 := block7014n438 + (block7452n438 <<< 5996220)
theorem block7014n876eq : catRows 13690 (row 10 37 37 P) 876 7014 = block7014n876 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 438 7014 block7014n438 block7452n438 block7014n438eq block7452n438eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7890n109 := eval% (catRows 13690 (row 10 37 37 P) 109 7890)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7890n109eq : catRows 13690 (row 10 37 37 P) 109 7890 = block7890n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block7999n110 := eval% (catRows 13690 (row 10 37 37 P) 110 7999)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7999n110eq : catRows 13690 (row 10 37 37 P) 110 7999 = block7999n110 := by decide +kernel
def block7890n219 := block7890n109 + (block7999n110 <<< 1492210)
theorem block7890n219eq : catRows 13690 (row 10 37 37 P) 219 7890 = block7890n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 7890 block7890n109 block7999n110 block7890n109eq block7999n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8109n109 := eval% (catRows 13690 (row 10 37 37 P) 109 8109)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8109n109eq : catRows 13690 (row 10 37 37 P) 109 8109 = block8109n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8218n110 := eval% (catRows 13690 (row 10 37 37 P) 110 8218)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8218n110eq : catRows 13690 (row 10 37 37 P) 110 8218 = block8218n110 := by decide +kernel
def block8109n219 := block8109n109 + (block8218n110 <<< 1492210)
theorem block8109n219eq : catRows 13690 (row 10 37 37 P) 219 8109 = block8109n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 8109 block8109n109 block8218n110 block8109n109eq block8218n110eq
def block7890n438 := block7890n219 + (block8109n219 <<< 2998110)
theorem block7890n438eq : catRows 13690 (row 10 37 37 P) 438 7890 = block7890n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 7890 block7890n219 block8109n219 block7890n219eq block8109n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8328n109 := eval% (catRows 13690 (row 10 37 37 P) 109 8328)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8328n109eq : catRows 13690 (row 10 37 37 P) 109 8328 = block8328n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8437n110 := eval% (catRows 13690 (row 10 37 37 P) 110 8437)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8437n110eq : catRows 13690 (row 10 37 37 P) 110 8437 = block8437n110 := by decide +kernel
def block8328n219 := block8328n109 + (block8437n110 <<< 1492210)
theorem block8328n219eq : catRows 13690 (row 10 37 37 P) 219 8328 = block8328n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 8328 block8328n109 block8437n110 block8328n109eq block8437n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8547n110 := eval% (catRows 13690 (row 10 37 37 P) 110 8547)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8547n110eq : catRows 13690 (row 10 37 37 P) 110 8547 = block8547n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8657n110 := eval% (catRows 13690 (row 10 37 37 P) 110 8657)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8657n110eq : catRows 13690 (row 10 37 37 P) 110 8657 = block8657n110 := by decide +kernel
def block8547n220 := block8547n110 + (block8657n110 <<< 1505900)
theorem block8547n220eq : catRows 13690 (row 10 37 37 P) 220 8547 = block8547n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 8547 block8547n110 block8657n110 block8547n110eq block8657n110eq
def block8328n439 := block8328n219 + (block8547n220 <<< 2998110)
theorem block8328n439eq : catRows 13690 (row 10 37 37 P) 439 8328 = block8328n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 8328 block8328n219 block8547n220 block8328n219eq block8547n220eq
def block7890n877 := block7890n438 + (block8328n439 <<< 5996220)
theorem block7890n877eq : catRows 13690 (row 10 37 37 P) 877 7890 = block7890n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 7890 block7890n438 block8328n439 block7890n438eq block8328n439eq
def block7014n1753 := block7014n876 + (block7890n877 <<< 11992440)
theorem block7014n1753eq : catRows 13690 (row 10 37 37 P) 1753 7014 = block7014n1753 :=
  PivotSteps.join 13690 (row 10 37 37 P) 876 877 7014 block7014n876 block7890n877 block7014n876eq block7890n877eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8767n109 := eval% (catRows 13690 (row 10 37 37 P) 109 8767)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8767n109eq : catRows 13690 (row 10 37 37 P) 109 8767 = block8767n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8876n110 := eval% (catRows 13690 (row 10 37 37 P) 110 8876)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8876n110eq : catRows 13690 (row 10 37 37 P) 110 8876 = block8876n110 := by decide +kernel
def block8767n219 := block8767n109 + (block8876n110 <<< 1492210)
theorem block8767n219eq : catRows 13690 (row 10 37 37 P) 219 8767 = block8767n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 8767 block8767n109 block8876n110 block8767n109eq block8876n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block8986n109 := eval% (catRows 13690 (row 10 37 37 P) 109 8986)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8986n109eq : catRows 13690 (row 10 37 37 P) 109 8986 = block8986n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9095n110 := eval% (catRows 13690 (row 10 37 37 P) 110 9095)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9095n110eq : catRows 13690 (row 10 37 37 P) 110 9095 = block9095n110 := by decide +kernel
def block8986n219 := block8986n109 + (block9095n110 <<< 1492210)
theorem block8986n219eq : catRows 13690 (row 10 37 37 P) 219 8986 = block8986n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 8986 block8986n109 block9095n110 block8986n109eq block9095n110eq
def block8767n438 := block8767n219 + (block8986n219 <<< 2998110)
theorem block8767n438eq : catRows 13690 (row 10 37 37 P) 438 8767 = block8767n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 8767 block8767n219 block8986n219 block8767n219eq block8986n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9205n109 := eval% (catRows 13690 (row 10 37 37 P) 109 9205)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9205n109eq : catRows 13690 (row 10 37 37 P) 109 9205 = block9205n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9314n110 := eval% (catRows 13690 (row 10 37 37 P) 110 9314)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9314n110eq : catRows 13690 (row 10 37 37 P) 110 9314 = block9314n110 := by decide +kernel
def block9205n219 := block9205n109 + (block9314n110 <<< 1492210)
theorem block9205n219eq : catRows 13690 (row 10 37 37 P) 219 9205 = block9205n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 9205 block9205n109 block9314n110 block9205n109eq block9314n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9424n110 := eval% (catRows 13690 (row 10 37 37 P) 110 9424)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9424n110eq : catRows 13690 (row 10 37 37 P) 110 9424 = block9424n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9534n110 := eval% (catRows 13690 (row 10 37 37 P) 110 9534)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9534n110eq : catRows 13690 (row 10 37 37 P) 110 9534 = block9534n110 := by decide +kernel
def block9424n220 := block9424n110 + (block9534n110 <<< 1505900)
theorem block9424n220eq : catRows 13690 (row 10 37 37 P) 220 9424 = block9424n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 9424 block9424n110 block9534n110 block9424n110eq block9534n110eq
def block9205n439 := block9205n219 + (block9424n220 <<< 2998110)
theorem block9205n439eq : catRows 13690 (row 10 37 37 P) 439 9205 = block9205n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 9205 block9205n219 block9424n220 block9205n219eq block9424n220eq
def block8767n877 := block8767n438 + (block9205n439 <<< 5996220)
theorem block8767n877eq : catRows 13690 (row 10 37 37 P) 877 8767 = block8767n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 8767 block8767n438 block9205n439 block8767n438eq block9205n439eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9644n109 := eval% (catRows 13690 (row 10 37 37 P) 109 9644)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9644n109eq : catRows 13690 (row 10 37 37 P) 109 9644 = block9644n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9753n110 := eval% (catRows 13690 (row 10 37 37 P) 110 9753)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9753n110eq : catRows 13690 (row 10 37 37 P) 110 9753 = block9753n110 := by decide +kernel
def block9644n219 := block9644n109 + (block9753n110 <<< 1492210)
theorem block9644n219eq : catRows 13690 (row 10 37 37 P) 219 9644 = block9644n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 9644 block9644n109 block9753n110 block9644n109eq block9753n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9863n109 := eval% (catRows 13690 (row 10 37 37 P) 109 9863)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9863n109eq : catRows 13690 (row 10 37 37 P) 109 9863 = block9863n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block9972n110 := eval% (catRows 13690 (row 10 37 37 P) 110 9972)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9972n110eq : catRows 13690 (row 10 37 37 P) 110 9972 = block9972n110 := by decide +kernel
def block9863n219 := block9863n109 + (block9972n110 <<< 1492210)
theorem block9863n219eq : catRows 13690 (row 10 37 37 P) 219 9863 = block9863n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 9863 block9863n109 block9972n110 block9863n109eq block9972n110eq
def block9644n438 := block9644n219 + (block9863n219 <<< 2998110)
theorem block9644n438eq : catRows 13690 (row 10 37 37 P) 438 9644 = block9644n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 9644 block9644n219 block9863n219 block9644n219eq block9863n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10082n109 := eval% (catRows 13690 (row 10 37 37 P) 109 10082)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10082n109eq : catRows 13690 (row 10 37 37 P) 109 10082 = block10082n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10191n110 := eval% (catRows 13690 (row 10 37 37 P) 110 10191)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10191n110eq : catRows 13690 (row 10 37 37 P) 110 10191 = block10191n110 := by decide +kernel
def block10082n219 := block10082n109 + (block10191n110 <<< 1492210)
theorem block10082n219eq : catRows 13690 (row 10 37 37 P) 219 10082 = block10082n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 10082 block10082n109 block10191n110 block10082n109eq block10191n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10301n110 := eval% (catRows 13690 (row 10 37 37 P) 110 10301)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10301n110eq : catRows 13690 (row 10 37 37 P) 110 10301 = block10301n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10411n110 := eval% (catRows 13690 (row 10 37 37 P) 110 10411)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10411n110eq : catRows 13690 (row 10 37 37 P) 110 10411 = block10411n110 := by decide +kernel
def block10301n220 := block10301n110 + (block10411n110 <<< 1505900)
theorem block10301n220eq : catRows 13690 (row 10 37 37 P) 220 10301 = block10301n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 10301 block10301n110 block10411n110 block10301n110eq block10411n110eq
def block10082n439 := block10082n219 + (block10301n220 <<< 2998110)
theorem block10082n439eq : catRows 13690 (row 10 37 37 P) 439 10082 = block10082n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 10082 block10082n219 block10301n220 block10082n219eq block10301n220eq
def block9644n877 := block9644n438 + (block10082n439 <<< 5996220)
theorem block9644n877eq : catRows 13690 (row 10 37 37 P) 877 9644 = block9644n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 9644 block9644n438 block10082n439 block9644n438eq block10082n439eq
def block8767n1754 := block8767n877 + (block9644n877 <<< 12006130)
theorem block8767n1754eq : catRows 13690 (row 10 37 37 P) 1754 8767 = block8767n1754 :=
  PivotSteps.join 13690 (row 10 37 37 P) 877 877 8767 block8767n877 block9644n877 block8767n877eq block9644n877eq
def block7014n3507 := block7014n1753 + (block8767n1754 <<< 23998570)
theorem block7014n3507eq : catRows 13690 (row 10 37 37 P) 3507 7014 = block7014n3507 :=
  PivotSteps.join 13690 (row 10 37 37 P) 1753 1754 7014 block7014n1753 block8767n1754 block7014n1753eq block8767n1754eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10521n109 := eval% (catRows 13690 (row 10 37 37 P) 109 10521)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10521n109eq : catRows 13690 (row 10 37 37 P) 109 10521 = block10521n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10630n110 := eval% (catRows 13690 (row 10 37 37 P) 110 10630)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10630n110eq : catRows 13690 (row 10 37 37 P) 110 10630 = block10630n110 := by decide +kernel
def block10521n219 := block10521n109 + (block10630n110 <<< 1492210)
theorem block10521n219eq : catRows 13690 (row 10 37 37 P) 219 10521 = block10521n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 10521 block10521n109 block10630n110 block10521n109eq block10630n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10740n109 := eval% (catRows 13690 (row 10 37 37 P) 109 10740)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10740n109eq : catRows 13690 (row 10 37 37 P) 109 10740 = block10740n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10849n110 := eval% (catRows 13690 (row 10 37 37 P) 110 10849)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10849n110eq : catRows 13690 (row 10 37 37 P) 110 10849 = block10849n110 := by decide +kernel
def block10740n219 := block10740n109 + (block10849n110 <<< 1492210)
theorem block10740n219eq : catRows 13690 (row 10 37 37 P) 219 10740 = block10740n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 10740 block10740n109 block10849n110 block10740n109eq block10849n110eq
def block10521n438 := block10521n219 + (block10740n219 <<< 2998110)
theorem block10521n438eq : catRows 13690 (row 10 37 37 P) 438 10521 = block10521n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 10521 block10521n219 block10740n219 block10521n219eq block10740n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block10959n109 := eval% (catRows 13690 (row 10 37 37 P) 109 10959)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10959n109eq : catRows 13690 (row 10 37 37 P) 109 10959 = block10959n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11068n110 := eval% (catRows 13690 (row 10 37 37 P) 110 11068)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11068n110eq : catRows 13690 (row 10 37 37 P) 110 11068 = block11068n110 := by decide +kernel
def block10959n219 := block10959n109 + (block11068n110 <<< 1492210)
theorem block10959n219eq : catRows 13690 (row 10 37 37 P) 219 10959 = block10959n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 10959 block10959n109 block11068n110 block10959n109eq block11068n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11178n109 := eval% (catRows 13690 (row 10 37 37 P) 109 11178)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11178n109eq : catRows 13690 (row 10 37 37 P) 109 11178 = block11178n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11287n110 := eval% (catRows 13690 (row 10 37 37 P) 110 11287)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11287n110eq : catRows 13690 (row 10 37 37 P) 110 11287 = block11287n110 := by decide +kernel
def block11178n219 := block11178n109 + (block11287n110 <<< 1492210)
theorem block11178n219eq : catRows 13690 (row 10 37 37 P) 219 11178 = block11178n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 11178 block11178n109 block11287n110 block11178n109eq block11287n110eq
def block10959n438 := block10959n219 + (block11178n219 <<< 2998110)
theorem block10959n438eq : catRows 13690 (row 10 37 37 P) 438 10959 = block10959n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 10959 block10959n219 block11178n219 block10959n219eq block11178n219eq
def block10521n876 := block10521n438 + (block10959n438 <<< 5996220)
theorem block10521n876eq : catRows 13690 (row 10 37 37 P) 876 10521 = block10521n876 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 438 10521 block10521n438 block10959n438 block10521n438eq block10959n438eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11397n109 := eval% (catRows 13690 (row 10 37 37 P) 109 11397)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11397n109eq : catRows 13690 (row 10 37 37 P) 109 11397 = block11397n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11506n110 := eval% (catRows 13690 (row 10 37 37 P) 110 11506)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11506n110eq : catRows 13690 (row 10 37 37 P) 110 11506 = block11506n110 := by decide +kernel
def block11397n219 := block11397n109 + (block11506n110 <<< 1492210)
theorem block11397n219eq : catRows 13690 (row 10 37 37 P) 219 11397 = block11397n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 11397 block11397n109 block11506n110 block11397n109eq block11506n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11616n109 := eval% (catRows 13690 (row 10 37 37 P) 109 11616)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11616n109eq : catRows 13690 (row 10 37 37 P) 109 11616 = block11616n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11725n110 := eval% (catRows 13690 (row 10 37 37 P) 110 11725)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11725n110eq : catRows 13690 (row 10 37 37 P) 110 11725 = block11725n110 := by decide +kernel
def block11616n219 := block11616n109 + (block11725n110 <<< 1492210)
theorem block11616n219eq : catRows 13690 (row 10 37 37 P) 219 11616 = block11616n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 11616 block11616n109 block11725n110 block11616n109eq block11725n110eq
def block11397n438 := block11397n219 + (block11616n219 <<< 2998110)
theorem block11397n438eq : catRows 13690 (row 10 37 37 P) 438 11397 = block11397n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 11397 block11397n219 block11616n219 block11397n219eq block11616n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11835n109 := eval% (catRows 13690 (row 10 37 37 P) 109 11835)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11835n109eq : catRows 13690 (row 10 37 37 P) 109 11835 = block11835n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block11944n110 := eval% (catRows 13690 (row 10 37 37 P) 110 11944)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11944n110eq : catRows 13690 (row 10 37 37 P) 110 11944 = block11944n110 := by decide +kernel
def block11835n219 := block11835n109 + (block11944n110 <<< 1492210)
theorem block11835n219eq : catRows 13690 (row 10 37 37 P) 219 11835 = block11835n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 11835 block11835n109 block11944n110 block11835n109eq block11944n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12054n110 := eval% (catRows 13690 (row 10 37 37 P) 110 12054)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12054n110eq : catRows 13690 (row 10 37 37 P) 110 12054 = block12054n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12164n110 := eval% (catRows 13690 (row 10 37 37 P) 110 12164)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12164n110eq : catRows 13690 (row 10 37 37 P) 110 12164 = block12164n110 := by decide +kernel
def block12054n220 := block12054n110 + (block12164n110 <<< 1505900)
theorem block12054n220eq : catRows 13690 (row 10 37 37 P) 220 12054 = block12054n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 12054 block12054n110 block12164n110 block12054n110eq block12164n110eq
def block11835n439 := block11835n219 + (block12054n220 <<< 2998110)
theorem block11835n439eq : catRows 13690 (row 10 37 37 P) 439 11835 = block11835n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 11835 block11835n219 block12054n220 block11835n219eq block12054n220eq
def block11397n877 := block11397n438 + (block11835n439 <<< 5996220)
theorem block11397n877eq : catRows 13690 (row 10 37 37 P) 877 11397 = block11397n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 11397 block11397n438 block11835n439 block11397n438eq block11835n439eq
def block10521n1753 := block10521n876 + (block11397n877 <<< 11992440)
theorem block10521n1753eq : catRows 13690 (row 10 37 37 P) 1753 10521 = block10521n1753 :=
  PivotSteps.join 13690 (row 10 37 37 P) 876 877 10521 block10521n876 block11397n877 block10521n876eq block11397n877eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12274n109 := eval% (catRows 13690 (row 10 37 37 P) 109 12274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12274n109eq : catRows 13690 (row 10 37 37 P) 109 12274 = block12274n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12383n110 := eval% (catRows 13690 (row 10 37 37 P) 110 12383)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12383n110eq : catRows 13690 (row 10 37 37 P) 110 12383 = block12383n110 := by decide +kernel
def block12274n219 := block12274n109 + (block12383n110 <<< 1492210)
theorem block12274n219eq : catRows 13690 (row 10 37 37 P) 219 12274 = block12274n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 12274 block12274n109 block12383n110 block12274n109eq block12383n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12493n109 := eval% (catRows 13690 (row 10 37 37 P) 109 12493)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12493n109eq : catRows 13690 (row 10 37 37 P) 109 12493 = block12493n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12602n110 := eval% (catRows 13690 (row 10 37 37 P) 110 12602)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12602n110eq : catRows 13690 (row 10 37 37 P) 110 12602 = block12602n110 := by decide +kernel
def block12493n219 := block12493n109 + (block12602n110 <<< 1492210)
theorem block12493n219eq : catRows 13690 (row 10 37 37 P) 219 12493 = block12493n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 12493 block12493n109 block12602n110 block12493n109eq block12602n110eq
def block12274n438 := block12274n219 + (block12493n219 <<< 2998110)
theorem block12274n438eq : catRows 13690 (row 10 37 37 P) 438 12274 = block12274n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 12274 block12274n219 block12493n219 block12274n219eq block12493n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12712n109 := eval% (catRows 13690 (row 10 37 37 P) 109 12712)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12712n109eq : catRows 13690 (row 10 37 37 P) 109 12712 = block12712n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12821n110 := eval% (catRows 13690 (row 10 37 37 P) 110 12821)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12821n110eq : catRows 13690 (row 10 37 37 P) 110 12821 = block12821n110 := by decide +kernel
def block12712n219 := block12712n109 + (block12821n110 <<< 1492210)
theorem block12712n219eq : catRows 13690 (row 10 37 37 P) 219 12712 = block12712n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 12712 block12712n109 block12821n110 block12712n109eq block12821n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block12931n110 := eval% (catRows 13690 (row 10 37 37 P) 110 12931)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12931n110eq : catRows 13690 (row 10 37 37 P) 110 12931 = block12931n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13041n110 := eval% (catRows 13690 (row 10 37 37 P) 110 13041)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13041n110eq : catRows 13690 (row 10 37 37 P) 110 13041 = block13041n110 := by decide +kernel
def block12931n220 := block12931n110 + (block13041n110 <<< 1505900)
theorem block12931n220eq : catRows 13690 (row 10 37 37 P) 220 12931 = block12931n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 12931 block12931n110 block13041n110 block12931n110eq block13041n110eq
def block12712n439 := block12712n219 + (block12931n220 <<< 2998110)
theorem block12712n439eq : catRows 13690 (row 10 37 37 P) 439 12712 = block12712n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 12712 block12712n219 block12931n220 block12712n219eq block12931n220eq
def block12274n877 := block12274n438 + (block12712n439 <<< 5996220)
theorem block12274n877eq : catRows 13690 (row 10 37 37 P) 877 12274 = block12274n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 12274 block12274n438 block12712n439 block12274n438eq block12712n439eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13151n109 := eval% (catRows 13690 (row 10 37 37 P) 109 13151)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13151n109eq : catRows 13690 (row 10 37 37 P) 109 13151 = block13151n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13260n110 := eval% (catRows 13690 (row 10 37 37 P) 110 13260)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13260n110eq : catRows 13690 (row 10 37 37 P) 110 13260 = block13260n110 := by decide +kernel
def block13151n219 := block13151n109 + (block13260n110 <<< 1492210)
theorem block13151n219eq : catRows 13690 (row 10 37 37 P) 219 13151 = block13151n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 13151 block13151n109 block13260n110 block13151n109eq block13260n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13370n109 := eval% (catRows 13690 (row 10 37 37 P) 109 13370)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13370n109eq : catRows 13690 (row 10 37 37 P) 109 13370 = block13370n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13479n110 := eval% (catRows 13690 (row 10 37 37 P) 110 13479)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13479n110eq : catRows 13690 (row 10 37 37 P) 110 13479 = block13479n110 := by decide +kernel
def block13370n219 := block13370n109 + (block13479n110 <<< 1492210)
theorem block13370n219eq : catRows 13690 (row 10 37 37 P) 219 13370 = block13370n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 13370 block13370n109 block13479n110 block13370n109eq block13479n110eq
def block13151n438 := block13151n219 + (block13370n219 <<< 2998110)
theorem block13151n438eq : catRows 13690 (row 10 37 37 P) 438 13151 = block13151n438 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 219 13151 block13151n219 block13370n219 block13151n219eq block13370n219eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13589n109 := eval% (catRows 13690 (row 10 37 37 P) 109 13589)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13589n109eq : catRows 13690 (row 10 37 37 P) 109 13589 = block13589n109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13698n110 := eval% (catRows 13690 (row 10 37 37 P) 110 13698)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13698n110eq : catRows 13690 (row 10 37 37 P) 110 13698 = block13698n110 := by decide +kernel
def block13589n219 := block13589n109 + (block13698n110 <<< 1492210)
theorem block13589n219eq : catRows 13690 (row 10 37 37 P) 219 13589 = block13589n219 :=
  PivotSteps.join 13690 (row 10 37 37 P) 109 110 13589 block13589n109 block13698n110 block13589n109eq block13698n110eq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13808n110 := eval% (catRows 13690 (row 10 37 37 P) 110 13808)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13808n110eq : catRows 13690 (row 10 37 37 P) 110 13808 = block13808n110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block13918n110 := eval% (catRows 13690 (row 10 37 37 P) 110 13918)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13918n110eq : catRows 13690 (row 10 37 37 P) 110 13918 = block13918n110 := by decide +kernel
def block13808n220 := block13808n110 + (block13918n110 <<< 1505900)
theorem block13808n220eq : catRows 13690 (row 10 37 37 P) 220 13808 = block13808n220 :=
  PivotSteps.join 13690 (row 10 37 37 P) 110 110 13808 block13808n110 block13918n110 block13808n110eq block13918n110eq
def block13589n439 := block13589n219 + (block13808n220 <<< 2998110)
theorem block13589n439eq : catRows 13690 (row 10 37 37 P) 439 13589 = block13589n439 :=
  PivotSteps.join 13690 (row 10 37 37 P) 219 220 13589 block13589n219 block13808n220 block13589n219eq block13808n220eq
def block13151n877 := block13151n438 + (block13589n439 <<< 5996220)
theorem block13151n877eq : catRows 13690 (row 10 37 37 P) 877 13151 = block13151n877 :=
  PivotSteps.join 13690 (row 10 37 37 P) 438 439 13151 block13151n438 block13589n439 block13151n438eq block13589n439eq
def block12274n1754 := block12274n877 + (block13151n877 <<< 12006130)
theorem block12274n1754eq : catRows 13690 (row 10 37 37 P) 1754 12274 = block12274n1754 :=
  PivotSteps.join 13690 (row 10 37 37 P) 877 877 12274 block12274n877 block13151n877 block12274n877eq block13151n877eq
def block10521n3507 := block10521n1753 + (block12274n1754 <<< 23998570)
theorem block10521n3507eq : catRows 13690 (row 10 37 37 P) 3507 10521 = block10521n3507 :=
  PivotSteps.join 13690 (row 10 37 37 P) 1753 1754 10521 block10521n1753 block12274n1754 block10521n1753eq block12274n1754eq
def block7014n7014 := block7014n3507 + (block10521n3507 <<< 48010830)
theorem block7014n7014eq : catRows 13690 (row 10 37 37 P) 7014 7014 = block7014n7014 :=
  PivotSteps.join 13690 (row 10 37 37 P) 3507 3507 7014 block7014n3507 block10521n3507 block7014n3507eq block10521n3507eq
def block0n14028 := block0n7014 + (block7014n7014 <<< 96021660)
theorem block0n14028eq : catRows 13690 (row 10 37 37 P) 14028 0 = block0n14028 :=
  PivotSteps.join 13690 (row 10 37 37 P) 7014 7014 0 block0n7014 block7014n7014 block0n7014eq block7014n7014eq
def initialWord := block0n14028
theorem initialEq : catRows 13690 (row 10 37 37 P) 14028 0 = initialWord := block0n14028eq
def z0 : State := (initialWord,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 13690 mask 16 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 13690 mask 16 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 13690 mask 16 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 13690 mask 16 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 13690 mask 16 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 13690 mask 16 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 13690 mask 16 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 13690 mask 16 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 13690 mask 16 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 13690 mask 16 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 13690 mask 16 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 13690 mask 16 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 13690 mask 16 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 13690 mask 16 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 13690 mask 16 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 13690 mask 16 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 13690 mask 16 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 13690 mask 16 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 13690 mask 16 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 13690 mask 16 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 13690 mask 16 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 13690 mask 16 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 13690 mask 16 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 13690 mask 16 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 13690 mask 16 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 13690 mask 16 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 13690 mask 16 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 13690 mask 16 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 13690 mask 16 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 13690 mask 16 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 13690 mask 16 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 13690 mask 16 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 13690 mask 16 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 13690 mask 16 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 13690 mask 16 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 13690 mask 16 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 13690 mask 16 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 13690 mask 16 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 13690 mask 16 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 13690 mask 16 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 13690 mask 16 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 13690 mask 16 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 13690 mask 17 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 13690 mask 17 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 13690 mask 17 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 13690 mask 17 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 13690 mask 17 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 13690 mask 17 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 13690 mask 17 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 13690 mask 17 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 13690 mask 17 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 13690 mask 17 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 13690 mask 17 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 13690 mask 17 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 13690 mask 17 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 13690 mask 17 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 13690 mask 17 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 13690 mask 17 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 13690 mask 17 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 13690 mask 17 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 13690 mask 17 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 13690 mask 17 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 13690 mask 17 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 13690 mask 17 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 13690 mask 17 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 13690 mask 17 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 13690 mask 17 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 13690 mask 17 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 13690 mask 17 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 13690 mask 17 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 13690 mask 17 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 13690 mask 17 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 13690 mask 17 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 13690 mask 17 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 13690 mask 17 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 13690 mask 17 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 13690 mask 17 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 13690 mask 17 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 13690 mask 17 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 13690 mask 17 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 13690 mask 17 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 13690 mask 17 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 13690 mask 17 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 13690 mask 17 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 13690 mask 17 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 13690 mask 17 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 13690 mask 17 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 13690 mask 17 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 13690 mask 17 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 13690 mask 17 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 13690 mask 17 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 13690 mask 17 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 13690 mask 17 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 13690 mask 17 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 13690 mask 17 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 13690 mask 17 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 13690 mask 17 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 13690 mask 17 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 13690 mask 17 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 13690 mask 17 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 13690 mask 17 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 13690 mask 17 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 13690 mask 17 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 13690 mask 17 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 13690 mask 17 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 13690 mask 17 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 13690 mask 17 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 13690 mask 17 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 13690 mask 17 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 13690 mask 17 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 13690 mask 17 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 13690 mask 17 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 13690 mask 17 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 13690 mask 17 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 13690 mask 17 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 13690 mask 17 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 13690 mask 17 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 13690 mask 17 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 13690 mask 17 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 13690 mask 17 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 13690 mask 17 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 13690 mask 17 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 13690 mask 17 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 13690 mask 17 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 13690 mask 17 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 13690 mask 17 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 13690 mask 17 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 13690 mask 17 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 13690 mask 17 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 13690 mask 17 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 13690 mask 17 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 13690 mask 17 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 13690 mask 18 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 13690 mask 18 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 13690 mask 18 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 13690 mask 18 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 13690 mask 18 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 13690 mask 18 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 13690 mask 18 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 13690 mask 18 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 13690 mask 18 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 13690 mask 18 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 13690 mask 18 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 13690 mask 18 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 13690 mask 18 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 13690 mask 18 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 13690 mask 18 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 13690 mask 18 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 13690 mask 18 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 13690 mask 18 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 13690 mask 18 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 13690 mask 18 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 13690 mask 18 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 13690 mask 18 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 13690 mask 18 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 13690 mask 18 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 13690 mask 18 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 13690 mask 18 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 13690 mask 18 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 13690 mask 18 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 13690 mask 18 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 13690 mask 18 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 13690 mask 18 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 13690 mask 18 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 13690 mask 18 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 13690 mask 18 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 13690 mask 18 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 13690 mask 18 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 13690 mask 18 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 13690 mask 18 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 13690 mask 18 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 13690 mask 18 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 13690 mask 18 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 13690 mask 18 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 13690 mask 18 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 13690 mask 18 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 13690 mask 18 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 13690 mask 18 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 13690 mask 18 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 13690 mask 18 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 13690 mask 18 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 13690 mask 18 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 13690 mask 18 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 13690 mask 18 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 13690 mask 18 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 13690 mask 18 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 13690 mask 18 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 13690 mask 18 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 13690 mask 18 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 13690 mask 18 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 13690 mask 18 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 13690 mask 18 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 13690 mask 18 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 13690 mask 18 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 13690 mask 18 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 13690 mask 18 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 13690 mask 18 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 13690 mask 18 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 13690 mask 18 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 13690 mask 18 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 13690 mask 18 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 13690 mask 18 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 13690 mask 18 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 13690 mask 18 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 13690 mask 18 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 13690 mask 18 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 13690 mask 18 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 13690 mask 18 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 13690 mask 19 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 13690 mask 19 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 13690 mask 19 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 13690 mask 19 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 13690 mask 19 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 13690 mask 19 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 13690 mask 19 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 13690 mask 19 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 13690 mask 19 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 13690 mask 19 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 13690 mask 19 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 13690 mask 19 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 13690 mask 19 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 13690 mask 19 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 13690 mask 19 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 13690 mask 19 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 13690 mask 19 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 13690 mask 19 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 13690 mask 19 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 13690 mask 19 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 13690 mask 19 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 13690 mask 19 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 13690 mask 19 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 13690 mask 19 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 13690 mask 19 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 13690 mask 19 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 13690 mask 19 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 13690 mask 19 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 13690 mask 19 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 13690 mask 19 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 13690 mask 19 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 13690 mask 19 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 13690 mask 19 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 13690 mask 19 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 13690 mask 19 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 13690 mask 19 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 13690 mask 19 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 13690 mask 19 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 13690 mask 19 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 13690 mask 19 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 13690 mask 19 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 13690 mask 19 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 13690 mask 19 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 13690 mask 19 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 13690 mask 19 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 13690 mask 19 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 13690 mask 19 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 13690 mask 19 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 13690 mask 19 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 13690 mask 19 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 13690 mask 19 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 13690 mask 19 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 13690 mask 19 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 13690 mask 19 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 13690 mask 19 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 13690 mask 19 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 13690 mask 19 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 13690 mask 19 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 13690 mask 19 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 13690 mask 19 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 13690 mask 19 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 13690 mask 19 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 13690 mask 19 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 13690 mask 19 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 13690 mask 20 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 13690 mask 20 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 13690 mask 20 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 13690 mask 20 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 13690 mask 20 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 13690 mask 20 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 13690 mask 20 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 13690 mask 20 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 13690 mask 20 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 13690 mask 20 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 13690 mask 20 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 13690 mask 20 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 13690 mask 20 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 13690 mask 20 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 13690 mask 20 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 13690 mask 20 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 13690 mask 20 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 13690 mask 20 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 13690 mask 20 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 13690 mask 20 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 13690 mask 20 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 13690 mask 20 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 13690 mask 20 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 13690 mask 20 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 13690 mask 20 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 13690 mask 20 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 13690 mask 20 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 13690 mask 20 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 13690 mask 20 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 13690 mask 20 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 13690 mask 20 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 13690 mask 20 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 13690 mask 20 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 13690 mask 20 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 13690 mask 20 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 13690 mask 20 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 13690 mask 20 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 13690 mask 20 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 13690 mask 20 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 13690 mask 20 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 13690 mask 20 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 13690 mask 20 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 13690 mask 20 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 13690 mask 20 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 13690 mask 20 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 13690 mask 20 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 13690 mask 20 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 13690 mask 20 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 13690 mask 20 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 13690 mask 20 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 13690 mask 20 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 13690 mask 20 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 13690 mask 20 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 13690 mask 20 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 13690 mask 20 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 13690 mask 20 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 13690 mask 21 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 13690 mask 21 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 13690 mask 21 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 13690 mask 21 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 13690 mask 21 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 13690 mask 21 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 13690 mask 21 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 13690 mask 21 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 13690 mask 21 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 13690 mask 21 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 13690 mask 21 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 13690 mask 21 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 13690 mask 21 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 13690 mask 21 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 13690 mask 21 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 13690 mask 21 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 13690 mask 21 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 13690 mask 21 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 13690 mask 21 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 13690 mask 21 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 13690 mask 21 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 13690 mask 21 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 13690 mask 21 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 13690 mask 21 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 13690 mask 21 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 13690 mask 21 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 13690 mask 21 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 13690 mask 21 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 13690 mask 21 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 13690 mask 21 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 13690 mask 21 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 13690 mask 21 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 13690 mask 21 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 13690 mask 21 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 13690 mask 21 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 13690 mask 21 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 13690 mask 21 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 13690 mask 21 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 13690 mask 21 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 13690 mask 21 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 13690 mask 21 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 13690 mask 21 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 13690 mask 21 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 13690 mask 21 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 13690 mask 21 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 13690 mask 21 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 13690 mask 21 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 13690 mask 21 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 13690 mask 22 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 13690 mask 22 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 13690 mask 22 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 13690 mask 22 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 13690 mask 22 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 13690 mask 22 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 13690 mask 22 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 13690 mask 22 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 13690 mask 22 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 13690 mask 22 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 13690 mask 22 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 13690 mask 22 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 13690 mask 22 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 13690 mask 22 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 13690 mask 22 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 13690 mask 22 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 13690 mask 22 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 13690 mask 22 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 13690 mask 22 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 13690 mask 22 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 13690 mask 22 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 13690 mask 22 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 13690 mask 22 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 13690 mask 22 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 13690 mask 22 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 13690 mask 22 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 13690 mask 22 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 13690 mask 22 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 13690 mask 22 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 13690 mask 22 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 13690 mask 22 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 13690 mask 22 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 13690 mask 22 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 13690 mask 22 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 13690 mask 22 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 13690 mask 22 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 13690 mask 22 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 13690 mask 22 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 13690 mask 22 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 13690 mask 22 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 13690 mask 22 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 13690 mask 22 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 13690 mask 23 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 13690 mask 23 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 13690 mask 23 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 13690 mask 23 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 13690 mask 23 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 13690 mask 23 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 13690 mask 23 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 13690 mask 23 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 13690 mask 23 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 13690 mask 23 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 13690 mask 23 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 13690 mask 23 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 13690 mask 23 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 13690 mask 23 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 13690 mask 23 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 13690 mask 23 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 13690 mask 23 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 13690 mask 23 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 13690 mask 23 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 13690 mask 23 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 13690 mask 23 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 13690 mask 23 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 13690 mask 23 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 13690 mask 23 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 13690 mask 23 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 13690 mask 23 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 13690 mask 23 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 13690 mask 23 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 13690 mask 23 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 13690 mask 23 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 13690 mask 23 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 13690 mask 23 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 13690 mask 23 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 13690 mask 23 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 13690 mask 23 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 13690 mask 23 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 13690 mask 24 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 13690 mask 24 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 13690 mask 24 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 13690 mask 24 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 13690 mask 24 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 13690 mask 24 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 13690 mask 24 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 13690 mask 24 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 13690 mask 24 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 13690 mask 24 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 13690 mask 24 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 13690 mask 24 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 13690 mask 24 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 13690 mask 24 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 13690 mask 24 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 13690 mask 24 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 13690 mask 24 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 13690 mask 24 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 13690 mask 24 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 13690 mask 24 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 13690 mask 24 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 13690 mask 24 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 13690 mask 24 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 13690 mask 24 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 13690 mask 24 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 13690 mask 24 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 13690 mask 24 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 13690 mask 24 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 13690 mask 24 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 13690 mask 24 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 13690 mask 24 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 13690 mask 24 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 13690 mask 25 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 13690 mask 25 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 13690 mask 25 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 13690 mask 25 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 13690 mask 25 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 13690 mask 25 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 13690 mask 25 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 13690 mask 25 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 13690 mask 25 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 13690 mask 25 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 13690 mask 25 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 13690 mask 25 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 13690 mask 25 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 13690 mask 25 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 13690 mask 25 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 13690 mask 25 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 13690 mask 25 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 13690 mask 25 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 13690 mask 25 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 13690 mask 25 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 13690 mask 25 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 13690 mask 25 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 13690 mask 25 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 13690 mask 25 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 13690 mask 25 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 13690 mask 25 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 13690 mask 25 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 13690 mask 25 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 13690 mask 25 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 13690 mask 25 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 13690 mask 26 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 13690 mask 26 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 13690 mask 26 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 13690 mask 26 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 13690 mask 26 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 13690 mask 26 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 13690 mask 26 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 13690 mask 26 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 13690 mask 26 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 13690 mask 26 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 13690 mask 26 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 13690 mask 26 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 13690 mask 26 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 13690 mask 26 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 13690 mask 26 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 13690 mask 26 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 13690 mask 26 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 13690 mask 26 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 13690 mask 26 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 13690 mask 26 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 13690 mask 26 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 13690 mask 26 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 13690 mask 26 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 13690 mask 26 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 13690 mask 27 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 13690 mask 27 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 13690 mask 27 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 13690 mask 27 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 13690 mask 27 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 13690 mask 27 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 13690 mask 27 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 13690 mask 27 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 13690 mask 27 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 13690 mask 27 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 13690 mask 27 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 13690 mask 27 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 13690 mask 27 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 13690 mask 27 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 13690 mask 27 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 13690 mask 27 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 13690 mask 27 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 13690 mask 27 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 13690 mask 27 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 13690 mask 27 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 13690 mask 27 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 13690 mask 27 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 13690 mask 27 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 13690 mask 27 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 13690 mask 28 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 13690 mask 28 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 13690 mask 28 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 13690 mask 28 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 13690 mask 28 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 13690 mask 28 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 13690 mask 28 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 13690 mask 28 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 13690 mask 28 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 13690 mask 28 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 13690 mask 28 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 13690 mask 28 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 13690 mask 28 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 13690 mask 28 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 13690 mask 28 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 13690 mask 28 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 13690 mask 28 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 13690 mask 28 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 13690 mask 28 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 13690 mask 28 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 13690 mask 29 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 13690 mask 29 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 13690 mask 29 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 13690 mask 29 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 13690 mask 29 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 13690 mask 29 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 13690 mask 29 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 13690 mask 29 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 13690 mask 29 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 13690 mask 29 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 13690 mask 29 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 13690 mask 29 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 13690 mask 29 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 13690 mask 29 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 13690 mask 29 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 13690 mask 29 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 13690 mask 29 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 13690 mask 29 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 13690 mask 30 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 13690 mask 30 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 13690 mask 30 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 13690 mask 30 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 13690 mask 30 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 13690 mask 30 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 13690 mask 30 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 13690 mask 30 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 13690 mask 30 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 13690 mask 30 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 13690 mask 30 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 13690 mask 30 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 13690 mask 30 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 13690 mask 30 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 13690 mask 30 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 13690 mask 30 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 13690 mask 30 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 13690 mask 30 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 13690 mask 31 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 13690 mask 31 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 13690 mask 31 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 13690 mask 31 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 13690 mask 31 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 13690 mask 31 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 13690 mask 31 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 13690 mask 31 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 13690 mask 31 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 13690 mask 31 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 13690 mask 31 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 13690 mask 31 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 13690 mask 31 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 13690 mask 31 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 13690 mask 32 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 13690 mask 32 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 13690 mask 32 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 13690 mask 32 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 13690 mask 32 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 13690 mask 32 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 13690 mask 32 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 13690 mask 32 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 13690 mask 32 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 13690 mask 32 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 13690 mask 32 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 13690 mask 32 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 13690 mask 32 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 13690 mask 32 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 13690 mask 33 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 13690 mask 33 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 13690 mask 33 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 13690 mask 33 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 13690 mask 33 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 13690 mask 33 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 13690 mask 33 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 13690 mask 33 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 13690 mask 33 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 13690 mask 33 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 13690 mask 33 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 13690 mask 33 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 13690 mask 34 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 13690 mask 34 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 13690 mask 34 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 13690 mask 34 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 13690 mask 34 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 13690 mask 34 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 13690 mask 34 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 13690 mask 34 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 13690 mask 34 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 13690 mask 34 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 13690 mask 34 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 13690 mask 34 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 13690 mask 35 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 13690 mask 35 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 13690 mask 35 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 13690 mask 35 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 13690 mask 35 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 13690 mask 35 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 13690 mask 35 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 13690 mask 35 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 13690 mask 35 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 13690 mask 35 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 13690 mask 35 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 13690 mask 35 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 13690 mask 36 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 13690 mask 36 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 13690 mask 36 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 13690 mask 36 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 13690 mask 36 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 13690 mask 36 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 13690 mask 36 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 13690 mask 36 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 13690 mask 37 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 13690 mask 37 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 13690 mask 37 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 13690 mask 37 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 13690 mask 37 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 13690 mask 37 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 13690 mask 37 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 13690 mask 37 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 13690 mask 37 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 13690 mask 37 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 13690 mask 38 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 13690 mask 38 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 13690 mask 38 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 13690 mask 38 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 13690 mask 38 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 13690 mask 38 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 13690 mask 38 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 13690 mask 38 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 13690 mask 39 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 13690 mask 39 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 13690 mask 39 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 13690 mask 39 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 13690 mask 39 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 13690 mask 39 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 13690 mask 39 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 13690 mask 39 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 13690 mask 40 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 13690 mask 40 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 13690 mask 40 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 13690 mask 40 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 13690 mask 40 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 13690 mask 40 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 13690 mask 41 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 13690 mask 41 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 13690 mask 41 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 13690 mask 41 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 13690 mask 41 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 13690 mask 41 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 13690 mask 41 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 13690 mask 41 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 13690 mask 42 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 13690 mask 42 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 13690 mask 42 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 13690 mask 42 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 13690 mask 42 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 13690 mask 42 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 13690 mask 43 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 13690 mask 43 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 13690 mask 43 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 13690 mask 43 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 13690 mask 43 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 13690 mask 43 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 13690 mask 44 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 13690 mask 44 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 13690 mask 44 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 13690 mask 44 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z375 : State := eval% ((advance 13690 mask 45 z374).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step374 : advance 13690 mask 45 z374 = some z375 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z376 : State := eval% ((advance 13690 mask 45 z375).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step375 : advance 13690 mask 45 z375 = some z376 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z377 : State := eval% ((advance 13690 mask 45 z376).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step376 : advance 13690 mask 45 z376 = some z377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 : State := eval% ((advance 13690 mask 46 z377).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step377 : advance 13690 mask 46 z377 = some z378 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 : State := eval% ((advance 13690 mask 46 z378).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step378 : advance 13690 mask 46 z378 = some z379 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z380 : State := eval% ((advance 13690 mask 47 z379).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step379 : advance 13690 mask 47 z379 = some z380 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z381 : State := eval% ((advance 13690 mask 47 z380).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step380 : advance 13690 mask 47 z380 = some z381 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z382 : State := eval% ((advance 13690 mask 48 z381).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step381 : advance 13690 mask 48 z381 = some z382 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z383 : State := eval% ((advance 13690 mask 48 z382).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step382 : advance 13690 mask 48 z382 = some z383 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z384 : State := eval% ((advance 13690 mask 48 z383).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step383 : advance 13690 mask 48 z383 = some z384 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z385 : State := eval% ((advance 13690 mask 49 z384).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step384 : advance 13690 mask 49 z384 = some z385 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z386 : State := eval% ((advance 13690 mask 50 z385).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step385 : advance 13690 mask 50 z385 = some z386 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z387 : State := eval% ((advance 13690 mask 50 z386).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step386 : advance 13690 mask 50 z386 = some z387 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z388 : State := eval% ((advance 13690 mask 51 z387).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step387 : advance 13690 mask 51 z387 = some z388 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z389 : State := eval% ((advance 13690 mask 51 z388).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step388 : advance 13690 mask 51 z388 = some z389 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z390 : State := eval% ((advance 13690 mask 52 z389).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step389 : advance 13690 mask 52 z389 = some z390 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z391 : State := eval% ((advance 13690 mask 52 z390).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step390 : advance 13690 mask 52 z390 = some z391 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 : State := eval% ((advance 13690 mask 53 z391).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step391 : advance 13690 mask 53 z391 = some z392 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 : State := eval% ((advance 13690 mask 54 z392).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step392 : advance 13690 mask 54 z392 = some z393 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z394 : State := eval% ((advance 13690 mask 54 z393).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step393 : advance 13690 mask 54 z393 = some z394 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z395 : State := eval% ((advance 13690 mask 55 z394).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step394 : advance 13690 mask 55 z394 = some z395 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z396 : State := eval% ((advance 13690 mask 56 z395).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step395 : advance 13690 mask 56 z395 = some z396 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z397 : State := eval% ((advance 13690 mask 57 z396).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step396 : advance 13690 mask 57 z396 = some z397 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z398 : State := eval% ((advance 13690 mask 57 z397).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step397 : advance 13690 mask 57 z397 = some z398 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z399 : State := eval% ((advance 13690 mask 58 z398).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step398 : advance 13690 mask 58 z398 = some z399 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 : State := eval% ((advance 13690 mask 59 z399).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step399 : advance 13690 mask 59 z399 = some z400 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z401 : State := eval% ((advance 13690 mask 60 z400).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step400 : advance 13690 mask 60 z400 = some z401 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z402 : State := eval% ((advance 13690 mask 61 z401).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step401 : advance 13690 mask 61 z401 = some z402 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z403 : State := eval% ((advance 13690 mask 62 z402).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step402 : advance 13690 mask 62 z402 = some z403 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z404 : State := eval% ((advance 13690 mask 63 z403).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step403 : advance 13690 mask 63 z403 = some z404 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z405 : State := eval% ((advance 13690 mask 64 z404).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step404 : advance 13690 mask 64 z404 = some z405 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z406 : State := eval% ((advance 13690 mask 65 z405).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step405 : advance 13690 mask 65 z405 = some z406 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z407 : State := eval% ((advance 13690 mask 67 z406).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step406 : advance 13690 mask 67 z406 = some z407 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 : State := eval% ((advance 13690 mask 68 z407).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step407 : advance 13690 mask 68 z407 = some z408 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z409 : State := eval% ((advance 13690 mask 69 z408).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step408 : advance 13690 mask 69 z408 = some z409 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 : State := eval% ((advance 13690 mask 71 z409).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step409 : advance 13690 mask 71 z409 = some z410 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z411 : State := eval% ((advance 13690 mask 72 z410).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step410 : advance 13690 mask 72 z410 = some z411 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z412 : State := eval% ((advance 13690 mask 74 z411).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step411 : advance 13690 mask 74 z411 = some z412 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 : State := eval% ((advance 13690 mask 76 z412).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step412 : advance 13690 mask 76 z412 = some z413 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z414 : State := eval% ((advance 13690 mask 78 z413).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step413 : advance 13690 mask 78 z413 = some z414 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z415 : State := eval% ((advance 13690 mask 80 z414).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step414 : advance 13690 mask 80 z414 = some z415 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z416 : State := eval% ((advance 13690 mask 82 z415).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step415 : advance 13690 mask 82 z415 = some z416 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z417 : State := eval% ((advance 13690 mask 85 z416).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step416 : advance 13690 mask 85 z416 = some z417 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z418 : State := eval% ((advance 13690 mask 87 z417).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step417 : advance 13690 mask 87 z417 = some z418 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z419 : State := eval% ((advance 13690 mask 90 z418).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step418 : advance 13690 mask 90 z418 = some z419 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z420 : State := eval% ((advance 13690 mask 94 z419).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step419 : advance 13690 mask 94 z419 = some z420 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z421 : State := eval% ((advance 13690 mask 97 z420).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step420 : advance 13690 mask 97 z420 = some z421 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z422 : State := eval% ((advance 13690 mask 102 z421).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step421 : advance 13690 mask 102 z421 = some z422 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z423 : State := eval% ((advance 13690 mask 106 z422).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step422 : advance 13690 mask 106 z422 = some z423 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z424 : State := eval% ((advance 13690 mask 112 z423).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step423 : advance 13690 mask 112 z423 = some z424 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z425 : State := eval% ((advance 13690 mask 118 z424).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step424 : advance 13690 mask 118 z424 = some z425 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z426 : State := eval% ((advance 13690 mask 126 z425).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step425 : advance 13690 mask 126 z425 = some z426 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z427 : State := eval% ((advance 13690 mask 135 z426).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step426 : advance 13690 mask 135 z426 = some z427 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z428 : State := eval% ((advance 13690 mask 147 z427).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step427 : advance 13690 mask 147 z427 = some z428 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z429 : State := eval% ((advance 13690 mask 162 z428).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step428 : advance 13690 mask 162 z428 = some z429 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z430 : State := eval% ((advance 13690 mask 183 z429).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step429 : advance 13690 mask 183 z429 = some z430 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z431 : State := eval% ((advance 13690 mask 213 z430).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step430 : advance 13690 mask 213 z430 = some z431 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z432 : State := eval% ((advance 13690 mask 265 z431).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step431 : advance 13690 mask 265 z431 = some z432 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z433 : State := eval% ((advance 13690 mask 381 z432).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step432 : advance 13690 mask 381 z432 = some z433 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z434 : State := eval% ((advance 13690 mask 228 z433).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step433 : advance 13690 mask 228 z433 = some z434 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 13690 mask 1 z434 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 37 37 167 P 14023 ops=true :=
  PivotSteps.verify_of_pass 10 37 37 167 P 14023 ops (by decide) (by decide) mask maskEq initialWord initialEq
    (PivotSteps.append 13690 mask 16 14007 z0 z1 step0 (PivotSteps.append 13690 mask 16 13991 z1 z2 step1 (PivotSteps.append 13690 mask 16 13975 z2 z3 step2 (PivotSteps.append 13690 mask 16 13959 z3 z4 step3 (PivotSteps.append 13690 mask 16 13943 z4 z5 step4 (PivotSteps.append 13690 mask 16 13927 z5 z6 step5 (PivotSteps.append 13690 mask 16 13911 z6 z7 step6 (PivotSteps.append 13690 mask 16 13895 z7 z8 step7 (PivotSteps.append 13690 mask 16 13879 z8 z9 step8 (PivotSteps.append 13690 mask 16 13863 z9 z10 step9 (PivotSteps.append 13690 mask 16 13847 z10 z11 step10 (PivotSteps.append 13690 mask 16 13831 z11 z12 step11 (PivotSteps.append 13690 mask 16 13815 z12 z13 step12 (PivotSteps.append 13690 mask 16 13799 z13 z14 step13 (PivotSteps.append 13690 mask 16 13783 z14 z15 step14 (PivotSteps.append 13690 mask 16 13767 z15 z16 step15 (PivotSteps.append 13690 mask 16 13751 z16 z17 step16 (PivotSteps.append 13690 mask 16 13735 z17 z18 step17 (PivotSteps.append 13690 mask 16 13719 z18 z19 step18 (PivotSteps.append 13690 mask 16 13703 z19 z20 step19 (PivotSteps.append 13690 mask 16 13687 z20 z21 step20 (PivotSteps.append 13690 mask 17 13670 z21 z22 step21 (PivotSteps.append 13690 mask 17 13653 z22 z23 step22 (PivotSteps.append 13690 mask 17 13636 z23 z24 step23 (PivotSteps.append 13690 mask 17 13619 z24 z25 step24 (PivotSteps.append 13690 mask 17 13602 z25 z26 step25 (PivotSteps.append 13690 mask 17 13585 z26 z27 step26 (PivotSteps.append 13690 mask 17 13568 z27 z28 step27 (PivotSteps.append 13690 mask 17 13551 z28 z29 step28 (PivotSteps.append 13690 mask 17 13534 z29 z30 step29 (PivotSteps.append 13690 mask 17 13517 z30 z31 step30 (PivotSteps.append 13690 mask 17 13500 z31 z32 step31 (PivotSteps.append 13690 mask 17 13483 z32 z33 step32 (PivotSteps.append 13690 mask 17 13466 z33 z34 step33 (PivotSteps.append 13690 mask 17 13449 z34 z35 step34 (PivotSteps.append 13690 mask 17 13432 z35 z36 step35 (PivotSteps.append 13690 mask 17 13415 z36 z37 step36 (PivotSteps.append 13690 mask 17 13398 z37 z38 step37 (PivotSteps.append 13690 mask 17 13381 z38 z39 step38 (PivotSteps.append 13690 mask 17 13364 z39 z40 step39 (PivotSteps.append 13690 mask 17 13347 z40 z41 step40 (PivotSteps.append 13690 mask 17 13330 z41 z42 step41 (PivotSteps.append 13690 mask 17 13313 z42 z43 step42 (PivotSteps.append 13690 mask 17 13296 z43 z44 step43 (PivotSteps.append 13690 mask 17 13279 z44 z45 step44 (PivotSteps.append 13690 mask 17 13262 z45 z46 step45 (PivotSteps.append 13690 mask 17 13245 z46 z47 step46 (PivotSteps.append 13690 mask 17 13228 z47 z48 step47 (PivotSteps.append 13690 mask 17 13211 z48 z49 step48 (PivotSteps.append 13690 mask 17 13194 z49 z50 step49 (PivotSteps.append 13690 mask 17 13177 z50 z51 step50 (PivotSteps.append 13690 mask 17 13160 z51 z52 step51 (PivotSteps.append 13690 mask 17 13143 z52 z53 step52 (PivotSteps.append 13690 mask 17 13126 z53 z54 step53 (PivotSteps.append 13690 mask 17 13109 z54 z55 step54 (PivotSteps.append 13690 mask 17 13092 z55 z56 step55 (PivotSteps.append 13690 mask 17 13075 z56 z57 step56 (PivotSteps.append 13690 mask 17 13058 z57 z58 step57 (PivotSteps.append 13690 mask 17 13041 z58 z59 step58 (PivotSteps.append 13690 mask 17 13024 z59 z60 step59 (PivotSteps.append 13690 mask 17 13007 z60 z61 step60 (PivotSteps.append 13690 mask 17 12990 z61 z62 step61 (PivotSteps.append 13690 mask 17 12973 z62 z63 step62 (PivotSteps.append 13690 mask 17 12956 z63 z64 step63 (PivotSteps.append 13690 mask 17 12939 z64 z65 step64 (PivotSteps.append 13690 mask 17 12922 z65 z66 step65 (PivotSteps.append 13690 mask 18 12904 z66 z67 step66 (PivotSteps.append 13690 mask 18 12886 z67 z68 step67 (PivotSteps.append 13690 mask 18 12868 z68 z69 step68 (PivotSteps.append 13690 mask 18 12850 z69 z70 step69 (PivotSteps.append 13690 mask 18 12832 z70 z71 step70 (PivotSteps.append 13690 mask 18 12814 z71 z72 step71 (PivotSteps.append 13690 mask 18 12796 z72 z73 step72 (PivotSteps.append 13690 mask 18 12778 z73 z74 step73 (PivotSteps.append 13690 mask 18 12760 z74 z75 step74 (PivotSteps.append 13690 mask 18 12742 z75 z76 step75 (PivotSteps.append 13690 mask 18 12724 z76 z77 step76 (PivotSteps.append 13690 mask 18 12706 z77 z78 step77 (PivotSteps.append 13690 mask 18 12688 z78 z79 step78 (PivotSteps.append 13690 mask 18 12670 z79 z80 step79 (PivotSteps.append 13690 mask 18 12652 z80 z81 step80 (PivotSteps.append 13690 mask 18 12634 z81 z82 step81 (PivotSteps.append 13690 mask 18 12616 z82 z83 step82 (PivotSteps.append 13690 mask 18 12598 z83 z84 step83 (PivotSteps.append 13690 mask 18 12580 z84 z85 step84 (PivotSteps.append 13690 mask 18 12562 z85 z86 step85 (PivotSteps.append 13690 mask 18 12544 z86 z87 step86 (PivotSteps.append 13690 mask 18 12526 z87 z88 step87 (PivotSteps.append 13690 mask 18 12508 z88 z89 step88 (PivotSteps.append 13690 mask 18 12490 z89 z90 step89 (PivotSteps.append 13690 mask 18 12472 z90 z91 step90 (PivotSteps.append 13690 mask 18 12454 z91 z92 step91 (PivotSteps.append 13690 mask 18 12436 z92 z93 step92 (PivotSteps.append 13690 mask 18 12418 z93 z94 step93 (PivotSteps.append 13690 mask 18 12400 z94 z95 step94 (PivotSteps.append 13690 mask 18 12382 z95 z96 step95 (PivotSteps.append 13690 mask 18 12364 z96 z97 step96 (PivotSteps.append 13690 mask 18 12346 z97 z98 step97 (PivotSteps.append 13690 mask 18 12328 z98 z99 step98 (PivotSteps.append 13690 mask 18 12310 z99 z100 step99 (PivotSteps.append 13690 mask 18 12292 z100 z101 step100 (PivotSteps.append 13690 mask 18 12274 z101 z102 step101 (PivotSteps.append 13690 mask 18 12256 z102 z103 step102 (PivotSteps.append 13690 mask 18 12238 z103 z104 step103 (PivotSteps.append 13690 mask 19 12219 z104 z105 step104 (PivotSteps.append 13690 mask 19 12200 z105 z106 step105 (PivotSteps.append 13690 mask 19 12181 z106 z107 step106 (PivotSteps.append 13690 mask 19 12162 z107 z108 step107 (PivotSteps.append 13690 mask 19 12143 z108 z109 step108 (PivotSteps.append 13690 mask 19 12124 z109 z110 step109 (PivotSteps.append 13690 mask 19 12105 z110 z111 step110 (PivotSteps.append 13690 mask 19 12086 z111 z112 step111 (PivotSteps.append 13690 mask 19 12067 z112 z113 step112 (PivotSteps.append 13690 mask 19 12048 z113 z114 step113 (PivotSteps.append 13690 mask 19 12029 z114 z115 step114 (PivotSteps.append 13690 mask 19 12010 z115 z116 step115 (PivotSteps.append 13690 mask 19 11991 z116 z117 step116 (PivotSteps.append 13690 mask 19 11972 z117 z118 step117 (PivotSteps.append 13690 mask 19 11953 z118 z119 step118 (PivotSteps.append 13690 mask 19 11934 z119 z120 step119 (PivotSteps.append 13690 mask 19 11915 z120 z121 step120 (PivotSteps.append 13690 mask 19 11896 z121 z122 step121 (PivotSteps.append 13690 mask 19 11877 z122 z123 step122 (PivotSteps.append 13690 mask 19 11858 z123 z124 step123 (PivotSteps.append 13690 mask 19 11839 z124 z125 step124 (PivotSteps.append 13690 mask 19 11820 z125 z126 step125 (PivotSteps.append 13690 mask 19 11801 z126 z127 step126 (PivotSteps.append 13690 mask 19 11782 z127 z128 step127 (PivotSteps.append 13690 mask 19 11763 z128 z129 step128 (PivotSteps.append 13690 mask 19 11744 z129 z130 step129 (PivotSteps.append 13690 mask 19 11725 z130 z131 step130 (PivotSteps.append 13690 mask 19 11706 z131 z132 step131 (PivotSteps.append 13690 mask 19 11687 z132 z133 step132 (PivotSteps.append 13690 mask 19 11668 z133 z134 step133 (PivotSteps.append 13690 mask 19 11649 z134 z135 step134 (PivotSteps.append 13690 mask 19 11630 z135 z136 step135 (PivotSteps.append 13690 mask 20 11610 z136 z137 step136 (PivotSteps.append 13690 mask 20 11590 z137 z138 step137 (PivotSteps.append 13690 mask 20 11570 z138 z139 step138 (PivotSteps.append 13690 mask 20 11550 z139 z140 step139 (PivotSteps.append 13690 mask 20 11530 z140 z141 step140 (PivotSteps.append 13690 mask 20 11510 z141 z142 step141 (PivotSteps.append 13690 mask 20 11490 z142 z143 step142 (PivotSteps.append 13690 mask 20 11470 z143 z144 step143 (PivotSteps.append 13690 mask 20 11450 z144 z145 step144 (PivotSteps.append 13690 mask 20 11430 z145 z146 step145 (PivotSteps.append 13690 mask 20 11410 z146 z147 step146 (PivotSteps.append 13690 mask 20 11390 z147 z148 step147 (PivotSteps.append 13690 mask 20 11370 z148 z149 step148 (PivotSteps.append 13690 mask 20 11350 z149 z150 step149 (PivotSteps.append 13690 mask 20 11330 z150 z151 step150 (PivotSteps.append 13690 mask 20 11310 z151 z152 step151 (PivotSteps.append 13690 mask 20 11290 z152 z153 step152 (PivotSteps.append 13690 mask 20 11270 z153 z154 step153 (PivotSteps.append 13690 mask 20 11250 z154 z155 step154 (PivotSteps.append 13690 mask 20 11230 z155 z156 step155 (PivotSteps.append 13690 mask 20 11210 z156 z157 step156 (PivotSteps.append 13690 mask 20 11190 z157 z158 step157 (PivotSteps.append 13690 mask 20 11170 z158 z159 step158 (PivotSteps.append 13690 mask 20 11150 z159 z160 step159 (PivotSteps.append 13690 mask 20 11130 z160 z161 step160 (PivotSteps.append 13690 mask 20 11110 z161 z162 step161 (PivotSteps.append 13690 mask 20 11090 z162 z163 step162 (PivotSteps.append 13690 mask 20 11070 z163 z164 step163 (PivotSteps.append 13690 mask 21 11049 z164 z165 step164 (PivotSteps.append 13690 mask 21 11028 z165 z166 step165 (PivotSteps.append 13690 mask 21 11007 z166 z167 step166 (PivotSteps.append 13690 mask 21 10986 z167 z168 step167 (PivotSteps.append 13690 mask 21 10965 z168 z169 step168 (PivotSteps.append 13690 mask 21 10944 z169 z170 step169 (PivotSteps.append 13690 mask 21 10923 z170 z171 step170 (PivotSteps.append 13690 mask 21 10902 z171 z172 step171 (PivotSteps.append 13690 mask 21 10881 z172 z173 step172 (PivotSteps.append 13690 mask 21 10860 z173 z174 step173 (PivotSteps.append 13690 mask 21 10839 z174 z175 step174 (PivotSteps.append 13690 mask 21 10818 z175 z176 step175 (PivotSteps.append 13690 mask 21 10797 z176 z177 step176 (PivotSteps.append 13690 mask 21 10776 z177 z178 step177 (PivotSteps.append 13690 mask 21 10755 z178 z179 step178 (PivotSteps.append 13690 mask 21 10734 z179 z180 step179 (PivotSteps.append 13690 mask 21 10713 z180 z181 step180 (PivotSteps.append 13690 mask 21 10692 z181 z182 step181 (PivotSteps.append 13690 mask 21 10671 z182 z183 step182 (PivotSteps.append 13690 mask 21 10650 z183 z184 step183 (PivotSteps.append 13690 mask 21 10629 z184 z185 step184 (PivotSteps.append 13690 mask 21 10608 z185 z186 step185 (PivotSteps.append 13690 mask 21 10587 z186 z187 step186 (PivotSteps.append 13690 mask 21 10566 z187 z188 step187 (PivotSteps.append 13690 mask 22 10544 z188 z189 step188 (PivotSteps.append 13690 mask 22 10522 z189 z190 step189 (PivotSteps.append 13690 mask 22 10500 z190 z191 step190 (PivotSteps.append 13690 mask 22 10478 z191 z192 step191 (PivotSteps.append 13690 mask 22 10456 z192 z193 step192 (PivotSteps.append 13690 mask 22 10434 z193 z194 step193 (PivotSteps.append 13690 mask 22 10412 z194 z195 step194 (PivotSteps.append 13690 mask 22 10390 z195 z196 step195 (PivotSteps.append 13690 mask 22 10368 z196 z197 step196 (PivotSteps.append 13690 mask 22 10346 z197 z198 step197 (PivotSteps.append 13690 mask 22 10324 z198 z199 step198 (PivotSteps.append 13690 mask 22 10302 z199 z200 step199 (PivotSteps.append 13690 mask 22 10280 z200 z201 step200 (PivotSteps.append 13690 mask 22 10258 z201 z202 step201 (PivotSteps.append 13690 mask 22 10236 z202 z203 step202 (PivotSteps.append 13690 mask 22 10214 z203 z204 step203 (PivotSteps.append 13690 mask 22 10192 z204 z205 step204 (PivotSteps.append 13690 mask 22 10170 z205 z206 step205 (PivotSteps.append 13690 mask 22 10148 z206 z207 step206 (PivotSteps.append 13690 mask 22 10126 z207 z208 step207 (PivotSteps.append 13690 mask 22 10104 z208 z209 step208 (PivotSteps.append 13690 mask 23 10081 z209 z210 step209 (PivotSteps.append 13690 mask 23 10058 z210 z211 step210 (PivotSteps.append 13690 mask 23 10035 z211 z212 step211 (PivotSteps.append 13690 mask 23 10012 z212 z213 step212 (PivotSteps.append 13690 mask 23 9989 z213 z214 step213 (PivotSteps.append 13690 mask 23 9966 z214 z215 step214 (PivotSteps.append 13690 mask 23 9943 z215 z216 step215 (PivotSteps.append 13690 mask 23 9920 z216 z217 step216 (PivotSteps.append 13690 mask 23 9897 z217 z218 step217 (PivotSteps.append 13690 mask 23 9874 z218 z219 step218 (PivotSteps.append 13690 mask 23 9851 z219 z220 step219 (PivotSteps.append 13690 mask 23 9828 z220 z221 step220 (PivotSteps.append 13690 mask 23 9805 z221 z222 step221 (PivotSteps.append 13690 mask 23 9782 z222 z223 step222 (PivotSteps.append 13690 mask 23 9759 z223 z224 step223 (PivotSteps.append 13690 mask 23 9736 z224 z225 step224 (PivotSteps.append 13690 mask 23 9713 z225 z226 step225 (PivotSteps.append 13690 mask 23 9690 z226 z227 step226 (PivotSteps.append 13690 mask 24 9666 z227 z228 step227 (PivotSteps.append 13690 mask 24 9642 z228 z229 step228 (PivotSteps.append 13690 mask 24 9618 z229 z230 step229 (PivotSteps.append 13690 mask 24 9594 z230 z231 step230 (PivotSteps.append 13690 mask 24 9570 z231 z232 step231 (PivotSteps.append 13690 mask 24 9546 z232 z233 step232 (PivotSteps.append 13690 mask 24 9522 z233 z234 step233 (PivotSteps.append 13690 mask 24 9498 z234 z235 step234 (PivotSteps.append 13690 mask 24 9474 z235 z236 step235 (PivotSteps.append 13690 mask 24 9450 z236 z237 step236 (PivotSteps.append 13690 mask 24 9426 z237 z238 step237 (PivotSteps.append 13690 mask 24 9402 z238 z239 step238 (PivotSteps.append 13690 mask 24 9378 z239 z240 step239 (PivotSteps.append 13690 mask 24 9354 z240 z241 step240 (PivotSteps.append 13690 mask 24 9330 z241 z242 step241 (PivotSteps.append 13690 mask 24 9306 z242 z243 step242 (PivotSteps.append 13690 mask 25 9281 z243 z244 step243 (PivotSteps.append 13690 mask 25 9256 z244 z245 step244 (PivotSteps.append 13690 mask 25 9231 z245 z246 step245 (PivotSteps.append 13690 mask 25 9206 z246 z247 step246 (PivotSteps.append 13690 mask 25 9181 z247 z248 step247 (PivotSteps.append 13690 mask 25 9156 z248 z249 step248 (PivotSteps.append 13690 mask 25 9131 z249 z250 step249 (PivotSteps.append 13690 mask 25 9106 z250 z251 step250 (PivotSteps.append 13690 mask 25 9081 z251 z252 step251 (PivotSteps.append 13690 mask 25 9056 z252 z253 step252 (PivotSteps.append 13690 mask 25 9031 z253 z254 step253 (PivotSteps.append 13690 mask 25 9006 z254 z255 step254 (PivotSteps.append 13690 mask 25 8981 z255 z256 step255 (PivotSteps.append 13690 mask 25 8956 z256 z257 step256 (PivotSteps.append 13690 mask 25 8931 z257 z258 step257 (PivotSteps.append 13690 mask 26 8905 z258 z259 step258 (PivotSteps.append 13690 mask 26 8879 z259 z260 step259 (PivotSteps.append 13690 mask 26 8853 z260 z261 step260 (PivotSteps.append 13690 mask 26 8827 z261 z262 step261 (PivotSteps.append 13690 mask 26 8801 z262 z263 step262 (PivotSteps.append 13690 mask 26 8775 z263 z264 step263 (PivotSteps.append 13690 mask 26 8749 z264 z265 step264 (PivotSteps.append 13690 mask 26 8723 z265 z266 step265 (PivotSteps.append 13690 mask 26 8697 z266 z267 step266 (PivotSteps.append 13690 mask 26 8671 z267 z268 step267 (PivotSteps.append 13690 mask 26 8645 z268 z269 step268 (PivotSteps.append 13690 mask 26 8619 z269 z270 step269 (PivotSteps.append 13690 mask 27 8592 z270 z271 step270 (PivotSteps.append 13690 mask 27 8565 z271 z272 step271 (PivotSteps.append 13690 mask 27 8538 z272 z273 step272 (PivotSteps.append 13690 mask 27 8511 z273 z274 step273 (PivotSteps.append 13690 mask 27 8484 z274 z275 step274 (PivotSteps.append 13690 mask 27 8457 z275 z276 step275 (PivotSteps.append 13690 mask 27 8430 z276 z277 step276 (PivotSteps.append 13690 mask 27 8403 z277 z278 step277 (PivotSteps.append 13690 mask 27 8376 z278 z279 step278 (PivotSteps.append 13690 mask 27 8349 z279 z280 step279 (PivotSteps.append 13690 mask 27 8322 z280 z281 step280 (PivotSteps.append 13690 mask 27 8295 z281 z282 step281 (PivotSteps.append 13690 mask 28 8267 z282 z283 step282 (PivotSteps.append 13690 mask 28 8239 z283 z284 step283 (PivotSteps.append 13690 mask 28 8211 z284 z285 step284 (PivotSteps.append 13690 mask 28 8183 z285 z286 step285 (PivotSteps.append 13690 mask 28 8155 z286 z287 step286 (PivotSteps.append 13690 mask 28 8127 z287 z288 step287 (PivotSteps.append 13690 mask 28 8099 z288 z289 step288 (PivotSteps.append 13690 mask 28 8071 z289 z290 step289 (PivotSteps.append 13690 mask 28 8043 z290 z291 step290 (PivotSteps.append 13690 mask 28 8015 z291 z292 step291 (PivotSteps.append 13690 mask 29 7986 z292 z293 step292 (PivotSteps.append 13690 mask 29 7957 z293 z294 step293 (PivotSteps.append 13690 mask 29 7928 z294 z295 step294 (PivotSteps.append 13690 mask 29 7899 z295 z296 step295 (PivotSteps.append 13690 mask 29 7870 z296 z297 step296 (PivotSteps.append 13690 mask 29 7841 z297 z298 step297 (PivotSteps.append 13690 mask 29 7812 z298 z299 step298 (PivotSteps.append 13690 mask 29 7783 z299 z300 step299 (PivotSteps.append 13690 mask 29 7754 z300 z301 step300 (PivotSteps.append 13690 mask 30 7724 z301 z302 step301 (PivotSteps.append 13690 mask 30 7694 z302 z303 step302 (PivotSteps.append 13690 mask 30 7664 z303 z304 step303 (PivotSteps.append 13690 mask 30 7634 z304 z305 step304 (PivotSteps.append 13690 mask 30 7604 z305 z306 step305 (PivotSteps.append 13690 mask 30 7574 z306 z307 step306 (PivotSteps.append 13690 mask 30 7544 z307 z308 step307 (PivotSteps.append 13690 mask 30 7514 z308 z309 step308 (PivotSteps.append 13690 mask 30 7484 z309 z310 step309 (PivotSteps.append 13690 mask 31 7453 z310 z311 step310 (PivotSteps.append 13690 mask 31 7422 z311 z312 step311 (PivotSteps.append 13690 mask 31 7391 z312 z313 step312 (PivotSteps.append 13690 mask 31 7360 z313 z314 step313 (PivotSteps.append 13690 mask 31 7329 z314 z315 step314 (PivotSteps.append 13690 mask 31 7298 z315 z316 step315 (PivotSteps.append 13690 mask 31 7267 z316 z317 step316 (PivotSteps.append 13690 mask 32 7235 z317 z318 step317 (PivotSteps.append 13690 mask 32 7203 z318 z319 step318 (PivotSteps.append 13690 mask 32 7171 z319 z320 step319 (PivotSteps.append 13690 mask 32 7139 z320 z321 step320 (PivotSteps.append 13690 mask 32 7107 z321 z322 step321 (PivotSteps.append 13690 mask 32 7075 z322 z323 step322 (PivotSteps.append 13690 mask 32 7043 z323 z324 step323 (PivotSteps.append 13690 mask 33 7010 z324 z325 step324 (PivotSteps.append 13690 mask 33 6977 z325 z326 step325 (PivotSteps.append 13690 mask 33 6944 z326 z327 step326 (PivotSteps.append 13690 mask 33 6911 z327 z328 step327 (PivotSteps.append 13690 mask 33 6878 z328 z329 step328 (PivotSteps.append 13690 mask 33 6845 z329 z330 step329 (PivotSteps.append 13690 mask 34 6811 z330 z331 step330 (PivotSteps.append 13690 mask 34 6777 z331 z332 step331 (PivotSteps.append 13690 mask 34 6743 z332 z333 step332 (PivotSteps.append 13690 mask 34 6709 z333 z334 step333 (PivotSteps.append 13690 mask 34 6675 z334 z335 step334 (PivotSteps.append 13690 mask 34 6641 z335 z336 step335 (PivotSteps.append 13690 mask 35 6606 z336 z337 step336 (PivotSteps.append 13690 mask 35 6571 z337 z338 step337 (PivotSteps.append 13690 mask 35 6536 z338 z339 step338 (PivotSteps.append 13690 mask 35 6501 z339 z340 step339 (PivotSteps.append 13690 mask 35 6466 z340 z341 step340 (PivotSteps.append 13690 mask 35 6431 z341 z342 step341 (PivotSteps.append 13690 mask 36 6395 z342 z343 step342 (PivotSteps.append 13690 mask 36 6359 z343 z344 step343 (PivotSteps.append 13690 mask 36 6323 z344 z345 step344 (PivotSteps.append 13690 mask 36 6287 z345 z346 step345 (PivotSteps.append 13690 mask 37 6250 z346 z347 step346 (PivotSteps.append 13690 mask 37 6213 z347 z348 step347 (PivotSteps.append 13690 mask 37 6176 z348 z349 step348 (PivotSteps.append 13690 mask 37 6139 z349 z350 step349 (PivotSteps.append 13690 mask 37 6102 z350 z351 step350 (PivotSteps.append 13690 mask 38 6064 z351 z352 step351 (PivotSteps.append 13690 mask 38 6026 z352 z353 step352 (PivotSteps.append 13690 mask 38 5988 z353 z354 step353 (PivotSteps.append 13690 mask 38 5950 z354 z355 step354 (PivotSteps.append 13690 mask 39 5911 z355 z356 step355 (PivotSteps.append 13690 mask 39 5872 z356 z357 step356 (PivotSteps.append 13690 mask 39 5833 z357 z358 step357 (PivotSteps.append 13690 mask 39 5794 z358 z359 step358 (PivotSteps.append 13690 mask 40 5754 z359 z360 step359 (PivotSteps.append 13690 mask 40 5714 z360 z361 step360 (PivotSteps.append 13690 mask 40 5674 z361 z362 step361 (PivotSteps.append 13690 mask 41 5633 z362 z363 step362 (PivotSteps.append 13690 mask 41 5592 z363 z364 step363 (PivotSteps.append 13690 mask 41 5551 z364 z365 step364 (PivotSteps.append 13690 mask 41 5510 z365 z366 step365 (PivotSteps.append 13690 mask 42 5468 z366 z367 step366 (PivotSteps.append 13690 mask 42 5426 z367 z368 step367 (PivotSteps.append 13690 mask 42 5384 z368 z369 step368 (PivotSteps.append 13690 mask 43 5341 z369 z370 step369 (PivotSteps.append 13690 mask 43 5298 z370 z371 step370 (PivotSteps.append 13690 mask 43 5255 z371 z372 step371 (PivotSteps.append 13690 mask 44 5211 z372 z373 step372 (PivotSteps.append 13690 mask 44 5167 z373 z374 step373 (PivotSteps.append 13690 mask 45 5122 z374 z375 step374 (PivotSteps.append 13690 mask 45 5077 z375 z376 step375 (PivotSteps.append 13690 mask 45 5032 z376 z377 step376 (PivotSteps.append 13690 mask 46 4986 z377 z378 step377 (PivotSteps.append 13690 mask 46 4940 z378 z379 step378 (PivotSteps.append 13690 mask 47 4893 z379 z380 step379 (PivotSteps.append 13690 mask 47 4846 z380 z381 step380 (PivotSteps.append 13690 mask 48 4798 z381 z382 step381 (PivotSteps.append 13690 mask 48 4750 z382 z383 step382 (PivotSteps.append 13690 mask 48 4702 z383 z384 step383 (PivotSteps.append 13690 mask 49 4653 z384 z385 step384 (PivotSteps.append 13690 mask 50 4603 z385 z386 step385 (PivotSteps.append 13690 mask 50 4553 z386 z387 step386 (PivotSteps.append 13690 mask 51 4502 z387 z388 step387 (PivotSteps.append 13690 mask 51 4451 z388 z389 step388 (PivotSteps.append 13690 mask 52 4399 z389 z390 step389 (PivotSteps.append 13690 mask 52 4347 z390 z391 step390 (PivotSteps.append 13690 mask 53 4294 z391 z392 step391 (PivotSteps.append 13690 mask 54 4240 z392 z393 step392 (PivotSteps.append 13690 mask 54 4186 z393 z394 step393 (PivotSteps.append 13690 mask 55 4131 z394 z395 step394 (PivotSteps.append 13690 mask 56 4075 z395 z396 step395 (PivotSteps.append 13690 mask 57 4018 z396 z397 step396 (PivotSteps.append 13690 mask 57 3961 z397 z398 step397 (PivotSteps.append 13690 mask 58 3903 z398 z399 step398 (PivotSteps.append 13690 mask 59 3844 z399 z400 step399 (PivotSteps.append 13690 mask 60 3784 z400 z401 step400 (PivotSteps.append 13690 mask 61 3723 z401 z402 step401 (PivotSteps.append 13690 mask 62 3661 z402 z403 step402 (PivotSteps.append 13690 mask 63 3598 z403 z404 step403 (PivotSteps.append 13690 mask 64 3534 z404 z405 step404 (PivotSteps.append 13690 mask 65 3469 z405 z406 step405 (PivotSteps.append 13690 mask 67 3402 z406 z407 step406 (PivotSteps.append 13690 mask 68 3334 z407 z408 step407 (PivotSteps.append 13690 mask 69 3265 z408 z409 step408 (PivotSteps.append 13690 mask 71 3194 z409 z410 step409 (PivotSteps.append 13690 mask 72 3122 z410 z411 step410 (PivotSteps.append 13690 mask 74 3048 z411 z412 step411 (PivotSteps.append 13690 mask 76 2972 z412 z413 step412 (PivotSteps.append 13690 mask 78 2894 z413 z414 step413 (PivotSteps.append 13690 mask 80 2814 z414 z415 step414 (PivotSteps.append 13690 mask 82 2732 z415 z416 step415 (PivotSteps.append 13690 mask 85 2647 z416 z417 step416 (PivotSteps.append 13690 mask 87 2560 z417 z418 step417 (PivotSteps.append 13690 mask 90 2470 z418 z419 step418 (PivotSteps.append 13690 mask 94 2376 z419 z420 step419 (PivotSteps.append 13690 mask 97 2279 z420 z421 step420 (PivotSteps.append 13690 mask 102 2177 z421 z422 step421 (PivotSteps.append 13690 mask 106 2071 z422 z423 step422 (PivotSteps.append 13690 mask 112 1959 z423 z424 step423 (PivotSteps.append 13690 mask 118 1841 z424 z425 step424 (PivotSteps.append 13690 mask 126 1715 z425 z426 step425 (PivotSteps.append 13690 mask 135 1580 z426 z427 step426 (PivotSteps.append 13690 mask 147 1433 z427 z428 step427 (PivotSteps.append 13690 mask 162 1271 z428 z429 step428 (PivotSteps.append 13690 mask 183 1088 z429 z430 step429 (PivotSteps.append 13690 mask 213 875 z430 z431 step430 (PivotSteps.append 13690 mask 265 610 z431 z432 step431 (PivotSteps.append 13690 mask 381 229 z432 z433 step432 (PivotSteps.append 13690 mask 228 1 z433 z434 step433 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex13690

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness13690 : BoundedSquare 10 37 :=
  LiftTwo.bounded 10 37 Ex13690.P 14023 Ex13690.ops (by decide) (by decide) Ex13690.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness13690
