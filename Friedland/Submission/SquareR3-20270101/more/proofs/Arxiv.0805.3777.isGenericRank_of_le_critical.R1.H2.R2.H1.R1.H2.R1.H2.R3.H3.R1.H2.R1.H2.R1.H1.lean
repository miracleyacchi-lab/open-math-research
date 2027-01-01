import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1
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
    let j := ops % 4096
    if j < w then
      (word w x 0).testBit j &&
      sweep w mask m (clean w mask x j >>> w) (ops >>> 12) (used ||| (1 <<< j))
    else sweep w mask m (x >>> w) (ops >>> 12) used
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

namespace Friedland.Binary.Ex3888
def P : Array Point := #[(3459,100990,198694),(3647,110251,10613),(1061,253091,134028),(1991,106152,240710),(3211,217541,79512),(3965,124938,93861),(2390,233744,238057),(895,132301,36510),(1155,36634,198130),(389,162102,209559),(1027,258805,238485),(2182,257632,184857),(3319,157786,236498),(602,81304,25891),(2990,19332,235626),(3484,179303,86560),(1934,146752,26399),(1450,113816,82890),(2503,167884,239341),(838,253391,144841),(1954,116050,226836),(2136,68287,16327),(3298,240771,143839),(3752,3681,24451),(2948,220225,104550),(2910,216229,205796),(2737,163910,300),(2507,129389,217072),(3554,87330,63940),(2992,85251,184456),(3566,16511,50088),(3757,148770,58119),(978,210593,253635),(584,210549,142342),(1835,23912,21089),(4069,83901,229399),(2081,261613,244537),(2005,28589,79023),(2258,76308,185221),(512,143509,87229),(3337,241763,141633),(833,252665,209566),(2471,143454,154041),(1179,116652,24021),(2443,209174,100900),(1299,150904,63467),(1190,48201,49648),(3365,48951,8644),(2510,257242,172140),(1066,124920,18111),(368,177924,198602),(534,229841,39204),(3783,10130,220846),(329,235451,183324),(3781,217412,141716),(2800,102576,219642),(2889,137514,72256),(2138,212764,61736),(3480,56414,234630),(2784,154613,216338),(3891,109950,151964),(1128,118113,129147),(2705,168086,261164),(2869,240371,257547),(3250,93682,21594),(1329,160638,30239),(1993,153899,165190),(1374,221533,49907),(996,4250,191756),(1111,30707,184899),(904,97534,208296),(699,87173,111708),(3342,16304,26374),(3208,38367,224218),(2858,57351,11858),(3347,150436,166254),(3728,245504,140037),(2467,178413,19398),(110,32623,166462),(773,158948,217603),(2360,31378,102554),(375,97030,218588),(4017,30421,9540),(2481,5672,51011),(3937,254462,48490)]
def ops : ℕ := 0x1006fff00200400500900a00300700000b00c00800f01200e01001101300d01401501601701801bfff01a01901c01d01e01f02002502902102202702302402602802a02c02d02efff02b03002f03203103603703303403503803a03c03b03903d03f03e04004104204504304704d04404604afff04804b05004904c04f04e05105305205405505605805705afff05905b06005f05d05c06205e06306106606406706506806906a06d06e06b06c07007106f074072fff07607307807507707907b07a07d07c07e08007f081086082083084fff08708a08508808908c08e08f08d08b09009309109209509409909809a09c09e09709609b09d09f0a00a40a1fff0a20a50a30a60aa0a90ab0a70ac0af0ad0a80b10b70b00b20ae0b30b8fff0b40b90bd0b50ba0bb0b60be0c00bc0c20c40bf0c30c70cd0c10c50c60c80ca0cc0cb0c90ce0cffff0d10d00d20d30d50d60d70d80d90dd0db0da0dc0e00de0e10dffff0e30e40e80e60e20e50ea0e70ef0eb0f00ee0f10ed0f20ec0f30f50f714614714814414514a14c14914e0f6fff14d14b15014f15215115415615315715515a15815915b15c15e15d15f164fff16016116216316a16516816616916b16c16716d16f16e17017117417517217317617717b1790f917817a17cfff18017e17d17f18118318418218618718818518918dfff18c18a18b18e19018f19119219419519819719619c19a19d19b19919f1931a31a01a11a419e1a21a81a50fdfff1a91aa1a71a61ab1b01ac1ad1ae1b21b11af1b61b51b31b71b4fff1b81b91bc1ba1bd1bb1be1c21bf1c01c31c11c51c81c61c41c71c91ca1cb1cc1d31cd1ce1d01cf1d51d20fcfff1d61d11d41d81da1d91db1dc1de1dd1e11e01d71df1e61e31e2fff1e71e41e81ea1e51e91ec1ed1ee1eb1ef1f41f01f11f21f51f31f61f71fb1f81fa1f91ff1fc1fe1fd2030f4200202204201fff20520720820b20920620a20d20c20e20f210211213212fff21921421521621721c22021a21f22121b21d21e22222322422622522722822922b22e22f23122a0fefff22c23223023323423923623523723828828d23a28928b29028a23b28cfff28f28e29229329429129629929729829529a29b2a129d29c29e29f2a02a32a62a42a52a22aa2471032a82a72acfff2af2ae2ab2a92b02b12ad2b32b22b62b52b72b42b82bd2ba2b92befff2bb2c42bf2c02bc2c12c22c32c52c72c82c92c62cd2cf2cc2d02cb2ca2ce2d12d52d223c0f82d4fff2d72d32d62da2d92d82df2dc2db2dd2de2e12e02e42e22e32e7fff2e52e62ea2e82e92ec2ed2eb2ee2f42f02f12f22f92ef2f32f62f52f72f82fa2fb2fc3002fd2fe2410fffff2ff30130330530230430730630c30830930b30e30f30a31531430dfff31031131631231b31331931831731f31a31e31c31d32132032232332532432632b32832732932a240101fff32c32e32d33133032f33433333633233533833733933d33b33a33c33f33efff34434034234634334134934534734834a34f34e34b350351353352358354359356355357242104fff35a35b36135e36035f36336436236b36636836936a36f36736c36536d36e375370fff37437637237337937737a37b37837e37d37f37c3813803873cc3ce3843cf3d137122d0e93d03cdfff3d23d33d43d53d73d63d83d93dc3da3db3e03dd3e13dffff3de3e53e23e63e33e73e83e43e93f23ea3eb3ed3f13ec3f03ee3f53f63f33fa3ef3f43f83fc3fb38223d0fafff4003f93fd3fe4013ff3f740340240440540740840640a40b409fff40d40c40e41040f41341141641541b41241941441742241c41a41841f42041d42141e424427423385243107425428426fff42942b42d42a42c42e42f43043243343143443543afff43743843643b43943c43d43e44144244444344643f44544744944844a44044e44b44f44d44c451386244100452450454fff45345545645845745945a45c45d45e45f46045b461463fff46446546246646846a46d46946b46746e46c47047246f47147347447547747947847b47a47c388245109fff47647d48147e48047f48248448348548648748948848b48a48ffff48c48e49149049348d49449249a49749549d49649949b49849e4a249f4a149c4a34a44a64a74a9389249105fff4ac4a54ab4ae4a84b04ad4af4b14aa4b24b94b44b34be4b54b8fff4ba4b74bc4bb4b64c04bd4c14c24c64c94c34bf5104c44c54c84ca5125135145155165195174cc38c24810e511fff51a51c51e51b51d51852251f52052652152352452552752852cfff52952b52a53152e52d52f53053353653253553453753853953b53a53e54053c54153f53d4ce38a246102fff54254354854454654754554d54c54b54954a54f55154e555552556fff55355055a55855755455955c55b56155d55f55e56356056256456756856656956a56b5654cb38b24a106fff56c56d56f56e57557157057357257457657757957857a57c57ffff57b57d57e58358058158458558758258658858958a58b58c58d58f58e5905915945925935984cf39725310ffff38d59559659759b59959c59a5a159d59f5a059e5a35a25a45a538e5a7fff5a85ab5a65aa5a95ac5af5ae5ad5b15b25b35b55b05b85b45b65b75bb5b95bc5ba5be4cd38f24b1105c05bffff5bd2525c35c15c95c45c25c65c55cb5c85ca5c75d15d0fff24d5ce5cf5cd5cc5d35d65d55d45d25d95d75da5db5d85dd5dc5de5df5e35e15e05e25e55e64d13912541115e7fff5e85e95eb5ea5ee5ec5ef5ed5f05f85f15f45f25f35f55f6fff5f75fa5f95fd5fb5fc5fe5ff60060160260660360560760960a60460c60d65465760e6566084d039024c108fff65560f65865b65965c66165f65a66365d66066565e662664668666fff66a66766b66966c66e66d66f67067467167667767367567267967b67a67867d67c67e6114d2396256112fff25567f68068168368568268868468768968668c68a68b68d690fff69168e69223e68f69469769569669869369969b69a69d69f69e69c6a16a06a36a26a46a56104d3399259115fff6a66a86a96a76ac6aa6ab6ae6b06b16ad6b26af6b36b66b46bcfff6b86b56be6b76b96c06bb6ba6bf6c16bd6c26c46c66c76c56c36c86cc6c96ce6cb6d26cf6124d439a25b117fff6ca6d36d06d16cd6d66d46d76d56d86d96e56da6dc6dd6db6df6e66de6e06e1fff6e26e76e36e46ea6eb6e86ec6ed6e96f16ee6ef6f06f26f46f66f86f56fa60b4c738323f0fb6f3613fff6fb6f76fd6fc6f96fe6ff700701702703704705707706fff61470970870a70d70c70b70e71170f71071871371271471671a71571971b71d71c71e7206154db39b257113fff71f72572372172272472672772b72973572c72e72a72f730732fff73372d73473173673773973c73b73873a73d74073f73e74274174374474574674874974a6164dc39825d1194da74b747fff75175075279d75375479875579979a79b75679e79c4e1fff79f7a17577a07a47a27a37a57a67ad7a87a77a97aa7ab7b37ac7ae7af7b07b47b17596174e039c258114fff39d4de7b57b27b67b77b87bc7ba7b97bf7bb7be7c27bd7c07c1fff3a14dd7c67c37c77c57c47c87cb7cc7cd7d17ca7c97ce7cf7d57d37d77d47d27d07d675a6204df39e25a11675c7d87d97dafff7dd7e67db7dc7de7df7e17e27e07e57e37e87ea7587e4fff7e77e97ed7eb7ef7ec7f07f17ee7f27f37f57f77f67f87f47f97fb7fa8017fc75b61e4e439f25c11874c7fdfff7647fe7ff80680080280380480580980780a80881080b80d762fff80c74d80e81180f81381781281581681a81481881b81f81981c82081d81e8217656224e33a225e11a822823fff82682782482582882a82982b82c82d82f82e830831832fff83483583383683883983a83784283b83c83f84084384584684183e84483d84984a84876361f4e23a026011c766fff84784c84b85084d85185284e84f85385485585a85685d857fff76b85885985f85b85e86185c86286386086486686586b86886787086f86a86d8698727676234e53a626211e62486e871fff87387487887587987687787a87c87d87e87f88287b880fff62188188488388588788688a88988888b88c88d88e88f8de8dd8e18908df8e089176a6274ed3a9265121fff8948958e28e38dc8e48e58e68e78e88e98ea8ec8eb8ed8f08effff8978a68ee8f18f38f28f48f58f88f68fa8f78f98fe8fb8fc8fd9009029019038ff8967686264e63a4264120fff34c71790490890690f90790b90590990a90c91291191a90d90efff76c91091391891591434d91991691b91791d91c92091e91f92292392192592892789f76f62b4e73a325f11bfff92692492c92b92a92d92993293192e93093693592f937933934fff93994193e93893a93d93b93f93c94094494394294594694894994a94794d95094b89976e6254e83ac26812489afff94c89d95194f94e95395295495595895695a95795995c95dfff8a795f95b89296196296396095e96596496696896996796a96d96b96c96e9709718a977162c4e93a526111dfff96f97397597497797297897689e97b97a97997c97d97e9859808abfff97f98198398298498698898998c98b98798e98a98d99098f9919929959969948a876d6284ea3a8267123618fff89389899399b99899799a99d9a199c99f9999a09a29a49a88ae6299abfff8ac9a39a69a59a99aa9ac9ad9a79b49ae9b19b29b39b99b69bd9b89b589b75d6194d839425010cfff9bb9bc9b78b09ba9bf9c19c29c99c09be9c79ca9c69cb9cd9cffff8b29c89cc9ce9c39d09d29d19d39d59d49d69d99d89da9dc9db9dd9df9dea209e18aa7706304f13ab269125fff9eba22a21a259eca23a26a27a28a2aa24a2ca2ea2da29a2ba32a2ffff9f0a30a34a33a35a37a39a38a36a3da3aa3ba40a3ca3fa41a44a3ea47a429ea8b477462a4ec3ad26a1269e0a459e2fff9e4a48a46a4aa4ba4da49a4ea4ca51a4fa50a56a539e39e8a57fffa58a54a5299ea59a5ca5aa5ba5da5ea5fa61a60a66a63a62a68a659e589c75e61a4d639224e10afffa69a6c62ea64a6aa6fa6da6ea6ba73a72a74a70a71a78a7aa75fff62da77a76a7fa7ba7ca7da7ea82a84a80a81a83a86a87a88a85a89a8aa8ca8f9ed8ad7696324ee3aa266122fff9ef9eea8da90a92a93a8ea94a91a96a97a9ba95a98a99a9aaa0fff9f29f1aa1a9caa2aa3aa6a9ea9fab3aa7aa4aa8aa5aa9aaeaaaaabaacaadab09f48b87756445003ae278134ab1ab4fff3bc9f5ab7ab2ab5ab9abaab6abcab8abbac2abdac0ac3fff9f8abeac4ac6ac535dac7abfaceac8acaaccacbac9ad1acfb64ad5ad0ad2acd9f68b97796335023be27a1368a28a4fffad64d5ad8ad4ad9ad7adbadeaddadfadcae2ae7adaae08cc4ef8bbfffae4ae6ae8ae9ae3aeaaebaecaedaeeaf0aefaf1af3af2af8b8baf99e68a075f61b4d739324f10bfff63577a9fcafeb01afbafab66b0ab65b67b0bb0cb77b69b9ab6c777fffb0d61cb689f7b6ab6bb6db6eb6fb79b71b70b9bb89b74b76b78b7bb9db0ea038bd7726364f33af26b1278b18b3fffaf5b7db7aafcb83b7eaffb7cb82b7fb81b80b86b88b8a8bcfff8b5b10b0fb8dafdb8cb8eb8fb90b98b91b92b95ca8b9ccadb9ecbab9fb11a008be77b6314f03b026c128fffb034f2b93ae1ba0b949f3ba1ba2ba3ba4ba5ba6bacba7badccc4f4fff9fdb13baab14baebafbb0bb2bb1bb3bb4bb5bb6bbcbbfcabbb7bd3bb9b1c9fe8ba7766374f53b126d129b12b1db2fbbebc0bc2bb8bc3bc1fffbe3bc5bc4bcbcbdd14cbbdecfffb15bc6b17bc9b00bcebc7bc8caabd5bd0ccfbd1dede11dfeccedeed15be4b1ea108ce7886465033bf27b137fff9c4a02bd2bd7bd4bdabd6bd8bdbcaecd1cd0e02cdee00dffe34fffbcabe29e7bdd9c5be6be9bdcbe5be8cacbe7beabf5bebcbcca9bedce1beeb30a0e8ca7866424fe3ba27613278afffbf2cafbf6cb0cdfc3ccb2befce0ce2cb1e10cf0e12e35e22fffbf4bfa760bf7bfbbecc06bf9cbecd2ce4ce5e36e23df0e01defe37cf4c07b2ea0f8cb7876434ff3bb277133c0baf6bf8fff9afc09c08c0dce7c2ac0cc2bcf2e38e5be24e46e47bfea01c18b1fc1ac3dfffc1cc0ec2cce8cd3e48e3ae25e13e04df2e58cf3c31af49b086c7285e44a035c2180d4fff6388afb16bd9be0b18bfcc0fc0ac19c11c12c1dc23cc1cbfcc4fff6348b6b20b31ce3c1bc2dc1eccdcf1e5ae4ae39e14e15e03df1cc2cd4c4eb21a128cf78c6475043c027c138a04b24cc0d17fffd18d1ab32cf5c10d16e27e4be6ee5ee6ce59e6aa13fffce6b37c2fb02cc3cf6d07d3dcf8e5ce4ce3be28e17e05df3e6bd19c21b429ff8bf77f6394f73b326f12bfffc228a177cc30c1fc35cd6cfad1ccf7d2bd61d1dd29d28d27d2678bfffc138a3bffd80c34c2ed2cd38d2ad1bd02cfcceacd5cc6cb4e5fd5cc32b22a088c077863b4f83b427012cfffc0077db35c01c3fc20c24bfdc3ec43c42c44c40c41c49c50c4ffff780b33c47c58c46c36c29c16c05bf3be1bcfbbdbabb99b87b75e16d3ac62b36a118cd7896455013bd279135fffb34d39d3bc48d2dd3ea05d3fd3ce29e94e5de26e71e90e8fe8efffa07d04b43c60d1ed40d4ad2ed4ce6de60e4ee3ce2ae18e06df4e95d5ec72b38a148d178d6485053c127d139b06fffb19b44c33d06c3bd05cf9d4dd4bd4ed73d72d71d70d6fd6eb04fffb3ac4cb1ad81c54d5dd4fd42d30d20d03cfdcebcd9cc7cb5e91d76c73b40a068c277e63a4f63b226e12a8d0c55c4dfffd0fcd8c51d0cd08d0ad09d0ed82d2fd33da6da5da4fff8c1c64c74c45d84d75d60d50d44d32d22d10cfececcdacc8cb6e92da8c52b25a168d278e64a5063c227e13a649fffb3db26c04c37d46d0bd21e6fe96e70ea5ea4e49ea2ea1ea0fff63cb08b41c56d66d8ac61e98d78e74e62e50e3ee2ce1ae08df6ea7daec76b3ca188d479064c5083c428013cfffc63d62d63c67d68d5fe86d51e72e83e82e81e80e7fe7ee7de7cc75d45d52fffc53d64d7bea3e97d83e73e61e4fe3de2be19e07df5e84da7c65b279e98a576161d4d939525110dc17c28b45fffc25c5ec59c7cc7bc7ac79c78c77c88c87c86c85c84b2afffc7ec6ac5cc4ac38c26c14c02bf0bdebccbbaba8b96b84b72eaad54c8eb4aa0a8c378263e4fa3b627212efff8c6b05c3ac68d65d6aebcea9ea8eb9ea6eb7eb6eb5eb4eb3eb2fff8c4b47c5ac89da9d87eabe93e87e75e63e4de3fe2de1be09df7ebbd69c69b07a158d779364f50b3c728313ffffb28d74d85d56d7ae99eceeb8eccecbecaec9ec8ec7ec6ec5ec4fffd34d58b23d7cdabebaeace9ae88e76e64e51e40e2ee1ce0adf8ed0d88c8bb48a1c8d879465050c3c8284140fff74e9d7d8ed8dd8cc57d9cd41d9ad99d98d97d96d95d94d93d92fffc669f9dac74fd89d77d67d53d43d31d1fd0dcfbce9cd7cc5cb3e85d9bc8cb46a178d378f64b5073c327f13bfffb3eb2bb60b39b49b4bb5cb5bb5ab59b58b57b56b55b54b53b52fffb4cb3bb2db1bb09af7ae5ad3ac1aafa9da8ba79a67a55a43a31e52d9ec6bb5da198d579164d5093c528113dfff9fac7ddc4d57dc2d55dc0dbfdbedbddbcdbbdbadb9db8db7db6a1bc8afffdaada0d86d7dd6bd59d47d35d23d11cffcedcdbcc9cb7ebddc3c83b3f9fb8b777362f4eb3a726311fc6dc6cfffc80c7fc82c8fca0c9fc9ec9dc9cc9bc9ac99c98c97c96fffc8dc81c6fc5dc4bc39c27c15c03bf1bdfbcdbbbba9b97b85b73ecddadca2b5ea1a8d679264e50a3c628213efffda1db0db2db1ebef05f04f03f02f01f00effefeefdefcefbefafffd8bdc1d79d9decfec1eafe9de8be79e67e55e43e31e1fe0ddfbf09dafca1b61a1d8d979565150d3c9285141c71fffef7c6eb29ef4ef3ef2ef1ef0eefeeeeedeeceebeeaee9ee8ca4ffff08b2cc70ed2ec0eaee9ce8ae78e66e54e42e30e1ee0cdfaef6db3c92b4ea0c8c87846404fc3b8274130b5fffff2df2cca3f06f29f28f27f26f25f24f23f22f21f20f1ff1efffb50f0aef8c90ed4ec2eb0e9ee8ce7ae68e56e44e32e20e0edfcf2adc5ca5b62a1e8da79665250e3ca286142fffc94d8fdd6d9fdd4dd3dd2dd1dd0dcfdcedcddccdcbdcadc9dc8ca6fffdc6db4da2d90d7ed6cd5ad48d36d24d12d00ceecdcccacb8ed3dd7c93b4fa0b8c778363f4fb3b727312ffffdeade9de8de7de6de5de4de3de2de1de0ddfddedddddcddbddafffdd8dc7db5da3d91d7fd6dd5bd49d37d25d13d01cefcddccbcb9f2edebca7b63a1f8db79765350f3cb287143c5fee6ee5ee4fffee2ee1ee0edfedeeddedcedbedaed9ed8ed7ed6f2bffff07ef5c5bed1ebfeade9be89e77e65e53e41e2fe1de0bdf9ee3dd5c91b4da098c578163d4f93b527112dffff1cf1bf1af19f18f17f16f15f14f13f12f11f10f0ff0ef0df0cf2fffff0bef9ee7ed5ec3eb1e9fe8de7be69e57e45e33e21e0fdfdf1ddd9c95b51a0d8c97856414fd3b9275131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 18 18 85 P 4057 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex3888

namespace Friedland.Binary.Ex2925
def P : Array Point := #[(6918,12624,24837),(7293,13782,1327),(2122,31637,16754),(3981,13269,30089),(6421,27193,9939),(7929,15618,11733),(4780,29218,29758),(1790,16538,4564),(2309,4580,24767),(777,20263,26195),(2053,32351,29811),(4363,32204,23108),(6638,19724,29563),(1204,10163,3237),(5979,2417,29454),(6968,22413,10820),(3868,18344,3300),(2899,14227,10362),(5005,20986,29918),(1676,31674,18106),(3908,14507,28355),(4271,8536,2041),(6595,30097,17980),(7504,461,3057),(5896,27529,13069),(5819,27029,25725),(5474,20489,38),(5013,16174,27134),(7108,10917,7993),(5983,10657,23057),(7131,2064,6261),(7513,18597,7265),(1955,26325,31705),(1168,26319,17793),(3670,2989,2637),(8137,10488,28675),(4162,32702,30568),(4009,3574,9878),(4516,9539,23153),(1023,17939,10904),(6673,30221,17705),(1665,31584,26196),(4942,17932,19256),(2357,14582,3003),(4885,26147,12613),(2598,18863,7934),(2379,6026,6206),(6730,6119,1081),(5020,32156,21518),(2131,15615,2264),(736,22241,24826),(1067,28731,4901),(7565,1267,27606),(658,29432,22916),(7562,27177,17715),(5600,12822,27456),(5778,17190,9032),(4275,26596,7717),(6959,7052,29329),(5567,19327,27043),(7781,13744,18996),(2255,14765,16144),(5409,21011,32646),(5737,30047,32194),(6499,11711,2700),(2657,20080,3780),(3985,19238,20649),(2747,27692,6239),(1991,532,23970),(2221,3839,23113),(1807,12192,26037),(1397,10897,13964)]
def ops : ℕ := 0x1fff00000200300400500600800a00700900c00b00dfff00f01001101201300e01601401801501a01701b01c019fff01d02001e02102401f02502602202302902702b02c02d02802e03002f03503202a03303103b037fff03403603903803c03d03a03e04003f041044042043045048046fff04704904a04c04f04b04d05005104e05305205605705405805f05505905a05b05e06105dfff05c06006206306706406506606806906b06c06a06e06f06d070071076fff07407707307907207507807a07c07f08107b07e07d08008208508808408608708908c08afff09109308b08e08d09008f094092095096099fff0e20970e309809a09b09d0e109c0e50e40e60e70ed0e80ee0e90eb0ea0ec0ef0f10f70f20f30f009efff0f50f80f40f60f90fd0fa0fb1000ff1011020fc103fff1050fe10810410610b10710a10910d10e10f10c11011111211411311611511a11711811911b11d09f11c11f120fff11e12412212512112312612712812912afff13112b12c12d12e13012f13613313513413213913813713a13b13f13c13d14014313e1451421460a114714114afff14b14414814e14914c14d15015614f155151fff15215b15415815315c15715915a15d15e15f16016516116716816216616316b16916a16c16d0a6fff17517016e16f17117217417317617b17717a17c17dfff17e17918717818017f1c31c51c21c61821c41c81c91ca1c71cb1ce1d01cc1d11cd1d31cf1d41830a2fff1d51d61d21d71df1d81d91db1da1de1dd1e01e21e1fff1e91dc1e71e41e61f01e31e81e51eb1ea1ec1ed1ee1fa1f21ef1f31f11f41f51f81f91f61f71810a01fcfff2001fb2041fd1ff2012051fe203206208202207209fff20b20a20d20e21320c21421221120f21021521621721821d21921a21b21e21c22121f2241890a8fff22322222022522822922722622a22b23222c22d230231fff23622e22f23323423523723823b23923d23e23f24623a24023c2442412432492422482471840a3fff24c24a24d24e24b24f250252256254251253257255fff25825925c25a25b25e26025d25f2612682622a32a42a52a72aa2a62a92a82ab2ae2ad2ac2631880a7fff2af2b02b32b92b12b22b42b72b52bc2b62b82c22ba2bd2bbfff2be2bf2c12c02c32c42c52c62c82ca2c72cb2cc2c92cd2ce2d02d12d72d22cf2d426418a0a92d52d3fff2d62db2d92da2d82dc2dd2de2e32df2e82e2fff2e52e02e12e42ec2e92e72e62eb2ea2f22ed2ee2ef2f32f12f42f52f02f62f72fd2f82f926918b0aa2fcfff2fb2ff3003022fe3033053073012fa309304308fff30630a31030b30d30c30e30f31131331231431731531b31c31831631d31f32032431e3212671860a5fff32232332932532832e32d32a32b32c32f330331332334fff33533333633833933733b33c33a33d33e33f34334234434534034834134a38738434926a1900affff26b38534638938838b38e34d38a38638f38c38d391fff39239039526539339439839739a39639b39f39c39d3a03993a739e3a33a13a23a83a434b26e18d0acfff3a53a63a93aa3ac3b63ad3b03af3ab3b13ae3b23b8fff3b33b53b43b93b73bb3ba3bc3bd3be3bf3c33c13c23c43c53c73c03c93c83cb3c63ca34c26c1960b5fff3cc3ce3d03cd3cf3d23d43d13d33d53d63d83d93db3d73dc3da3defff3dd3df3e03e33e13e23e53e43e63e83e73e93eb3ea3ec3ee3ed3f03ef3472661850a43f33f1fff3f23f43f53f63f73f83fa3f94003fc4023fbfff3fe3fd3ff40440140340640540940840a40c41140d40b40e41040f41241341541641434e26d18c0abfff41841741a41941b41c41d41e41f420423424421425fff42242642a42742842c46646546746846a46946b46c46f46d47047147247347846e42934f2761950b442d476475fff47447747a47c47947d47b47e48248048142efff48348447f48548648748a48948c48d48848b48f48e49049149249349749449542b3522771970b6fff35842f49649949849b49a49d49c4a049f49e4a34a4fff3574394a14a64a54ac4a74aa4a24ab4a84ae4a94b04b24ad4b14af4b34b54b64b743135026f18e0ad4b44b84b94bafff4bb4be4bf4bc4bd4c14c04c24c54c34c74c4fff4c84c94c64ca4cb4cc4d04ce4d14cd4d24d44cf4d64d34d74d94d54d84da43235127018f0ae4db4dcfff4dd4de4e04df4e14e34e24e54e44e94e64ea4eb4e7fff4f54ee4ec4ed4f14f24ef4f64f04fb4f74fa4f44f94f34f84fc4fe4fd4ff43835a2791980b7500501fff50250350450550850650750c50b50950a50dfff50e54b54f54654754a54d54855254954c54e55055555155355455655755855950f43c35927a1990b855afff55f55b55c55d56056156256356555e564566567fff56956a56d56e56f56856c57057357257157456b57757557a57657857b57d57c51043a35b27819b0ba51257957efff57f58158058258658358558458758858958efff51158a58b58c59158d59259359458f59559059759659a59859e59d59b5a251343035e27c19c0bbfff59959f59c5a05a35a65a75a45a85a55a15aa5ac5abfff5ad5a95af5b05ae5b15b45b25b95b55b35be5b65b85b75ba5bc5bd5bf5c15c051a43d35c27b19a0b9fff3195bb5c25c55c45c35c75ca5c65c85cb5cc5cf5cefff5cd5d05d95d15d75d431a5d25da5d35d55d65d85dc5df5e05db5dd5de5e25e351b43f35d27d19d0bcfff5e45e15e55e75ed5e65e85ee5ec5f05f25eb5ef5f1fff6275f45fd6285fa5fc62962a62b62e62d62c62f6306386346316356326335f351c44935f27e1a60c563afff63b63663763963d63c63e64064463f646641642fff64364a64564764864964b64d64c65164e64f65365765065265465865b65a5fe51e44136027f19e0bdfff65565665c66065d65965e65f66166466266366566b666fff66766866e66c66a66f66967067167366d67267667467767b67867967560051943b36128019f0be514fff67a67f67c67d68068167e68468268568868368668751f68afff68b68968e68c69068f68d69169269369469569869669769969c5f55174363552711930b2fff69b69a69e69d69f6a06a26a36a56a16a46a86a66a7fff6a96ab6ac6ae6ad6af6b06b26b46b36b16b56b66b76bb6b86b96ba6bd6be5fb52143e3622811a00bffff6bc6c16c26c06c76bf6c36c46c66c86c96ca6cb6c56cdfff6cc6ce6d06db6cf6d26dd70a7086d370d70b71070970c70f7147116dc60151d4423632821a10c070e712715fff71671371771b71871e72071971c71a71f72172271dfff72472672572372772872972c72a72b72e72f72d7307327316d15f65154343532721910b0fff73373652273473973573873b73c73773f74073e73afff52073d74174474374274674974774874b74a75174e74574c75074d74f6d46025254403662851a40c3fff75275475375575775975b75875675e75a76275c75ffff75d76076176376576476676776876976a76c76e76b76d77076f7717756de6035234453642831a20c1773777fff36877477b77277877977a77677c77d77e77ffff78078178278378632778578478778c78d78e79078f7887917897927946df5ff5244433692871a70c66d76d9fff79343379579979679779879a79f79e7a17a06e24476e0fff7a27a379b7a67a47a87aa7a57a97a77af7ab7b17ae7fb7ad6d55f75164353542731920b1fff2886057b47b07bc7b37b27b57b77b67b87ea7be7e960cfff7bd2747ec7bf7ee7ed7c07f07eb7f17f27f87f37ef7f57fc7fa7c16e460652644436a2891a80c76e36e6fff7f47f67fe7f98018047fd7ff8028008058036e5fff6e780880780b80a80d80980e80f80c8108138168118178198127c56ea60752844a36b28a1a90c8fff7ba44c81c7c38188147c281a81d81b81e82381f82144bfff7c682082582282682782882a82982b82c82f83183082d82e8377cd6ec60b52b44d36c28b1aa0c983283583483683883d83b840839fff83a83e83c83f9d8fff84184484384584784884984684c84b84a84d84f8cb85085684e8527ce6fb60452c4583772961b50d4fff79c7cf85385485985a85885585785b8cc85e85f861fff85c85d7b986279d86486386586986786886686a8cd86b86d8dd8717c76eb6095294483672861a50c460dfff87087287487387587687f8788db8ce8f88fa882fff8808835f88848818ca8cf8d78d08d18e98d38d98de8d28da90689d7c46ed6185374563752941b30d28d486e8dcfff78a8df8e08e28e18e68ec8e88ef8ea8ee8eb7cb8e388e8ed8f1fff8f08f78f98fb8fc8ff907a8ca9b9ab90886c78b6aa5c94e8407326245164083fff52d6e18858f28f58888fd8fe901900aab90a90bab9fff52a6e888688a90c90490990d90e91991590f910a8da9c9ba91788f7da6f961b5394593782971b60d57d0889925924fff9189ad89e91691a9bc9aeaaaac9a8e7dcfff92689092987792892b9ac9339d9abaaada9ea90ac89bb9278a37cc6ee61152e44f36e28d1ac0cbfff9136d660e91c92c92a92e9349359af9b29be9e89da61afff9376d891d93a94693b92d9b19439db9c09c39b4abd9e79448917d46ef60a53045036f28e1ad0ccfff91e60f89391f93693893c91b942939947945952951fff61289f9549559569499419319239149058f68e78d8a8f9bd9588877db6fa6195384573762951b40d3fff8a09b09dc94a9e99f67d19ea9f7a9fae9a9dabbae6fff7d39bf8ac94b9539c19ec9dd9ebacbabeaacaa0a91aea9f99598a47dd6fd61c53a45a3792981b70d687bfff88b8a29489c99509cb9ca9fba06a059f8a24a23879fff8a195e88c9fa95aa15a079fd9ee9df9cc9c49b5acca2895b8ad7d26f161052f44e36d28c1ab0ca6fc96395ffff9d39d29609d09cf9ce9cd9de9e2a259e1fff6f096f97e957a32a27a14a089ff9f09e39d49c59b6ae7a509628947df6fe61d53c45b37a2991b80d753bfff8a689592294ca019ed9f1aafaebabcacaaf6af5fff53187d8a9964a1ba39965aeda2aacfac0ab1aa2a93af9a579678a87e170061f53e45d37c29b1ba0d9fff971a17a18973a1da16adea09acdadbadaad9ad8ad797fa00a0afff961a19a2daf7aeca33aceabfab0aa1a92adca519708967bb6da5f95184373562751940b39329408aefff93d96d96898598498398298198098e98d899fff98797696b95c94d93e92f9209119028f38e48d5afca0c9948b37d66f26145334523712901af0cefff6f587a94f974a1aa1fb0bafbafab08af8b06b05b04fff6f38b096998fa52a36afdae8adfad0ac1aaeaa3a94b0aa1e97587c7de70362254146037f29e1bd0dcfff897a26a34a0ea2caeeb1ab07b18b17b16b15b14b13fff9f2a10892a2ea54b09afeaefae0ad1ac2ab2aa4a95b1ca379918b17e570462354246138029f1be0ddfff5e97aca3da3ca3b966a489fca46a45a44a43a42a41fff9727c8a555eaa38a29a1ca0b9fe9ef9e09d19c29b3adda479928af7e06ff61e53d45c37b29a1b90d8fff8aa89a8c68a58b28b48c28c18c08bf8be8bd8bc8bbfff8b58a789c88d87e86f8608518428338248158067f7ab3a4a9778c37e270162053f45e37d29c1bb0dafff7c9986a6aa0fa68a0da66a65a64a63a62a61a60a5f7e4990fffa53a4ca35a2fa20a11a029f39e49d59c69b7b0ca6998c8ab7ca6e96085274463652841a30c2979978fff98998898b9959a39a29a19a099f99e99d99cfff99398a97b96c95d94e93f9309219129038f48e58d6b19a569a58c47e370262154045f37e29d1bc0dbfffa4da59a5ba5ab0db48b47b46b45b44b43b42b41b40fffa3aa67a2ba49b1bb10b01af2ae3ad4ac5ab6aa7a98b4ca589a48c77e67056245434623812a01bf0de97dfffb3d97a898b3ab39b38b37b36b35b34b33b32b319a7fffb4b89b97cb1eb0fb00af1ae2ad3ac4ab5aa6a97b3ca5c9988b77d86f76165354543732921b10d08c5fffb6ab699a6b49b66b65b64b63b62b61b60b5fb5efff8b9b4db3e996b20b11b02af3ae4ad5ac6ab7aa8a99b67a6b9a88c87e77066255444633822a11c00dffff99aa3ea79a4ba77a76a75a74a73a72a71a70a6fa6e9a9fffa6ca5da4ea3fa30a21a12a039f49e59d69c79b8b1fa7a9998b87d76f66155344533722911b00cffffa8aa89a88a87a86a85a84a83a82a81a80a7fa7ea7dfffa7ba6da5ea4fa40a31a22a13a049f59e69d79c89b9b6ba8b9aa8c97e87076265454643832a21c10e096eb2fb2eb2dfffb2bb2ab29b28b27b26b25b24b23b22b68fffb4ab3b96ab1db0eaffaf0ae1ad2ac3ab4aa5a96b2ca789978b67d56f461353245137028f1ae0cdfffb5cb5bb5ab59b58b57b56b55b54b53b52b51b50b4fb6cfffb4eb3fb30b21b12b03af4ae5ad6ac7ab8aa9a9ab5da7c99b8ba7d96f86175364553742931b20d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 15 15 72 P 3068 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2925

namespace Friedland.Binary.Ex2890
def P : Array Point := #[(138,74607,111075),(822,100110,8272),(262,15456,64938),(780,58916,61899),(668,49757,103380),(215,12303,63945),(30,117089,109546),(400,56724,79619),(781,100553,277),(713,58378,34909),(739,105097,29985),(606,123899,13400),(924,41607,4010),(23,3336,85138),(555,1207,123097),(903,49966,89979),(222,127015,55328),(744,3807,69158),(228,100100,57395),(962,64988,72465),(239,45312,30261),(694,28677,99739),(471,124813,37983),(949,2817,54550),(858,120098,72936),(945,84187,13108),(191,82491,130095),(742,112715,38849),(124,97406,43608),(918,94567,127567),(729,65641,122742),(991,55327,66548),(850,119300,87859),(195,39764,37246),(602,127593,115669),(512,110913,123328),(518,51558,77202),(874,4526,62945),(249,97483,104518),(414,54305,87130),(178,48120,71933),(904,92149,101691),(691,96760,49114),(89,57536,87001),(521,14147,102033),(168,68281,110095),(403,48566,64186),(751,3877,61515),(45,40440,92194),(869,128869,80585),(608,75783,51590),(663,22329,22098),(515,29746,128723),(13,100995,26152),(553,120598,112760),(562,30432,53013),(527,45066,124842),(868,75733,46305),(471,119244,35295),(676,71827,79816),(981,95604,749),(393,102716,112323),(841,125128,116154),(961,97060,67175),(829,16941,67985),(797,73579,26934),(437,124482,7357),(493,114034,47807),(584,72667,26194)]
def ops : ℕ := 0x2ffffffffffff00000300400100600500700a008fff00b00900d01000f00e00c01101201401301701501601901a01801c01b01d01e02102201f020025023fff02402602702802c02a02902b02e03102f02d032034033fff03503803003903703603d03e03a03c03f03b04004104204304404504804604704904b04d04e04a04c05005104ffff05205505305805405605905a05705d05c05efff05f06105b06206306006406606506806d06706906c06a07106b07006e06f07307407507207707607907afff07c07807b07d07f07e08008108308408608b082085fff08c08808908708f08a08d09009109409209508e09609709809909a09309c09b09d09f09e0a00a1fff0a40a50a30a60a70a20a80aa0a90ac0ad0ab0ae0b10b00b20af0b5fff0b40b80b60b70b30bb0b90bc0be0bf0bd0c00c10c20c50c60ce0c30c40cc0cd0cf0c70d1fff0d00d20d40d50d60d30d70da0d80d90dc0dd1210de0e30dffff0e01221240e112612312712812512b12912a12c13012f13212d12e13113313513613413a1370e2fff13913f13c13d13813b13e141140143142147145146144148fff14c14915014a14b14d14e14f15315115215415815615915515715a15b15c15e15f16016115d0e6fff16316216416616716516a16b16816916d16c16e16f170172fff17117317417517617817917717b17d17a17c17f17e18118018218318518418718618918a18c0e418e18818b18d19018f191fff19219419519819319619719919afff19b19c19d19e19f1a01a21a11a41a31a61ab1a81a71a51a91aa1ac1b11b21ae1ad1af1b01b30e5fff1b41b51b71b81b61b91be1bb1bd1bc1c01ba1c21bf1c11c3fff1c41c81ca1c61c51c91c71cb1cd1cc1d11d01ce1d21cf1d71d31d41d51d81dc1da1dd1e01d60e91defff1df1e5fff1e11e21ed1e31e61e71e41ee1e81f01f11effff1f21f3fff1f41f51f61f71f81fb1fd1f91fe2032002011fa2042062021ff20a2472432442050ef0f2fff20724524224624824a24925024d25124b25524c252253fff0e824e25425624f25725925c25825b25a25f25e26226326425d2602662612652672682692090eefff26d26a26b26e27326c26f27027127227427527627727827927bfff27e27c27d28128227a27f28328928528628028828728a28428e28b28c28f29029128d20b0ea292fff29329429529629c2972a029929829a29b29f2a129e2a429d2a3fff2a22a62a92a52a72ab2a82aa2ac2af2b32b02ae2b42b12b92b22b52ad2b62b72bb20c0f1fff2b820f2bd2bc2c02ba2c22be2bf2c12c72c32c82c52cb2c4fff2c62cd2ca2ce2cc1d92c92d12cf2d42d02d22d52d32d72de2d62db2d82dc2e02dd2df2e42110eb2e22e5fff2e12e32eb2e72e62ef2ec2e82ea2f12e92ee2f32edfff2f02f62f22f42f82f52f72f92fa3012fe2fb2fd2ff3033043053023083003063123073142150f3fff30e31031321031631130f31a31531731831c31932231f321212320fff32332632432532732833433032c36436333236d36536636736b36836936a36c3312130f536f373fff37236e37437137037537737637837b37937c37d37f38037afff38137e38638338238438538738838b38a38d38939038c38f38e3923913943963332190f0398fff39539339739939c39b39d39a39e39f3a43a03a13a23a6fff3a33a83a53a93a73aa3ad3ab3ae3b13af3ac3b23b33b43b03b53b63b73b93ba3bb3c03352170f6fff3b83bd3bc3be3c63c33bf3c23c13c73c43c93c53cd3cc3c8fff3cb3ca3cf3ce3d03d13d23d33d43dc3d73d53d63d93da3db3de3e03e13dd3df3e23e432a2140f7fff3e73e53d83e83e33e63e93ea3eb3ec3ee3ed3f13f23f03ef3f3fff3f83f43fc3f53f63ff3fb3f74003fd4044013fe40240b40340740840640540940a3372240f42dafff3f94103fa40d41140c40e41440f41241341541741641841e42341942141afff41f4202d942242743042542f43443143243343543643743943c4263091e90c8216fff43d43843b43f43a441442440445444443452484485489487fff21848848e44844649148648a48f48d48b49748c49049249849949549649a49b44b33621d0f8fff4a349d49c49e4a04a14ac49f4a64a24a74a84aa4a94ae4abfff4b04ad4af4b24b94b14ba4b74bb4c04b34bd4be4b44b84bc4c14c24bf4c44c34c844733821c0fbfff44944c4c94ce4c54ca4cd4cb4cf4d04cc4d34d14d44d24d64514534dafff4d54dd4db4d94dc4e04de4df4e14e24e44e34e54e74eb4ee4ea4e64ec44e32f20e0edfff4f24ed4f04ef4f14f54f34f44f64f74fb4f84fd4ff5025004fcfff5015054fe50350450750650c50850d50951050e51151d50f51351251551451a45533c21b0fa33efff51851e51f52052852352252152751652f52452552652efff52a33a53052953753253453853a55153153555092a5535735a65555545565a755945633921e0fdfff4545525a55a85175ac5af5a95ab5aa5ad5b35ae5b05b65b1fff4575195b75575b85b25b45b55b95bd5bb5ba5bc5be5c15bf5c05c25c65c35c855a4593412200fffff45b5c55c95c45c75cb5ca5cd5ce5cc5d05d15cf5d25d55d445afff5d65d35d75d85d95dd5da5dc5db5e05de5df5e35e25e45e55e15e65e95eb56145c33b21a0f9fff5ea4295e75e85ec5ed5ef5ee5f25f05f35f65fa5f15f85f75fbfff5f45fc5f542a5f95fd6015fe5ff60060260460560360860760660b60960a56246233d225103fff55d53360c60d60e61260f610614616611618615613617619fff53656361a61c61b61e62661d62162062362462261f62562862b62962762d62e57245d342221100630fff62c63162a62f63263663363963563863463763a63b63c63d63e63f642fff64564364064164764964664864a64e65064464d64f64b65164c55843e31d1fc0dbfff34565265465365a65565665865965d65b65c66066266466133ffff66366567367165e66767867267567667467967a67767b67c67d6c66c868556546b34a229108fff6806ca6cd6c76cc6c96cb67e6ce6d06cf6d16d26d36d46dbfff6d76d66d86d96da6576dd6de6df6dc6e26e06e990c6e16e36e49086e76e568257445f343222101fff6e86eb31b6ea6ed6ec6f06ef6ee6f29096f16f56f392b6f4fff6f66f86fd31e6f96fb6fa6fc6fe7007026ff70370170470970570670770b6865644583562350fc70dfff57658767f70a68370c70e71070f715713716711717712539fff68756668171871471a71b71c71e71f72072372772272172493c71d72668457845e346228104fff72841b72572c72972d72e73172f73273073373473573673afff73773873973c73e41c73d74074174374274474574673f74874796e74974a68d55b460349231110fff74f75574b56774d74e75075175475675275375b75775c759758fff76056875a75f76276376176576476676776976a76876c90b90a771770689575464347226105fff56969968a69a77477272b77577377879393f7e791b90d92cfff56a6936887766667797ec91991a91c7817e994d92d95e93b93d96f7f8777694585474352232111fff55c69568f78746777a7ea78377c7eb7e87ee90e7f198091dfff46357769279266a7827957ef7ed9217f27fa7fd92f91e90f9319507f978569658447535323311275efff78476d76b77b79479678978879878679979c7977b579dfff7a47a579a7a078e77f76e75d74c73b72a7197086f76e66d592e97282d7a76a558346a34b22a109450fff32b7fc68b77e80979b7fe7ff79f91f93094e95f9a295dfff6977b632d80b4247a681a81c82b94082e94f94193492091091194c83e7b469c57b473354236114fff79e69b7a17b87fb8027a38007a980a80380c80d82f82c83cfff7a86987ab7b980e83276f81080f81183383081b8128017f09329518347ba6a658846c3592381156b73577aefff81f6b583183d81d81e92283f91293e835a3b942fff6a869d7ac81330a82083684284097084384484693692591493397384e7bb6ba58946835c23b117fff7d68147b794585184584d7bc85e94492395496084f991961fff7c67be84185078b8618629439819749529929479639a3a2b9b39b48557d76b655e476355234113669fff78a86395566b85f91386491596297897f982a4ca5da298236a969e7c7871fff8609679839949b69a59c49f7a4fa3ca2da5e9c788278c66c53b42830c1eb0ca7d8fff8529269699249569719759649859779d89849d69d5987fff7c593586f9469668a295796898697a9659539489379279169889938667da6b856f477358237116fff7c07c285469f9388477bd95897697998aa8298b9f8a7fa3a7d96a1fff7cb87278d87387496a98c97b98995a949a3ea40a2aa4d9a18807c16a357946134021f0fe7a2466fff6ac6a48588538568578658688708758b68b587687a479fff6b96907dc86788188387986c85b84a8398248178067f5a4b97c8877c86a7586465344223102fff8787af8939597bf98d996877990a2f997a5c9a7a51a6ea6d828fff7c37aa8918a39959b79a69fa9a4a7e9fba61a50a3fa2ea719d98b37cc6ab58a4693482271067c4fff87d6a06bb8258848698228218db8da8948d88d78a58d5fff7c96a268e8b48a489288587b86a8598488378268158047f3a60a1c8d67db6bc57c47835b23a119fff66f42b8a67909c38a89c59a99c8a62a72a939c6a6fa73a8447c6ae8b77ca9f9fff8959b599aa1b9d7a81a70a5fa4ea3da2ca809c98a778f66e52b42c30b1ea0c97cdfff88e47a89d88b88a8968888ba8868978ab8e98b88b98bdfff7cf8d944d8bb8af89988987c86b85a8498388278168057f4a94a1d8ea7dd6bf56c47d36124011afff8be9a88de99c57d9ad9d48dd9dba8fab6ab5ab4a91ab2ab18dcfff57e8bc9f68ae96b9b299ea18a96a83a74a63a52a41a30ab79de8e67d16b058d46e34d22c10bfff89889a77d99d99b89b999998aa7a90aa5aa4a92aa2aa1aa07e08e18eb8bfa009ccfff9ababba22a99a85a77a66a55a44a33aaa9bc89f78065f53c41d2fc1db0bafff42d54d54c54b54a54954854754654554454354254154053f48258c58156d55ffff53d52c51b50a4f94e84d74c64b54a4493aa39ce8a979167054e42e30d1ec0cb9fc8dfa0489e9e0fffa889fd8aaab3ad9ad8ad7ad6ad5ad4ad389cfff8e09aa9dd8ada199bbabaaa6a98a87a76a65a54a43a32adc9ff8e77ce6ad58b46d34c22b10a88c8c18e3fffa02a01b21aa99feab8b1db1cb1bb1ab19b18b17fff88d8e28c0a039cfadf9beabdaaca9ba8aa79a68a57a46a35b1ea1a8e87e16be56e47e35d23c11b7df6c0fff9aeb01a1eaddafe9cbadaa95afaaf9af8af7af6af5fff6aab227d09da9caade9b8abcaaba9aa89a78a67a56a45a34afba1f8ec7e46c358048136023f11e7b0fff9ac9b9aceacdaccacb9baac9ac8ac7ac6ac5ac4ac3ac2a23fffb257b1afc9d0ae19afabfaaea9da8ca7ba6aa59a48a37ad09bf8ed7d26af58e46f34e22d10c9d111faf266daf0aefaeeaedfffaebaeaae9ae8ae7ae6ae5ae4fff107b1f9dcafd668adbacaab9aa8a97a86a75a64a53a42a31aeca208ee7de6bd57a47b35a239118fff8f09c09e1a139bda11a10a0fa0ea0da0ca0ba0aa09a08a07a26fffa068b09e29d39c29b19a098f97e96d95c94b93a929918b03a158f47d36b259147034f22e10dfff5a35a257f58f59f59e59d59c59b59a599598597596595594fff59058257156054f53e52d51c50b4fa4e94d84c74b64a5494b23a248f27e26c15a047f35e23d11c7b3fff8d28d18d08cf8ac8cd8cc8cb8ca8c98c88c78c68c58c47e58f18e4fff8c28b18a088f87e86d85c84b83a8298188077f6aff9cd8ce7ad68c56b44a3292080e7fff9dfb14a14b12b00b10b0fb0eb0db0cb0bb0ab09b08b07b06a21fffb209e4b05af4ae3ad2ac1ab0a9fa8ea7da6ca5ba4aa39b16a178ef7d56b459347235123010fb27fffb366b1b34b33b32b31b30b2fb2eb2db2cb2bb2ab29b286c4fffb26b11b04af3ae2ad1ac0aafa9ea8da7ca6ba5aa49a38b37a128f57d46b359247135022f10e9f5fff9f39f29f19f09ef9ee9ed9ec9eb9ea9e99e89e79e69e5a27a16a05fff9e39d29c19b099f98e97d96c95b94a939928917b159f48d37b269157044f32e20d0ecb38b48b47fffb45b44b43b42b41b40b3fb3eb3db3cb3bb3ab39fffb35b24b13b02af1ae0acfabeaada9ca8ba7aa69a58a47a36b46a258f37e36c25a148035f23e11dfff9069059049039029019008ff8fe8fd8fc8fb8fa8f98f88f7fff8f68e58d48c38b28a189087f86e85d84c83b82a8198087f7b49a289077e66c55a4483362241120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 17 17 69 P 3033 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2890

namespace Friedland.Binary.Ex2475
def P : Array Point := #[(1730,12624,24837),(1824,13782,1327),(531,31637,16754),(996,13269,30089),(1606,27193,9939),(1983,15618,11733),(1195,29218,29758),(448,16538,4564),(578,4580,24767),(195,20263,26195),(514,32351,29811),(1091,32204,23108),(1660,19724,29563),(301,10163,3237),(1495,2417,29454),(1742,22413,10820),(967,18344,3300),(725,14227,10362),(1252,20986,29918),(419,31674,18106),(977,14507,28355),(1068,8536,2041),(1649,30097,17980),(1876,461,3057),(1474,27529,13069),(1455,27029,25725),(1369,20489,38),(1254,16174,27134),(1777,10917,7993),(1496,10657,23057),(1783,2064,6261),(1879,18597,7265),(489,26325,31705),(292,26319,17793),(918,2989,2637),(2035,10488,28675),(1041,32702,30568),(1003,3574,9878),(1129,9539,23153),(256,17939,10904),(1669,30221,17705),(417,31584,26196),(1236,17932,19256),(590,14582,3003),(1222,26147,12613),(650,18863,7934),(595,6026,6206),(1683,6119,1081),(1255,32156,21518),(533,15615,2264),(184,22241,24826),(267,28731,4901),(1892,1267,27606),(165,29432,22916),(1891,27177,17715),(1400,12822,27456),(1445,17190,9032),(1069,26596,7717),(1740,7052,29329),(1392,19327,27043),(1946,13744,18996),(564,14765,16144),(1353,21011,32646),(1435,30047,32194)]
def ops : ℕ := 0xfff004ffffff00100300500600700200900800c00b00a00d00e01100f013fff01601701201001901501401b01d01a01801c01e027fff01f02102002202302502602802402902b02a02c03002d02f03402e03203503303103603703c03afff03903803e03d03b04004104403f048042045043049fff04d04b04a04604c04f04704e05005105205305405505e05605705a05805905c05b05f05dfff06106006206306706606806406506a06906b06c06d06ffff07107006e07407307207607507707807c07907f08207a08007e07b08408107d089085086fff08808708b08a08e08f08c08d093090091095096094fff09209709a09809909d09e09c09b0e20a00a10e109f0e40e30e60e50e80e90ea0ec0ed0ee0a2fff0e70ef0f10f00eb0f20f30f80f40f50f70f60f90fc0ff0fafff0fb0fd0fe10110010210510910310410710a10610b10d10810c10f10e1101111130a3114115fff1120a811611711811a11b11911c11d11e11ffff0a712112012412212312712512812912612d12c12a12b12f12e1301321311351371331340aa138fff13613913c13b13e13f13a14014213d141143144fff14614714814914c14a14514b14d14f14e15115015515615315415915215a15d15c15b15f0a5fff16016115e16216316e16816916d16616a16716b17016ffff17217316c17517117417917717617817c17d17a17b18017e17f1821831841c41811870a6fff1c31c218a1c51c91c71c81ca1cb1cc1c61cd1ce1d0fff1cf1d21d11d41d51d31da1d61d71dc1d81d91db1dd1de1df1e01e11e21e31e41e61e718d0acfff1e51e81e91ee1ea1ec1eb1ed1f51f31f11ef1f71f2fff1f01f61f91f41f81fb1ff1fa1fc2002011fd2022031fe20520620420820920b20c20e1890a9fff20720d20a20f21021121321521221421821721621921a21d21b21ffff21c22121e22022222422322722522822622a22922e23223022f22c2341850a422d235fff22b23123323623823923a23723c23b24023dfff24123e24224724323f24424624c24d24b24824924a24e24f2502512542552532562521880abfff25725825925c25a25d25b25f26326026125e262264fff26526a2672662682772692a326c2a42a52aa2a62a72ab2a92a82ad2ae2af2b02b126b1860af26d2b22acfff2b42b32b52b72ba2bc2b62b82bd2bb2b926efff2c02bf2be2c32c12c22c42c72c92c62c82ca2c52cc2cb2ce2cd2d12cf2d22d32761960b6fff0b518c2d02d72d82d52db2d42d92d62dc2da2df2defff0b418b2e12e42dd2e02e22e32e52e62ed2e72e92eb2ea2e82ec2f12ee2f02ef2f626f18e0ad2f52f22f42f3fff2f82f72f92fc2fb2fd2fe2fa3013042ff300fff30230330530830630930730b30a30c30f31230e30d31131031431631531827018f0ae317319fff31c31331a31e31b32031d32332231f325327324329fff32132b32a32e32c32832d32f33033133233533433633733933333a33b3382791950b733d33efff33c34133f34334234034534434634734834afff34938438538638938738838b38d38c39238f38a39438e39339139d39039639534b27a1970b8397fff39939839a39e39c39b3a03a13a33a23a43a539ffff3a63a73a83aa3a93ae3ac3ab3ad3af3b03b13b23b53b93b33b73b63b43b83bb34d2781980ba34c3ba3bdfff3be3c33c03bc3bf3c13c43c23c53c83c93c6fff34e3c73ca3ce3cc3cb3d13cd3d03d63cf3d23d53d33d83d73d93dc3db3de35027c1900bbfff3d43da3df3dd3e03e23e43e13e53e33e73e63e83e9fff3ed3ea3eb3ec3f13ee3ef3f03f53f23f33fb3f43f63f93f73fa3f83fc3fd3fe34f27b1990b9fff1573ff40040240640340140540440840a40b40940cfff40d41340e41040f41615841441241741141541841a41941b41c41d41e41f42635927d19a0bcfff42142242342042442942542a42d42b42e42c431430fff42f43843243b46543a46646743c46846946a46c46e46b46f46d47047247343935828719c0c5474fff47747147547847647b47947a47c47e48147f47dfff48248648748048348448548948848b48c48d49148e48a48f49049249449843f35a27f19e0bdfff49349649c49549749a49b49949d49e49f4a04a24a14a4fff4a74a34a94a54a84a64aa4ac4af4ab4b04ad4b24b64b14b44b34ae4b543e35728019b0be351fff4b94b74b84bb4ba4bd4c24c44bc4c04be4c14bf4c335c4c8fff4c54c64c74c94ca4cd4cf4cb4ce4cc4d24d04d14d44d34d54d64333522741930b2fff4d94d74da4d84de4dd4db4dc4df4e14e34e44e74e2fff4e04e54e64e94ea4eb4ef4ec4ed4f04f24f54ee4f44f14f34f74f84f64f944035f28119d0bffff4fa4fb4fc4fd4fe4ff50250050350150850450650c505fff50750b50950a50d50e51b51054754654854954b54a54c55054e54d51944235b28219f0c055254f551fff55455555355755655855a55955d55b55c56055e565fff55f56356156756456a56256656957056c56b57256856d56e50f4343532721910b0fff57156f35d57457357757557857657957b57c57a57ffff35e58058257d57e58658158358758558858458b58a58c58d58959158e51244336027e1a00c3fff59051158f59359259459659759859959559b59a59cfff51a59d5a259e5a15a059f5a35a45a55ab5a85a75a65a95af5ac5b05aa51c4413612831a20c15ad5aefff1a65b15b85b35b65b55b25b95b75b45ba5bdfff5bb5be5bf5bc5c01655c25c15c35c45c75cb5c55c65ca5cc5ce5cf5d051d43d3622881a40c6515517fff5d12715cd5d45dd5d35d25d55d85d75d65dc52028551efff5e05d95e35df5de5e25e15e75ee5e45e65e55e85ec6395e95134353542731920b1fff3634455eb5ed5f15f35ef5f05f25f45f56285f662744afff5fa35562a5fd62c62b5fe62e62962f63063663162d63363a6385fb5224443642891a10c7521524fff63263463c63763f64263b63d64063e643641523fff52564664564964864b64764c64d64a64e65165464f6556576505ff52844736628a1a70c8fff5f81a965a6016566525fc65865b65965c66165d65f1a8fff60465e66366066466566666866766966a66d66f66e66b66c67560052a44936928b1aa0c967067367267467667b67967e677fff67867c67a67d816fff67f68268168368568668768468a68968868b68d70968e69468c69060b53944c36a2961b50d4fff5da60c69169269769869669369569970a69c69d69ffff69a69b5f76a05db6a26a16a36a76a56a66a46a870b6a96ab71b6af6055294483672861a50c444bfff6ae6b06b26b16b36b46bd6b671970c7367386c0fff6be6c14366c26bf70870d71570e70f72771171771c7107187446db60252b4563752941b30d27126ac71afff5c871d71e72071f72472a72672d72872c7296037216cc72b72ffff72e73573773973a73d7458ca8d97e97466aa5c94e8407326245164083fff36b51f6c37307336c673b73c73f73e8e97487498f7fff3685266c46c874a74274774b74c75775374d74e8cb8da7f87556cd6185374593772971b60d560e6c7763762fff7567eb6dc7547587fa7ec8e89078cc61afff7646ce7676b57667697ea7718178f88eb8dc8ce9067f97656e160952c44f36c28d1ac0cbfff75151444d75a76a76876c7727737ed7f07fc826818458fff77551675b77878477976b7ef7818197fe8017f28fb8257826cf60a52d45036e28e1ad0ccfff75c60d6d175d77477677a75978077778578379078ffff6126dd79279379478777f76f7617527437347257168cd7fb7966c56195384573762951b40d3fff6de7ee81a78882783460f8288358dd9278db8f9924fff6117fd6ea7897917ff82a81b8299098fc8ea8de8cf9288377976e261b53b45a3782981b70d66b9fff6c96e078680778e8098088398448438368628616b7fff6df79c6ca83879885384583b82c81d80a8027f390a8667996eb61052f44e36d28c1ab0ca53a7a179dfff81181079e80e80d80c80b81c82086381ffff52e7ad7bc79587086585284683d82e8218128037f492588e7a06d261d53c45b37a2991b80d7379fff6e46d376078a83f82b82f8ed9298fa908934933fff36f6bb6e77a28598777a392b86890d8fe8ef8e08d19378957a56e661f53e45d37c29b1ba0d9fff7af8558567b185b85491c84790b9199189179169157bd83e848fff79f85786b93592a87190c8fd8ee8df8d091a88f7ae6d45f95184373562751940b377077e6ecfff77b7ab7a67c37c27c17c07bf7be7cc7cb6d7fff7c57b47a979a78b77c76d75e74f74073172271393a84a7d26f16145304523712901af0cefff5336b878d7b285885d949939938946936944943942fff5316ee7a77cd89087493b92691d90e8ff8ec8e18d294885c7b36ba61c54146037f29e1bd0dcfff6d586487284c86a92c958945956955954953952951fff83084e6d086c89294793c92d91e90f9008f08e28d395a8757cf6ef62354246138029f1be0ddfff4275ea87b87a8797a488683a88488388288188087ffff7b060689342887686785a84983c82d81e80f8007f191b8857d06ed61e53d45c37b29a1b90d8fff6e86d87046e36f06f27006ff6fe6fd6fc6fb6fa6f9fff6f36e56da6cb6bc6ad69e68f6806716626536446358f18887b570162053f45e37d29c1bb0dafff6077c48a884d8a684b8a48a38a28a18a089f89e89d6227cefff89188a87386d85e84f8408318228138047f594a8a77ca6e96085274463652841a30c27b77b6fff7c77c67c97d37e17e07df7de7dd7dc7db7dafff7d17c87b97aa79b78c77d76e75f7507417327237149578947e370262154045f37e29d1bc0dbfff88b89789989894b98698598498398298198097f97efff8788a586988795994e93f9309219129038f48e58d698a8967e27056245434623812a01bf0de7bbfff97b7b86d697897797697597497397297197096f7e5fff9896d97ba95c94d93e92f9209119028f38e48d597a89a7d66f56165354543732921b10d0703fff9a89a77e49879a49a39a29a19a099f99e99d99cfff6f798b97c7d495e94f9409319229139048f58e68d79a58a97e67066255444633822a11c00dffff7d887c8b78898b58b48b38b28b18b08af8ae8ad8ac7e7fff8aa89b88c87d86e85f8508418328238148057f695d8b87d76f66155344533722911b00cffff8c88c78c68c58c48c38c28c18c08bf8be8bd8bc8bbfff8b98ab89c88d87e86f8608518428338248158067f79a98c97e87076265454643832a21c10e07ac96d96c96bfff9699689679669659649639629619609a6fff9889797a895b94c93d92e91f9109018f28e38d496a8b67d56f461353245137028f1ae0cdfff99a99999899799699599499399299199098f98e98d9aafff98c97d96e95f9509419329239149058f68e78d899b8ba7d96f86175364553742931b20d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 15 15 64 P 2604 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2475

namespace Friedland.Binary.Ex2197
def P : Array Point := #[(6918,3156,6210),(7293,3446,332),(2122,7910,4189),(3981,3318,7523),(6421,6799,2485),(7929,3905,2934),(4780,7305,7440),(1790,4135,1141),(2309,1145,6192),(777,5066,6549),(2053,8088,7453),(4363,8051,5777),(6638,4931,7391),(1204,2541,810),(5979,605,7364),(6968,5604,2705),(3868,4586,825),(2899,3557,2591),(5005,5247,7480),(1676,7919,4527),(3908,3627,7089),(4271,2134,511),(6595,7525,4495),(7504,116,765),(5896,6883,3268),(5819,6758,6432),(5474,5123,10),(5013,4044,6784),(7108,2730,1999),(5983,2665,5765),(7131,516,1566),(7513,4650,1817),(1955,6582,7927),(1168,6580,4449),(3670,748,660),(8137,2622,7169),(4162,8176,7642),(4009,894,2470),(4516,2385,5789),(1023,4485,2726),(6673,7556,4427),(1665,7896,6549),(4942,4483,4814),(2357,3646,751),(4885,6537,3154),(2598,4716,1984),(2379,1507,1552),(6730,1530,271),(5020,8039,5380),(2131,3904,566),(736,5561,6207),(1067,7183,1226),(7565,317,6902),(658,7358,5729),(7562,6795,4429),(5600,3206,6864),(5778,4298,2258),(4275,6649,1930),(6959,1763,7333),(5567,4832,6761)]
def ops : ℕ := 0x7ffffff000fff00200300500400600900a00d00100b00800c00f00efff01001201101601301401501801901701a01c01b01dfff01f02101e02002202402302502602702902c02b02a02d02e02f028031032030033036034035fff03803b03703903a03c03d03e03f041fff04004204304504404604704804904a04b04f05204c04d04e05505605005905105305405805b05cfff05d06005e05a05f061065062063064067fff06806606906c06a06f06b07806e0ab0a90730aa0ac0b00af0b40b30ad0ae0b10b50b60b206dfff0b70b80b90c00ba0bc0bb0c30bd0c10be0bf0c5fff0c90c20c40c60c70c80cb0cc0ca0cd0d30ce0d20d00d10d60cf0da0d70d40d50d90d8070fff0db0dc0de0dd0df0e10e00e20e30e40e60e5fff0e70ec0ea0e90ef0e80eb0ee0f10ed0f00f20f30f40f60f80f90f50fd0fc0f70fb0fa0fe071fff1021030ff10110410510a10910810610710cfff10b10e10f10d11211311011111611411811511711c12111915211a15315415c15815512307afff15715915615a15d15b15f16116315e162164167160165166fff16816a16b16916c16d17016f17116e17817317217617417517a17717911b07217b17cfff18017d18617e17f181182183184188fff18a18518918b18c18719118d19418e19218f19019319719519619819919c19a1a419b11d074fff1a119d19f19e1a01a61a71a31a51aa1a21abfff1a81ac1ad1af1ae1b11b21b01b31b41b51b61b81b91b71bb1be1bc1bd1bf1c01c11c91200771c21c31bafff1fb1c41fd1c62002021ff1ca2011fcfff1fe20320520420820620920b20a20721120c20e21620d21021420f21721821b1c5122079fff21521221e21322021921a21d21f21c226223fff22222722122822522422922a22b22c23122d23022f22e23223323523823423723d1c711e07523a23923623bfff23e23c24223f24124024324424524bfff24624924d24a24c24e24f25125025425625925525825725b25c25d25e2601cb12607d25a25ffff26126326226426b26626526826726c26f26dfff26e2692702a52732742782752a82722a72a42a62a92aa2ad2ab2af2ac26a1c811f0762ae2b1fff2b22b32b02b52b42b82b62b72b92bafff2bb2bd2c12be2c02bc2c42c22c32bf2c92c62c52c82cb2c72ca2cc2ce2d02cf2771ce12507c2d3fff2cd2d12d52d22d42d62d72da2d82d92dbfff2dd2e02de2df2e12dc2e32e42e22e52e82e92e62e72eb2f22ed2ec2ea2ef2ee27e1d512c0832f02f12f3fff2f62f52f72f42f92f82fa2fd2fe2fcfff2ff30330030130230630530730930b30c30430d30831030e31130a3153122711d412b082fff31330f31431931631731831b31e31a32631dfff34d34f34e35135235035335435635935535a35735c35b35f35836036135d31f2761cd12407bfff24736436535e36a36636236b36736336836cffffff36e36d36937136f24837037337237437737637537bfff37837937a37d31c27f1d612d084fff37e37f38037c381382383384385387388386fff38938a38b38d38c38f39038e39139239439339539839639939b39739a39c3202801d712e08539dfff39f3a039e3a13a63a33a93a73aa3a23a5fff3ab3a83ac3ad3ae3af3b13b23b03b33b53b63b43b73b83b93ba3bb3bf3be32d27d1cc132089fff3bc3bd3c03c13c23c33c43f83c73c53c63f63f7fff3f93fa3ff3fb3fd4003fe3fc40140240540340440640740b4084093cf3272811d812f0863c9fff40a40c40e40d41141040f4124134154144173d3418fff41641941a41b42141f41d41c41e4224234244264284254203c832427b1cf129080fff42742d42942e42a42c42f42b43743043543bfff43143343843243643943a43443c44244043d44143e44743f44344c44b3ca3282831da131088fff44444844644544f45244a44944e450454455451fff45945345845645745e45a45c45b45d46045f46346146446246646d3d03292821d913008746746546cfff46846e47046b46f4714734724794a04a249ffff4a34a14a44a64a74a54ac4a84a94aa4ab4ad4ae4b34af4743cb3222791d012707efff4b04b13cd4b64b24b54b74b84b44b94bc4bafff3d64bd4bb4c04be4bf4c14c64c44c24c34c54c74c94c84cb4ca4cd4783d432a2841dc13308afff4d14cc4cf4ce4d04d34d24d44d54d64d74d9fff4db4d84da4dd4df4e04dc4e44de4e14e24e34e64e54e84e74ea4eb47b3d132c2851df13608d4e94edfff2884ef4ec4f44f54ee4f04f14f24f3fff4f84f74f94fa4fb2534fc4fe4ff5005014fd50350250450550650a4813d232b2861db13408b508507fff50b32150d50950f50e50c51451051351132e512fff51551851751651951f52154951a52254855054b54d51b4753cc32327a1d112807ffff1dd47d54a54e54c55155255354f55455555747afff5561d255b55855955a55c55e55d55f56156456056256556652647e3d53302871de13508c523525fff56756356856b56c56956a57056d56f51dfff52b57256e57157557457357957657757a57857b58457c57e52947c3d732f28a1e113808ffff57f33158058158258357d58558858758b589333fff58658a58c58f58d58e5945915905975ff5925935955965985284863d833428b1e213909059a59d59959b5a359c5a25a05a4fff5a55b15f3fff5a15a65a75a95b05ab5aa5a85ac5f15ad5f25b25b35b45f45b652747f3d933728e1e513c093fff5ae5b55ba5b75bb5bd5b95b85c05be5c45bffff5c15c25c35c65af5c75c85cc5cf5ca5cd5ce5f55d85d260c5cb52e4823da33628d1e413b092480fff5d05f85f65f75fb6035fa5f95fc6025fefff60160047660760660460960860560e60d60f60b7526106185e452a4923e93402971ee14509c611614613fff59e6156126256196aa61a61b6a761d5d161c61e61f620fff61662262169a62369b6266a969c62759f4f644d3a42fb2521a9100057fff3df52462c62962e62862b62a62d62f630635fff3dd52c63263363963764163463663864063c63a64e6a864c5d752f4833de33528c1e313a0915d363f63b648fff64363d6446426467ee64d7ec5c5fff65964564a64f69f6ac65a69e7ef6ad74365c6ab6a56745d953048b3dc3392901e713e095fff64751c4886526736a06ae6b46b76b66b56c2487fff6a151e6b86c16b96ba6cf6c675e7517447fc7856c365b5db5314853e033a2911e813f096fff69d4896496a26c86c76ce6c56b26d06d26d3fff48c6506dc6c46dd6bb6db6d16cd6c06b36a680676a6f565d5e553b4933e23412981ef14609dfff6756607506bc6de6d55da6e86e07457ed7f9fff5dd65165e65f6616666bf6e16e975f7547476d97616d46785de53d4943ea3422991f014709e655fff6636806df6ed6e26f876c6f676e79275d653fff6776676646af6626e777876f76275574882076b6ec6695dc53348a3e133828f1e613d09453c6ee6d6fff6ea6f76fa7006eb6f46ef7936fbfff53270770f6f974679577177977376475774a82174c70466a5e653f4963eb34429b1f21490a03edfff67a66b6c96cc7597537588077fb823808fff3e36576766f07897a36fc82579680b7fe7f182e7bd6fd67c5e95404973ee34529c1f314a0a1fff71176d78470278b78681877b81681581481370174b777fff70376579983082277280a7fa7f081778870566c5c95204773ce32527c1d312a0816da6e667dfff6e370d70872172071f71e71d71c66ffff72371470b6fe6f16e46d76ca6bd6b06a383277c72e6855e053448e3e533c2931ea141098fff5376546f371278778d83f83183d82f83b82dfff53568270972a7b97a083382481980c7fd7f283c78c7136565e854349a3f134829f1f614d0a4fff66d79179f77e79882684c83a84a849848847fff76678066879a7ba83e83482781a80d7ff7f384e7a272b6845ed54449b3f23492a01f714e0a5fff4695bc7a77a67a57067b07af7607ad7ac7abfff7105d47bb46a7a179478a77a7707637567498097ae72c6815e753e4953ec34329a1f114809ffff67e67069667968368669269169068f68e68dfff68767b67266565864b63e63162461760a5fd8007b27156935ea5414983ef34629d1f414b0a2fff5d57227ce77f7cc77d7ca7c97c87c77c67c55ec729fff7b87b479e79b78e78177476775a74d8407cd72867f5d652d4843db3322891e013708e717716fff72572472772f73b73a739738737736fff72d72671970c6ff6f26e56d86cb6be6b16a484b7bc73d6945eb5424993f034729e1f514c0a3fff7b57bf7c17c084187487387287187086f86efff7a47cb7977b184d84483782a81d8108037f68787be73c6975ee54549c3f334a2a11f814f0a671bfff86b71866e86886786686586486386286173ffff87767171a85084383682981c80f8027f586a7c27326895e25394903e733e2951ec14309a695fff89289173e87588e88d88c88b88a889888fff68b87986c73085284583882b81e8118047f788f7cf7406985ef54649d3f434b2a21f91500a7fff7347a87db7b37d97d87d77d67d57d47d37d2741fff7d07c37b67a979c78f78277576875b74e8517dc73368a5e153848f3e633d2941eb142099fff7ea7e97e87e77e67e57e47e37e27e17e07dffff7dd7d17c47b77aa79d79078377676975c74f8937eb7426995f054749e3f534c2a31fa1510a870e85f85e85dfff85b85a859858857856855854890fff87686970a84f84283582881b80e8017f485c7da7316885df53648d3e433b2921e9140097fff88688588488388288188087f87e87d87c87b894fff87a86d86085384683982c81f8128057f88877de73568c5e353a4913e833f2961ed14409b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 13 13 60 P 2320 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2197

namespace Friedland.Binary.Ex1440
def P : Array Point := #[(638,1047,3039),(368,3258,2829),(966,3447,3031),(668,3778,2172),(30,3443,1908),(795,3864,1021),(665,213,3691),(161,464,1523),(481,3558,1010),(390,2228,418),(588,1022,54),(749,888,1672),(287,746,3754),(889,3137,1596),(164,3121,3266),(74,569,2532),(633,1823,519),(136,8,3983),(893,22,858),(793,883,3933),(1006,680,3574),(171,1185,1285),(985,815,2209),(898,2777,2563),(210,745,3855),(992,2829,807),(990,3954,3661),(393,1224,89),(370,1700,680),(959,597,1081),(67,1360,1235),(838,2471,2401),(4,2442,2777),(725,1385,271),(318,1456,3353),(314,1970,2853),(324,757,1972),(484,2887,722),(59,1050,3995),(962,94,3889),(768,1465,3461),(414,75,2249),(807,1716,1500),(386,2370,3446),(10,1855,192)]
def ops : ℕ := 0x1000002003fff00400500700800600900b00efff00a00c00f01001200d01501301601701101401801a01901b01c01e01d020fff01f02102402202302602502702802e02afff02902c02d02b03003103203303503703403603803a03d03c03e04203f04303b040fff04404104504704804904b05604604c04afff05005404e04d05505704f05105805905b05a05c06006106405d06505e062fff06306706606906c06d09109509009809209409309609709afff09909d09b09e09c09f0a00a30a20a50aa0a10a40a60ad052fff0a80a90af0ab0a70ac0b00b10b50ae0b30b6fff0b70b20b90b40b80bb0bc0bd0ba0c10c30c00c50c40be0c70c80c20c6078fff0ca0cb0cd0ce0d00d10cf0cc0d20d30d50d40d70d80d60dcfff0da0de0d90dd0df0db0e00e40e50e10e20e70e80e90e3053fff0eb0ea0e60ee0ed0ec0f00f10f20f30f40f7fff0f60f512012112612312212412512c12a12812712d12912e1301310fb06b12f132fff13313913513413813613b14213afff13c13d13f14413e14014114514614814714915014b14a14c14d1511530f907a15dfff15415515715215c15615816216015e15f163fff16116a16416b16616e16816d16c1741691b61b41711761b31750f8068fff1771b01b11b51b21b71bb1ba1b91b81c1170fff16f1bc1bf1bd1be1cd1c31c01c41c21c51c71c61c81ca1c91cc1780fd07bfff1cb1cf1d01d11ce1d21d61d51d31d91d41d7fff1d81da1de1dd1db1dc1e01e21e11e61e31e51e71e81ec1eb1e417210a07c1ed1ee1eafff1f11f01f31ef1f21f41f61f51fafff1f71f81f91fd1fb1fc1fe2012022002031ff204207205208209180108079fff18116517a17917b18217c18319a199184fff19b18718517d17316715b14e14313712b20d20a20620c20e21020b19810907dfff21121221321621b214242240218241243fff24524724622a24b24424824924c24e24f25225324d25125025522919c10c08422bfff25725425925c25b25825a25e26425d25ffff21926526826626726926b26d27026c26a27227427327627521c1860fc06f277fff27127b27d27827c28028227e281283284287fff28927f28528828a28b28d28e28f28c29329030c30d2912151880ff07010d295fff29829429629a29729929b2a12a010bfff29c2a42a52ac2b82ba2d12d22bc2d32d42d02d72d62d52b921d19d10f07f2d92dc2d822d2dafff2dd2de2df2db2e22e021ffff2e42e32e12e530f2e72e82e62eb2e92ea2ec2ee2ef2f22bd22e19e10e07efff18c2a22f12f02f32ed2f52f62f72f42f8fff2fc1892602fa2f930030230130730430331130530639d3082a322819f114085235310fff30a30e31430b31631231331531afff31722031831931b31c31d32131e32231f3203233263253282bf2301a0110080fff32732d32a33132e33332b324332348334330335fff33633834a34b34934f34c36c36036136234e36333c2a622218d102072fff36436536636936836736e3703a236d39cfff36a36f3713733723a037438437537637937837a37c3d93542bb2341a4118088fff3372ad37b38037e37d38637f385382381261389fff33938739138838b38a38c39239438d39039339f3402b022319010007322cfff35039822f39539e3963a43a33d83a5238fff3a12173a83af3a93ad2fb3aa3ab3ac3ae3dc42c3da3522be2321a2112082fff33d3b23b13b03b43df3b63db3c03f03e23583b5fff3f23f43b73f13f33fc4983fd3f53f63f73f83b93422b3225192103075fff3a61053ff3c34003fe48048149942e4bc11548dfff40249a4083b839a49b49c49d4a44bd4b14033ba33e2ae21e18e0fe06e40c15afff40939740a48540b48248c51151019340d3e840442042d43cfff4a849e42248442f4904243993092791e91590c9039fff2fe2fd41c41b41a3e441841741641541435546834333b32c401431421fff40f4053f95284a541d38e2ff26f1df14f0bf02f18f423fff43243043532946943343851d51c426fff19543433f42543948651252948e51851e4be46a3dd3512c12311a1111081fff3bb3bd3c83c13c23c53c43c63ce3cd3cc3e53defff3c73bc3b33a739b38f38337736b52a4c945d3d43442af224194104074fff1a541141042740e41947843a43e43b444fff46d45c18b42844043742941f4134073fb5244a944c3c93562a72361a6116086445fff3cf5544bf4c04c14c84c354e54d54cfff4913d04464aa4b04c24ce53452c5205145504d44743e93592a82391a9119089fff3d543f4644934924b54b445e4a64ed4ec3cb46cfff4434834ca4c642b4ae49f49648a48f4ba4473d23452b22271971070773d7fff4415483d345f43d5354875425415403e646bfff4cc3be4485534a253b52f5235175444f04633d63462b422619610607634746046256055f4a7fff55c4ab53655955847934dfff4cd4494d955154553952d52151555d4f14613d13412b122119110107146f5023e1fff4b64fe4fd4fc4b34b24f94f8fff3e04f44704d54d04c44b84ac4a049448853c5004753ec35c2c023c1a811c08c44b4d2fff4dc4cf4da4e54d84cb4d64e14e0fff4fa4ee44d4d74d14c54b74ad4a149548955a4e24763e735729d2371a711708745bfff45945845745645545445345245145047c46e466fff44a44243642a41e4124063fa5384e445a3ca33a2a921a18a0fa06afff17e44e56c56b4dd5695684db5665655641ac4724e84f6fff56255654a53e53052651a56e4de44f3bf32f29f20f17f0ef05f46757afff5785474b95755744ef572571570fff5014654e656a55e55254653a52e5225165764f247a3ea35a2b523a1aa11a08a263fff2b72cc2ab2ca2c92c82c72c62c52c4fff2c22b62aa29e29228627a26e26225624a5324ea47e3ee35e2ce23e1ae11e08efff5864775845835825815804f357e57d57cfff4714e957956d56155554953d5315255195854f547d3ed35d2cd23d1ad11d08dfff59e59d59c57759a5995984e3596595594fff4fb57f57356755b54f54353752b51f5135974e747b3eb35b2cb23b1ab11b08bfff50e50d50c50b50a509508507506505504fff4ff4f74eb4df4d34c74bb4af4a349748b59b50f47f3ef35f2cf23f1af11f08ffff59259159058f58e58d58c58b58a58958859ffff58757b56f56355754b53f53352751b5935034733e33532c32331a3113083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 12 12 45 P 1530 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1440

namespace Friedland.Binary.Ex512
def P : Array Point := #[(61,152,140),(34,95,235),(155,122,161),(149,17,156),(4,233,215),(121,67,142),(60,50,255),(184,121,139),(215,141,122),(102,164,221),(39,60,163),(39,223,238),(134,100,190),(4,172,199),(17,41,195),(246,152,11),(78,200,8),(211,222,69),(122,153,185),(236,225,100),(183,202,236),(110,102,187),(206,148,114),(247,240,35)]
def ops : ℕ := 0x5fff001fff00000200600800900300700400c00b00a00dfff01200e00f010019014fff0110150130170160180c001c01b02001a01e02201d01ffff0400240230250210330c1026fff04204104604404504704804904c04304e04a04d029fff04f04b050093052051053fff0560600540570550c905a0c405805905b0c605c05d02805ffff06506305e064061066fff062fff0680730690810c208008208308508808906a02afff08606b08a08d0c50c30cafff06c0c80cb0d80cc1000c70d21010ce1020cf090071031092fff0991090d10cd0d3182fff09508b0d01801840d61c00d41880d510a0d708e07a03a0d90db0da0defff0dc0dd190fff0df0e00e218c0e10e31810e918910810b0ea098070030fff0e40eb194fff0e80f0191fff1030ec0f110c18a18b183192193fff10d0f80a307802bfff1101141041131111121160fa105fff0e611b11510e1061c11191171180ed0a006d02cfff09609efff09b09a0a90a1ffffff0a809109c09408c0841d11991401200f90ab079038fff1981221211231a01d01c2128fff19c12511c1d31431c31da19a1531300f30a4074034ffffff10711d14b09d141148fff0a2fff12411a12610f12a1d819d1421380fc0a507c03cfff0ac12911e12b12d15015813a0aafff15911f1551491451e819515a12e0ee0ae06e02dfff1391851ac19b1a21a11a8fff1331a91a519e19618d1861d91b815b13b0fb0b007b0391bafff1bb1bc1db1d21f91f8fff1ab1eb1a31de1d618e1c61fb1bd16313c0fd0b307d03bfff1ce14d1511cb1ca1c91c81fafff1e91521dc1d414a1c41cc1aa15d1320f20b2072032fff02e16512c16b16016916803d134fff16215c15414c1441ea1ae16a12f0ef0ad06f02ffff1a61ad1b41b31b21b11b01b9fff1af1a419f19718f1871ec1b51611310f40b1075035fff0b40bd0bc0bb0ba0b90b8fff0b50af0a609f09708f0871fe1be16c13d0fe0be07e03efff1e60e51e41e31e21e11e01fc0f51edfff1dd1d51cd1c51e51a71641270e70a7067027fff1ee1f51f41f31f21f11f01fdfff1ef1e71df1d71cf1c71f61b616d1350f60b6076036fff13617517417317217117013efff16e16615e15614e1461f71b71761370f70b7077037fff17e17d17c17b17a179178fff17716f16715f15714f1471ff1bf17f13f0ff0bf07f03f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 8 8 24 P 567 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex512

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness3888 : BoundedSquare 12 18 :=
  LiftTwo.bounded 12 18 Ex3888.P 4057 Ex3888.ops (by decide) (by decide) Ex3888.check

theorem witness2925 : BoundedSquare 13 15 :=
  LiftTwo.bounded 13 15 Ex2925.P 3068 Ex2925.ops (by decide) (by decide) Ex2925.check

theorem witness2890 : BoundedSquare 10 17 :=
  LiftTwo.bounded 10 17 Ex2890.P 3033 Ex2890.ops (by decide) (by decide) Ex2890.check

theorem witness2475 : BoundedSquare 11 15 :=
  LiftTwo.bounded 11 15 Ex2475.P 2604 Ex2475.ops (by decide) (by decide) Ex2475.check

theorem witness2197 : BoundedSquare 13 13 :=
  LiftTwo.bounded 13 13 Ex2197.P 2320 Ex2197.ops (by decide) (by decide) Ex2197.check

theorem witness1440 : BoundedSquare 10 12 :=
  LiftTwo.bounded 10 12 Ex1440.P 1530 Ex1440.ops (by decide) (by decide) Ex1440.check

theorem witness512 : BoundedSquare 8 8 :=
  LiftTwo.bounded 8 8 Ex512.P 567 Ex512.ops (by decide) (by decide) Ex512.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3888
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2925
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2890
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2475
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2197
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1440
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness512
