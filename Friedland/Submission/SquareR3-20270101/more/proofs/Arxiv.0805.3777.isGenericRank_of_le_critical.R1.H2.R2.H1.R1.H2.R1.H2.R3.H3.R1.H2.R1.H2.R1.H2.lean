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

namespace Friedland.Binary.Ex3757
def P : Array Point := #[(6918,50495,99347),(7293,55126,5307),(2122,126546,67014),(3981,53076,120355),(6421,108771,39756),(7929,62469,46931),(4780,116872,119029),(1790,66151,18255),(2309,18317,99065),(777,81051,104780),(2053,129403,119243),(4363,128816,92429),(6638,78893,118249),(1204,40652,12946),(5979,9666,117813),(6968,89652,43280),(3868,73376,13200),(2899,56908,41445),(5005,83942,119671),(1676,126696,72421),(3908,58025,113418),(4271,34144,8164),(6595,120386,71920),(7504,1841,12226),(5896,110113,52275),(5819,108115,102898),(5474,81955,150),(5013,64695,108536),(7108,43665,31970),(5983,42626,92228),(7131,8256,25044),(7513,74385,29060),(1955,105297,126818),(1168,105275,71171),(3670,11956,10545),(8137,41951,114700),(4162,130807,122269),(4009,14295,39512),(4516,38154,92611),(1023,71755,43615),(6673,120882,70817),(1665,126333,104783),(4942,71727,77021),(2357,58326,12011),(4885,104587,50450),(2598,75452,31734),(2379,24101,24824),(6730,24476,4322),(5020,128621,86070),(2131,62460,9056),(736,88962,99301),(1067,114921,19602),(7565,5065,110423),(658,117726,91662),(7562,108706,70858),(5600,51288,109821),(5778,68757,36128),(4275,106382,30868),(6959,28207,117315),(5567,77307,108169),(7781,54975,75982),(2255,59057,64574),(5409,84043,130582),(5737,120186,128774),(6499,46841,10797),(2657,80319,15120),(3985,76950,82595),(2747,110767,24954),(1991,2125,95878),(2221,15354,92450),(1807,48767,104148),(1397,43587,55854),(6684,8152,13187),(6416,19184,112109),(5716,28676,5929),(6694,75218,83127),(7455,122752,70019),(4933,89207,9699),(219,16312,83231),(1545,79474,108802),(4719,15689,51277),(750,48515,109294),(8033,15211,4770),(4961,2836,25506)]
def ops : ℕ := 0x1ffffff002fff000fff00300500600400700a00800b01600900c00f00d01001200e01101401301701501a019fff01801f01b01e01c01d020021025023024022028026027fff02902a02b02c02e02d02f03003303103603203403503703803903a03b03d03e04204504403c041fff03f04004304704904604804b04a04c04d04e04f050052054053fff05605805105705d05a05905c06005505e05b05f06406106206306506706606806a06c06e06d06b070071069fff06f07207407307607807707507a07e07b07907d07f08007c081085fff08208808408608b08308c08708908a08e08f09008d09209309409609509709a09b09109909809cfff09e09d09f0a10a30a40a00a20a50a60a70a80ab0ae0aa0b1fff0a90ac0b00b20af0b30b40b50ad0b60b90b80bb0ba0bc0bd0be0c10bf0c00c30c50c70c20ca0c40c90cc0c6fff0cd0c80ce0cf0d20d30d01220d112112612312512412712d12812b12afff12e12c13512913212f13013113313413813a13713613913d14013b13e13f14414114213c1430d514514e146fff14814914a14d14b14c14714f151152150154157fff15b15515315815615c15915d15e15a15f16016116216516616816416716916e16316a17216b17017416d0d6fff16c16f17617117c17a17317517717817b17917d17e18117ffff18318418018218818518618918718a18e18b18d18c18f19419019319219619519119819a19719919b1a20d4fff19c19e19d1a119f1a01a31ab1a41a51a61a71a81a91aa1b0fff1b41ad1b11ac1b31af1b61ae1b21b51b91b81b71ba1bb1bc1bd1c01bf1be1c31c11c41c51c21c61c81c90d71cb1c71ca1cefff1d01cc1cf1d31cd1d21d51d11da1d71d61db1d41ddfff1d91dc1df1de1e01e41e31e11e21e51e61e81e91e71eb1ea1ed1ee1f21ef1f01f11f71f31f41f50d8fff1f91f61f824224424524324624724a24824924c24d25124b24e24ffff25225025425525825925325a25b25625725c25f25e25d26526026126326426626226726a2681fb0da26926b26efff26c26d26f27027227127527327427827927627727b28027c27dfff27a27f27e28428128328528828228d28628928728a28c29028b28e29129428f2922971fa0d9295fff29329629929c29b29829a29d29e2a229f2a12a02a32a52a4fff2a72a62a82ab2aa2ac2a92ae2ad2af2b02b32b62b22b42b12b52b82b72b92ba2bb2bc2bf2bd2be2000dffff2c52c02c42c12c22c32c82c62c72ca2c92cf2cb2cc2cd2ce2d1fff2d32d02d42d22d72d52d82d92d62dc2da2db2dd2e12de2e32df2e02e42e22e62e52e72e82eb2e91fe0ddfff2ea2ed2ef2ec2ee2f02f12f52f22f32f42f62f72f82fc2fa2fd2fb2fefff3003023012ff30430330530b30c30730e30830930630f31230a3133113153103213163191fc0dbfff31436331831736531f36736636436836a36b36936c36d37636e36f373370374fff37a37137737537b37837937237c37e38138037f38537d38238338438838938730d1ec0cb38a38bfff38638e38c38d38f391390392393394397396395398fff39d39939e39a39b3a03a439f39c3a53a13a73a63a83a23a33aa3a93ac3ad3af3ab3ae3b13b23b031a2010e0fff3b43b63b53b33b73b93bc3bd3b83bb3ba3be3bf3c03c23c3fff3c53c13c63c43c73c83c93ca3cb3cc3cd3cf3ce3d03d43d13d33d53d63d23d73d93dc3d83db3dd31b2030e23df3da3e2fff3de3e43e13e63e33e73e53e93ea3e03ec3e83effff3eb3ee3f03ed3f23f43f13f53f33f73f63f83fa3fc3f93fd3fb4014003fe4023ff4054044034063222020e1409407408fff41240a40d40f40e41041141541441341741641941dfff41841c41f42142042441e42242542b42642842342742a42c42d42942e43342f4354314324343201ff0defff43843743043943643b43a43d43c43e442440441484485487fff48848648b48948a48d48c49048f48e49549149649249349749449849b49c49949a49d49e49f44331c2040e3fff4a24a04a44a54a64a14a84a94ab4aa4a74ae4b14a34af4adfff4b24ac4b04b44b74ba4b54b34b64bd4bb4b84b94be4bf4c04c44bc4c34c54c14c64c24c84c94453252070e64ccfff4ca4c74cd4ce4cb4d04cf4d14d34d24d64d44d54de4d74d8fff4d94da4db4e04dd4df4e14e34e44dc4e24e54e74eb4e84e94e64ea4ed4ec4ee4f24f34f04463282080e7fff4ef4f14f54f64f94f44fa4fc4f84f74fb4ff4fd5004fe502504fff50350150550650f50750b50950a51050850d50e51350c51151251451551751a5165185194473232050e4fff51b51d51c51e52051f52152252452552652352a52852b52cfff52952753452d53352e53153552f53053653853a54053253e53953c53754153f54654253d5434443312100effff54454554a54854b54954f54754c55054e55154d553555552556554fff55755955855e55a55b55d55c5615a555f5a85aa5a65ad5a75ab5ac5a95b15af5b05624483272060e55bc5b3fff5b25635b45ae5bd5b65b55b85b75bb5b95c25ba5c4fff5655be5c15bf5c35c05c75c95c65c85ca5c55cb5cd5cc5ce5d25cf5d35d65d15d05d45d556444a32a2090e85d8fff5da5e05d75db5d95dc5dd5df5de5e25e35e45e15e55e6fff5e85e95ea5eb5e75ec5ed5ee5ef5f15f05f25f45f35f55f85f75f65fa6045fe5f95fc5fb56644b3262110f0fff5fd6026006055ff60160360660760860960a60b60c60f60e611fff61061461261561360d61961661861b61761a61c61d61e61f62062162262662462362556745132920f0eefff33062862762962a62b62f62c62d63063462e632633631635fff63763663931d63863d63e63c63a63b64063f64264164464864a64564664764964364e64b5724493322120f1fff64d65064f64c65165265665365465565865b65965d65765ffff66065a65e66166266566466666a66766366866f66966c66e66b67066d67167267467767356844c32420a0e9fff67567b67667867a67c67d67967e67f68368268868068968468668c6c66c7fff6c96ca6d16c86cd6cf6ce6cb6cc6d46d36d26d56d06d76d86da6d66d968156043f31e1fd0dc6db6dcfff6dd6de6e06df6e26e16e56e36e46e86e66eb6e96eafff6e76ef6ec6ee6f36ed6f16f26f06f56f76f46f66f86f96fb6fa7036fd6fc6fe70070168a5694543342130f2fff7046ff70870270570970670770c70a70b70d70f70e710711fff71371471571271671771871b71c71971a72a72071d71e72171f72372472272572672768556a4523362150f456c72d728fff72972c72b72e73672f730734731733732737735573fff73973873a73d73c73e73b73f74374274074474874774b74574175174974a74e74c68b5744533392180f7fff45556b74674d74f75275075675375775875475575a75975dfff45a57875f75e75b75c76076176376476276976576676776876b76a77177276c76f7706955774563352140f377376e774779fff77577677777a77e77c77877b78078478278578178afff77f78378778978678878c78e78b78d79478f7907937967917927977997957986875764573332160f579a79bfff79c79d79e7a37a67a479f7a77a57a87aa7a97ad7ae7e97abfff7e77a07ea7ec7e87eb7ef7ed7f07ee7f17f27f37f77f47f57f67f97fb7fd7ac69857545b33a2190f87f87fafff7fc8027fe7ff80180580080380880480680780980cfff80b80a81380d80e81180f81281081781681581481881981a81b81f81c82181d81e7b568d57c45e33d21c0fb7b6fff82082282582782482d82682382882b82982f82a83482cfff7b783282e83083383583183983683783b83883a83d83c83f83e8408418428438467b869758045f33e21d0fc693844845fff84784884b84984d84f84e84a85185284c853850855fff69485785885485985c85b85a85685e85f85d8628608618638658648668678687b969657f46033721e0fdfff86986a86b86c86d86f86e871870874873876872877879875fff87887a87d87e87b87c88088188387f88588688288488788888988a88e88c88b8917be69957945c33b21a0f9fff40b76d88d89388f89489089289589889989d89a89b896897fff7ba89c8a889f8a08a140c8a28a48a38a68a58aa8a98ab8ac8a78ad8af8ae8b18b07c069d57b45d33c21b0fafff8b28b38b58b48b78b68b88bb8b98bc8be8ba8bd8bf8c08c5fff8c18c98c78d890c90990890e90d90b90f91490a9109119169129139159179198c47bb69a57a4593382170f68c6fff91b91891a91c91e91f91d920925921926928922923924fff92b9298cd92792a92c92e92d92f93093193393293493593693b93793d93c9388d67bc69c57d46233f2200fffff93e93994093f93a9429439418c294494594794694d94a9488ccfff94b94c94f95094e95495294995195395695595795c95895b95a95d95995f8d57bd69b57e46334222110068efff8c38c895e96296096396196696496596996896b96a9678db69e96cfff8ce96f97096e96d97197297397497597697797997a97c97897b9828ca7af69157044f32b20d0ecfff97e97d97f8d798498098198798398598898998698b98c993fff8dc98a98e98d99198f99699099299599499999799899a99b99c99f99d9a299e8e67bf6a0581458343222101fff9a19ac9a49a69a79a39a89a09a59a99ab9aa9af9b09b29b19adfff9b49b99b39b59b89bb9b69b79c09ba9bc9c19bd9c3a299c29c69c59cd9c48d97b469f5834643442231029ca9c89c9fff9c79cc9cb9d59cf9ce9d19d09d49d69dc9d89da9d99d79dbfff9dd9de9e09ae9df9e29e69e79e39e99e59e19e89ed9f09ee9ea9eb8cb7b068f56e44d32c20b0eafff9fb9f66a49f79f89efa2ba2aa2fa2ca32a2da2ea30a31a33fff6a6a3ca34a38a35a36a3aa3ba37a41a3da42a3ea3fa40a43a45a44a49a479f18f77c16a5594465352231110fff9ec9faa4ba46a48a4ca4ea50a4da4fa51a52a53a56a54a55fff9f99f4a5aa5da57a58a59a5ca60a5ea63a5fa62a64a61a65a67a66a69a689ff8da7c26a2585466345224103a6aa6bfff473a02a6da6ea6fa70a71a72a75a76a73a77a74a79fffa01a78a7fa7aa7b41ba81a82a7ea83a84a85a80a86a88a89a87a8da8ca8f9fc8e27d66b75844753542331128d18d3fffa7c56da8aa8ba90a91a93a94a95a97a92a96a9ba998de5868e0fffa9ca98aa0a9da9aa9eaa1aa2aa4aa3aa5aa8aa7aa6aadaaaaab9f28cf7b169056f44e32d20c0ebfff3417c69fdaa9aacab1aaeab3ab4aafab2ab5ab6abaab7abb7c7fffab832eab9a07abdabcabfabeac0ac4ac6ac5ac2ac7b4aac3ac9ba4acba008e77c56a15894683472261058df8e1fffacaac8acfacdaccad0ad1ad3ad4ad5ad6ad8ad7ad98e9fff8e3adaadbaddadeadfadcae1ae4ae5ae8ae6ae7ae9aecaeaaf7b4baf6a0a8e87cb6a7587469348227106fffaee58aaf5aceb4fb4c9feb50af8b4db4eb51b55b54b52b56596fffa18afbb59afcb5bb5eb53b5cb60b5fb5db66b61b6ab62b64b67b63af9a098ea7c36aa58b46a349228107affafaafdb6eb6cb65b74b6fb6dfffb73b70b71b72b76b75b7dfffb01b7bb08b77aebb7eb78b7fb80b83b9fb84b81b82c7cb86b85c6bb87afea0d8fa7d86b8597476355234113fff9d2a03b8fb88b8cb8eb90b91b93b89b99b97b92b94d8dc7ffffb95b969f3b989d3ba5ba1b9aba0b9dc8dba3ba8baac6cd8cd9dc7dba2b17a1a8fb7d96b55984773562351147dafffbabba9ba6bb2bb0bb1bb3ba7baebb4bb7c90c8fc8ed8ffffbb6bb57b2bb8bbabbbbbcbbfbc4bc2cc2bc3daebb9c81c6ec91c92bc1b18a0c8eb7ca6a9588467346225104bc5ae2bc6fff9bebc7bd4bc8c6fbd3bd6bd2d90dbfbd8d9edafbcaa0bbd5b06bd7ca1fffbd9be3cd4cb2cc0cc3dc0db1da0d91dd0cf6be5ae09bf89e77d65c53b41a2f91d80b7fff6ab8ddb00bdbbddb09bdcbf4be8be9da1dc2dd3c6dde2de1fff6a88e4b02b19bebbe7bf7c70c93c71c80dd1dc1db0d9fd8ede3c82bf8b0aa1b8f97db6b9599478357236115a0eb07c73c72fffc74c9fb1aca0bdec9edb3dc3df5dd4df3de6a1cfffbe4b1bbf5aedc94c7eca2c84cc4de4dd5dc5db4da2d92df2cc1bf9b1fa088ec7cf6ac58d46c34b22a109fffbec8d07ccbe6bedbfac07ca3c83ca4ca5cc5d07cd3cd2cd17c9fffbfd8d2bcbc96c0abfec85ce3cc7cc6ca7ca9c95c87c76de7cd5c05b0ba128ed7c86ae58e46d34c22b10afffbcc7cdb0dbcdbdabeabeebc9c06c0bbf6c09bfbc0cc17c08fff7d0b1dc16c1fc0ebffbf3be1bd1bc0bafb9eb8db7cb6bb5adc4ce5c18b29a198f87d76b6595474353232111fffb1ccd6ce4c10cd7ce7a0fce2ce6da3e19db2de5df8e15e14fffa11cb0b1ec27cc9ce9cf4cd8ce8df4de8dd7dc6db5da4d93e1ad05c39b20a1d8fd7dc6ba59a479358237116af1fffb03b2bbfccb3c04cb1ca6cf5cf3cc8d19d18d17d16d15aeffffb22c14b04d26c1bd04cf7cebcdaccbcafcaac99c88c77e16d1cc38b28a108ef7ce6ad58c46b34a2291088fcc1cc0ffffcbbc98c11cb8cb4cb6cb5cbacd9d29cddd49d48fff8eec15c2ac0dd27d1bd08cf8cedcdcccdcbccabc9ac89c78e17d4bc19b0ea1f8fe7dd6bc59b47a3592381176bbfffb25b0fbd0c00cefcb7cccdf6e1bdf7e29e28dd2e26e25fff6afaf3b2ac1dd0dd2fc28e1dd1edfbdeadd9dc8db7da6d95e2bd51c3bb24a219007df6be59d47c35b23a119fffc29d09d0ac2dd0fd06e0ccf9df9e09e08e07e06e05e04e03c3aceecfafffc1ad0bd21e27e1cd28dfade9dd8dc7db6da5d94e0ad4ac2bb109f58d47b369257145032f20e0edbe2bf2b2cfffbefc25c20c41c40c3fc3ec3dc3cc4cc4bc4ac49b13fffc43c30c23c12c01bf0bdfbcebbdbacb9bb8ab79b68b57e2ecfcc52b31a148f07d26b159046f34e22d10cfff8f3af0c03c2ed0cd11e3fe2de2ce3ce2ae3ae39e38e37e36fff8f1b2ec21c4dd4cd2ce2fe18e0ddfcdebdd6dc9db8da7d96e3ed10c2faf2a1e9037e26c15a047f35e23d11cfffb11d1ad2acfed20e1ee50e3be4ee4de4ce4be4ae49e48e47fffcded00b0cd22d4ee3de30e1fe0edfddecddadcadb9da8d97e52d2dc4fb2fa259047e36c25a148035f23e11dfff7a19e4d33d32d31c1ed40cead3ed3dd3cd3bd3ad39d38d37fffc2ca04d4f7a2d2ed1dd0ecfbceccdbccacb9ca8c97c86c75e0bd3fc50b2da208ff7de6bd59c47b35a239118fffb26b14b46b21b30b32b42b41b40b3fb3eb3db3cb3bb3ab39fffb33b23b16b05af4ae3ad2ac1ab0a9fa8ea7da6ca5ba4aa39ddbd42c31b43a229017e06bf59e47d35c23b11afffa05c42d66cffd64cfdd62d61d60d5fd5ed5dd5cd5bd5ad59a24c4efffd4dd44d2bd23d12d01cf0cdfccecbdcacc9bc8ac79e40d65c48b27a068e57c46a358246134021f0fec33c32fffc45c44c47c53c63c62c61c60c5fc5ec5dc5cc5bc5afffc51c46c35c24c13c02bf1be0bcfbbebadb9cb8bb7ab69b58e4fd50c65b44a239027e16c059f47e35d23c11bfffd45d53d55d54e41e84e83e82e81e80e7fe7ee7de7ce7be7afffd30d63d1fd41e51e44e33e22e11e00defddedcddbcdabd9ae88d52c64b47a269057e46c35a248136023f11ec37fffe77c34b12e74e73e72e71e70e6fe6ee6de6ce6be6ae69c67fffe87b15c36e54e43e32e21e10dffdeeddddccdbbdaad99e76d56c56b35a168f57d46b359247135022f10eb45fffeaaea9c66e85ea6ea5ea4ea3ea2ea1ea0e9fe9ee9de9cfffb37e89e78c54e56e45e34e23e12e01df0ddfdcedbddacd9bea7d67c68b48a279067e56c45a348236124011ffffc58d34d77d43d75d74d73d72d71d70d6fd6ed6dd6cd6bd6ac69fffd68d57d46d35d24d13d02cf1ce0ccfcbecadc9cc8bc7ae55d78c57b36a158f47d36b259147034f22e10dfffd8ad89d88d87d86d85d84d83d82d81d80d7fd7ed7dd7cd7bfffd79d69d58d47d36d25d14d03cf2ce1cd0cbfcaec9dc8cc7beabd8bc6ab49a289077e66c55a4483362241120c26e67e66e65fffe63e62e61e60e5fe5ee5de5ce5be5ae59e58ea8fffe86e75c22e53e42e31e20e0fdfededddcdcbdbada9d98e64d76c55b34a138f27d16b058f46e34d22c10bfffe9ae99e98e97e96e95e94e93e92e91e90e8fe8ee8de8ce8beacfffe8ae79e68e57e46e35e24e13e02df1de0dcfdbedadd9ce9bd7ac59b38a178f67d56b459347235123010f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 17 17 84 P 3927 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex3757

namespace Friedland.Binary.Ex3179
def P : Array Point := #[(1730,50495,99347),(1824,55126,5307),(531,126546,67014),(996,53076,120355),(1606,108771,39756),(1983,62469,46931),(1195,116872,119029),(448,66151,18255),(578,18317,99065),(195,81051,104780),(514,129403,119243),(1091,128816,92429),(1660,78893,118249),(301,40652,12946),(1495,9666,117813),(1742,89652,43280),(967,73376,13200),(725,56908,41445),(1252,83942,119671),(419,126696,72421),(977,58025,113418),(1068,34144,8164),(1649,120386,71920),(1876,1841,12226),(1474,110113,52275),(1455,108115,102898),(1369,81955,150),(1254,64695,108536),(1777,43665,31970),(1496,42626,92228),(1783,8256,25044),(1879,74385,29060),(489,105297,126818),(292,105275,71171),(918,11956,10545),(2035,41951,114700),(1041,130807,122269),(1003,14295,39512),(1129,38154,92611),(256,71755,43615),(1669,120882,70817),(417,126333,104783),(1236,71727,77021),(590,58326,12011),(1222,104587,50450),(650,75452,31734),(595,24101,24824),(1683,24476,4322),(1255,128621,86070),(533,62460,9056),(184,88962,99301),(267,114921,19602),(1892,5065,110423),(165,117726,91662),(1891,108706,70858),(1400,51288,109821),(1445,68757,36128),(1069,106382,30868),(1740,28207,117315),(1392,77307,108169),(1946,54975,75982),(564,59057,64574),(1353,84043,130582),(1435,120186,128774),(1625,46841,10797),(665,80319,15120),(997,76950,82595),(687,110767,24954),(498,2125,95878),(556,15354,92450),(452,48767,104148),(350,43587,55854),(1671,8152,13187),(1604,19184,112109)]
def ops : ℕ := 0x200100300000700600900400b00800d00a00e005014fff00c01200f01001101301501801601b01f01702101901c02001e02201d01a02302502402602702802902cfff02a02b02d02f03102e03003403303203603803a03503703c039fff03b03d03e03f04404004304104504204804704904604b04c04a04f04d05105004e054052fff05605305705505905a05805f05e05c06206005b05d061063fff06406606506706806906b06a06c06e06f06d07107007407307207707507607807c07b07d07907ffff07a07e08208008308108508708408808608908b08d08a08e08ffff09008c09309509109209809709409609909a09d09c09e09f09b0a00a30a20a50a10a70a40a60a8fff0ab0ac0a90b60aa0ad0ae0b10af0b00b20b40be0b30b50b80b90bb0bffff0ba0c10c30bc0bd0c20c70c00c60c40c80c90ca0c50cf0cc0cd0ce0d20d30d10d00d40d5fff0d71211221240d812512312a12712912812d12612c12e12b12f130133131132fff13413513913613713c13813b13a13d13e14014214114514913f1431441481470cb14614bfff14e14a15114c14d15015314f155152156154158157fff15915b15c15d15f15e16115a16216016316d16416616716916516816b16c16f16e16a1701711720ddfff0da17417717317617a17517817917d17e17b18217f17c180fff0e018118318518718618818b18418918a18c18e19018d19119318f19219419719519819619919b0d919c19a19ffff19e1a019d1a11a31a51a91a21a41a71ad1a81aafff1a61ab1ae1af1b01ac1b21b31b41b11b51b61b71bb1bc1b81bd1b91ba1be1c21bf1c41c31c01c60d61c51c81cbfff1c71cc1d01ce1cd1cf1c11d31d41d21d11d71d61dafff1dc1db1dd1d51de1df1e01e11e31e41e51e61e21e81e71e91eb1ec1ee1ed1ea1ef1f31f01f40defff1f11f21f61f51f81fa1f91fc1fb245244243242247246248fff24b25024924c24a24d24e24f25425125225825325525925b25625725c25a25e25d25f2612621fe0dbfff26326026626426526726826a26926d26e26b26c27026f272fff27427827327527127927627727a27c27b27d28127e28328027f28528228628428928828728b1f70e128dfff28a28c28e29228f29329029429129529d29629729829a299fff29b29c29e29f2a12a22a32a52a02a42a62a82a92ab2a72aa2af2ac2b12ad2ae2b02b52b22000e2fff2b32b42b92b62bf2b72b82be2ba2bc2c02bb2bd2c12c22c32c5fff2c62c42c82c92ca2c72cb2cf2cd2cc2d02ce2d12d32d42d22d52d92d72d82e02da2d62db2010dffff2dc2e12dd2de2df2e22e32e42e52e72e82e62e92eb2ec2edfff2ea2ee2ef2f12f22f32f42f02f52f82fa2f72f62fd2fc2fe2ff3002fb3013033043023063071ff0e6fff20230530b30a31030930830c30d30f30e312314311313315203316fff31731831b31f31c31931a32032332432536532136336636e36436736936a36836b3272040e436c36dfff3710e536f37037237337437737637837937537a37dfff0e337c37f37b38237e38138038538438338738838938638a38c38b38d38e39138f3903923222050e7394fff39539339639739939e39b39839a39c3a139d3a039f3a2fff3a33a43a53a73a83aa3a63a93ad3ac3ab3b43ae3b63af3b23b13b33b53b83b03b93bc3b73262060e8fff3bf3be3ba3c23bb3c03bd3c13c33c43c53c63c73c83c93cc3cafff3ce3cb3cf3cd3d03d13d23d43d33d53d63d83d73d93da3db3dc3e33de3dd3e03df3e13282070eefff3303e23e53e73e43e83e93eb3ec3ea3e63f13ed3ef3f03eefff3f23f33f431d3f63f83f73f53fa3f93fd3fe3fb3ff3fc40140040340c40240640440540733120f0f0fff40840d40f40940a41140b40e412416413410414418415419fff41742341b41d41e41c41f42142042442242542742942842642a42b42c42d42e4324304313292090e9fff42f43543443343643943c43743b43a44243843d44048443e48a48648548bfff48844448e48748948c48d49148f49049349249449649549749949849b43f31e1fd0dc49a446fff49c49d4a049e4a549f4a34a14a24a44a64a84aa4acfff4414ad4a74a94af4ae4ab4b04b14b44b74b34b24b54b64b94bb4ba4b84bc4bd4c44bf44833220a0f1fff4c34c04be4c14c24c54c64c74cc4c94cb4cd4ca4cf4c84d1fff4d04ce4d24d34d94d44d74d54d84d64da4db4dc4dd4de4e24e04df4e14e54e44e64e744332a2100ef3364e34eafff4e84ed4e94f24ec4eb4f04ee4f14ef4f34f64fb333fff4f74f94f54f44f84fa4fd4ff4fc5014fe50250350050650550450850a50750950e4473342120f2fff0f420850b50d50f50c51151051251551751351a519516514fff0f721151851b51c51f52251e51d52152052752452352552852652c52b52e52f52d52a4533352140f3532535529536fff53053753953453153853353d53a53c53e54253f544fff54154054654754954354854554c54a54e54d54b55055254f5535545555585574453372130f5551556fff55c55a55955b56255d56456356156656956557756a567568fff56c55e57356b5a55a65a75a85a95ac5aa5ae5ad5af5b05b15ab5b25b45b357444a33a2150f85b65b5fff5b75b85b95bc5ba5be5bd5c05c25bb5bf5c15c55c7fff5c45c65c95c35ca5cb5cc5c85cd5cf5ce5d05d85d25d35d15d55d65d75d95d45dc57944933d2190fb575fff5da5db5dd5de5df5e25e05e15e35e45e75e85e55eb5ecfff5785e95e65ea5ed5ef5f25ee5f35f05f15f55f85f65f95f75f45fb5fa5fd5fc60057645533e21d0fc4515fe608fff5ff60560760260160a60660360460b61160960c60dfff45260e60f61061261561661361961461861761a61b61c62061d62661f62762157c45433f21c0fdfff62262462862b62c61e62962362d62562a63262f62e631630fff63463363663563863763963b63a63e63c64163d64463f64364064564264764664857d45633b2180f9fff1c964a64c64d64964b65064e65264f654653655656658651fff65d65965a65e6606571ca65f66166265b66366566466866666766966b66c66d66a57e45b33921b0fafff66e66f67167667467067267567867767967367c67b67d67efff6c667f6c76836c86c96cc6cd6ce6ca6cb6d76d06cf6d26d16d36d66d46d56d868257a4583382170f6685fff6dd6846da6d96db6e06dc6de6df6e16e36e26e56e66e4fff68b6e76e867a6ea6e96eb6ec6f06ed6f36ef6ee6f16f56f66f46f96f26f76fb68757f45733c21a0fffff6fa6f86fe6fc6fd6ff70170468070270570870970670070c68afff70a70770d70370f71071171270b71570e71371871771471671971d71c71b69357b45934122110044bfff68168671e71a71f72172072372272472572972b72872669945a727fff68c72c72e72d73172a72f73473373273073673573773873973b73a68856d44c32e20d0ecfff73c73d74069573e73f74274174474374774674574874974afff69474c74b74d74e74f75075275175375575875475975675a75775c75d76075b69658145c343216101fff75e75f76176676276776376476576876977076a76b76d76e76ffff77177277477377777577877977b77677a78177f77e7e778078278378678469757245d34221e102785787788fff78978b78c78d78e79278a78f79379479579779679979e79bfff7a079879c76c79a79d79f7a17a47a57a77a37a87a67a97ad7ab7ae68956e44d32c20b0eafff7b47b545e7aa7ac7af7e97e87ed7ea7f07eb7ec7ee7ef7f1fff4647fa7f27f67f37f47f87f97f57ff7fb8007fc7fd7fe8018038028078057b66b5580463352220110fff7b869a80980480680a80c80e80b80d80f810811814812813fff6a47b281881b81581681781a81e81c82181d82082281f8238258248278267b9698583460345222103828829fff2317b782b82c82d82e82f830833834831835832837fff7bd83683d8388391d983f84083c84184284383e84484684784584b84a84d7ba6a059447535422311268f691fff83a32b84884984e84f85185285385585085485985769c34469efff85a85685e85b85885c85f86086286186386686586486b8688697b068d56f44e32d20c0ebfff4625847bb86786a86f86c87187286d870873874878875879585fff87644f8777bf87b87a87d87c87e8828848838808859088818879628897be6a558945f34722610569d69ffff88888688d88b88a88e88f8918928938948968958976a7fff6a189889989b89c89d89a89f8a28a38a68a48a58a78aa8a88b59098b47c56a658a465348224106fff8ac2278b388c90d90a7bc90e8b690b90c90f913912910914233fff7d68b99178ba91991c91191a91e91d91b92491f9289209229259218b77c76a85864683492281078bd8b88bb92c92a92393292d92bfff93192e92f93093493393bfff8bf9398c69358a993c93693d93e94195d94293f940a3a944943a299458bc7c06b8596476355234113fff7907c194d94694a94c94e94f951947957955950952b4ba3dfff9539547b195679196395f95895e95ba4b961966968a2ab4ab5ba3b9608d57d86b9597473356235114598fff96996796497096e96f97196596c972975a4ea4da4cb4dfff97497357097697897997a97d982980a80981b6c977a3fa2ca4fa5097f8d67ca6a95884673462251049838a0984fff77c985992986a2d991994990b4eb7d996b5cb6d9887c99938c4995a5ffff9979a1a92a70a7ea81b7eb6fb5eb4fb8eab49a389e77d65c53b41a2f91d80b7fff46969b8be99999b8c799a9b29a69a7b5fb80b91a2bba0b9ffff4666a28c08d79a99a59b5a2ea51a2fa3eb8fb7fb6eb5db4cba1a409b68c87d96b75994773572361157cc8c5a31a30fffa32a5d8d8a5e99ca5cb71b81bb3b92bb1ba47dafff9a28d99b38aba52a3ca60a42a82ba2b93b83b72b60b50bb0a7f9b78dd7c66aa58d46a34b22a109fff9aa68e58b9a49ab9b89c5a61a41a62a63a83ac5a91a90a8f587fff9bb690989a549c89bca43aa1a85a84a65a67a53a45a34ba5a939c38c97c86ab58e46c34c22b10afff98a7cb8cb98b9989a89ac9879c49c99b49c79b99ca9d59c6fff7d08db9d49dd9cc9bd9b199f98f97e96d95c94b93a929918b82aa39d68e77d76b6595474353232111fff8daa94aa29cea95aa57cdaa0aa4b61bd7b70ba3bb6bd3bd2fff7cfa6e8dc9e5a87aa7ab2a96aa6bb2ba6b95b84b73b62b51bd8ac39f78de7db6bb59a4783582371168affff8c18e99baa719c2a6fa64ab3ab1a86ad7ad6ad5ad4ad38adfff8e09d28c2ae49d9ac2ab5aa9a98a89a6da68a57a46a35bd4ada9f68e67ce6ad58c46b34a2291086ba9da9cdfffa79a569cfa76a72a74a73a78a97ae7a9bb07b06fff6ac9d39e89cbae5ad9ac6ab6aaba9aa8ba7aa69a58a47a36bd5b099d78cc7dd6bc59b47a359238117479fff8e38cd98e9beaada75a8abb4bd9bb5be7be6b90be4be3fff46d8b18e89dbacbaed9e6bdbadcbb9ba8b97b86b75b64b53be9b0f9f98e27df6be59d47c35b23a119fff9e7ac7ac89ebacdac4bcaab7bb7bc7bc6bc5bc4bc3bc2bc19f8aacab8fff9d8ac9adfbe5bdaae6bb8ba7b96b85b74b63b52bc8b089e98ce7b369257145032f20e0ed9a09b08eafff9ad9e39de9ff9fe9fd9fc9fb9faa0aa09a08a078d1fffa019ee9e19d09bf9ae99d98c97b96a959948937926915becabaa108ef7d26ae59046f34e22d10cfff6b18ae9c19ecacaacfbfdbebbeabfabe8bf8bf7bf6bf5bf4fff6af8ec9dfa0bb0aaeabedbd6bcbbbaba9b94b87b76b65b54bfcace9ed8b07dc6c15a047f35e23d11cfff8cfad8ae8abcadebdcc0ebf9c0cc0bc0ac09c08c07c06c05fffa9cabe8caae0b0cbfbbeebddbccbbbbaab98b88b77b66b55c10aeba0d8ed7e36c25a148035f23e11dfff55f7a2af1af0aef9dcafeaa8afcafbafaaf9af8af7af6af5fff9ea7c2b0d560aecadbaccab9aaaa99a88a77a66a55a44a33bc9afda0e8eb7de6bd59c47b35a239118fff8e48d29048df8ee8f09008ff8fe8fd8fc8fb8fa8f98f88f7fff8f18e18d48c38b28a189087f86e85d84c83b82a8198087f7b99b009ef9017e06bf59e47d35c23b11afff7c3a00b24abdb22abbb20b1fb1eb1db1cb1bb1ab19b18b177e2a0cfffb0bb02ae9ae1ad0abfaaea9da8ca7ba6aa59a48a37bfeb23a068e57c46a358246134021f0fe9f19f0fffa03a02a05a11a21a20a1fa1ea1da1ca1ba1aa19a18fffa0fa049f39e29d19c09af99e98d97c96b95a949938927916c0db0ea239027e16c059f47e35d23c11bfffb03b11b13b12bffc42c41c40c3fc3ec3dc3cc3bc3ac39c38fffaeeb21addaffc0fc02bf1be0bcfbbebadb9cb8bb7ab69b58c46b10a229057e46c35a248136023f11e9f5fffc359f28d0c32c31c30c2fc2ec2dc2cc2bc2ac29c28c27a25fffc458d39f4c12c01bf0bdfbcebbdbacb9bb8ab79b68b57c34b14a148f37d46b359247135022f10e903fffc68c67a24c43c64c63c62c61c60c5fc5ec5dc5cc5bc5afff8f5c47c36a12c14c03bf2be1bd0bbfbaeb9db8cb7bb6ab59c65b25a269067e56c45a348236124011ffffa16af2b35b01b33b32b31b30b2fb2eb2db2cb2bb2ab29b28a27fffb26b15b04af3ae2ad1ac0aafa9ea8da7ca6ba5aa49a38c13b36a158f47d36b259147034f22e10dfffb48b47b46b45b44b43b42b41b40b3fb3eb3db3cb3bb3ab39fffb37b27b16b05af4ae3ad2ac1ab0a9fa8ea7da6ca5ba4aa39c69b49a289077e66c55a44833622411209e4c25c24c23fffc21c20c1fc1ec1dc1cc1bc1ac19c18c17c16c66fffc44c339e0c11c00befbdebcdbbcbabb9ab89b78b67b56c22b34a138f27d16b058f46e34d22c10bfffc58c57c56c55c54c53c52c51c50c4fc4ec4dc4cc4bc4ac49c6afffc48c37c26c15c04bf3be2bd1bc0bafb9eb8db7cb6bb5ac59b38a178f67d56b459347235123010f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 17 17 74 P 3326 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex3179

namespace Friedland.Binary.Ex2816
def P : Array Point := #[(1730,25248,49674),(1824,27563,2654),(531,63273,33507),(996,26538,60178),(1606,54386,19878),(1983,31235,23466),(1195,58436,59515),(448,33076,9128),(578,9159,49533),(195,40526,52390),(514,64702,59622),(1091,64408,46215),(1660,39447,59125),(301,20326,6473),(1495,4833,58907),(1742,44826,21640),(967,36688,6600),(725,28454,20723),(1252,41971,59836),(419,63348,36211),(977,29013,56709),(1068,17072,4082),(1649,60193,35960),(1876,921,6113),(1474,55057,26138),(1455,54058,51449),(1369,40978,75),(1254,32348,54268),(1777,21833,15985),(1496,21313,46114),(1783,4128,12522),(1879,37193,14530),(489,52649,63409),(292,52638,35586),(918,5978,5273),(2035,20976,57350),(1041,65404,61135),(1003,7148,19756),(1129,19077,46306),(256,35878,21808),(1669,60441,35409),(417,63167,52392),(1236,35864,38511),(590,29163,6006),(1222,52294,25225),(650,37726,15867),(595,12051,12412),(1683,12238,2161),(1255,64311,43035),(533,31230,4528),(184,44481,49651),(267,57461,9801),(1892,2533,55212),(165,58863,45831),(1891,54353,35429),(1400,25644,54911),(1445,34379,18064),(1069,53191,15434),(1740,14104,58658),(1392,38654,54085),(1946,27488,37991),(564,29529,32287),(1353,42022,65291),(1435,60093,64387),(1625,23421,5399),(665,40160,7560),(997,38475,41298),(687,55384,12477),(498,1063,47939)]
def ops : ℕ := 0xfffffffff001002003008004005fff00600900a00e00700b00c00f01000d01201401501101601301901a01801c01e01701bfff02002502201d01f02102302602702402802a02dfff02b02e02f02902c03203803003103503303603403703a03903c03b03e03d03f040041044043048fff04204504b04704604904a04d05004c04e051052053054fff05704f05505605805905a05b05c06105e05d06005f06306206606406706a06506b06c06906806d06e06f070fff07107407907207607707807507307a07b07dfff07c07e08007f08208308108408608508808908a08708b08e08c09008f09309108d09209409509609809909efff09709a09b0a109d09f0a20a00a50a40a60a70a3fff0a80aa0ac0ab0a90af0ad0ae0b20b10b00b50b40b30b60b90b80ba0b70bb1001041021030bdfff10610110710810910a10c10b10510d11010e11211110ffff11511311411611711911a11811b11e11f11c11d12012312112212412512612712812912a12b0c0fff12d12c13012f12e13713413813113613213513313a13dfff13913b13c13f14114213e14014414314514714614814914c14e14a14b15114d15714f1521540bc153fff15015a15515615815915b15e15c15f161160162163164fff16915d16816516a16616b16e16c16d17116716f17317417017217717517a17617817917d0c1fff18018317b17c17e17f18218118518418718618919018818afff18c18b19419118d19519819319219619a19919e19719b1a219f1a11a01a31a41a81a51a70befff1ac1a61ab1a91aa1ae1ad1af1b21b11b31b61b41b51bafff1bc2021b71b01b81b91c52031bd20020120620420520720920820b20a20f20c20e20d2101be0c3fff1c121121221521321421621721821921f21e22021c2231c221afff21b22122221d22522422622722822a22922b22c22e22f23022d2352312322332341bb0c2236237fff23b0c523823923a23d23f23e24224023c241245fff0c424324624424824724924a24c24d24b24f25225525025624e25325125725425825a2591c70c625bfff25d25f26125e25c26026226426626526326b26826cfff26e26726927126d26f26a27227027327427627827527a27927727c27b27e27d27f2802841c00c7fff28228328128528628728b28c28928d28829228a28e29028ffff29129329829629529429729b29e29929d29f2a02a32a12a62a52a22a42a82a72a92aa1c40c8fff2ab2ac2af2ad2ae2b12b22b32b62b72b02b82b42b52bafff2b92bb2c12bc2bd2be3002c02c22c42c72c830330130730530230430630930830a30b2c51c30c9fff30d30e31030c31531431131230f31331731631831a31efff31931b31f31c32032131d32232332532632432732832932a32b32c32d32e32f3313302c31c80d0fff33333733433233533833633b34133933a33c33d34333e34533f340346fff34234434a34834934b34f34734c34d34e3503513523533543563573582bf1bf0bf35a359fff35b35d35e35535c36136036535f362363364366fff36736836b36a36c36936d36e36f37137437237037537637337a37737837b37c37e3792d01c60d7fff37d37f38038238338638138438a38538d38738838938bfff38e38c38f39539439139339039239639839939739a39b39d39e39f3a03a13a23a33a42c61c90d12d13a63a7fff3a53aa3a93b03ad3a83ab3af3ac3ae3b53b12d2fff2d63b23b33b429a3b63b83b73ba3bb3bd3c23bc3b93c13be4014003bf4024033c02c91cb0cbfff0d21d24043c840640740b40940840a40540e40c40d410fff0d61d041140f41441641241341741841941b41541a41f41c41d42341e4214224253c42d41d10d4427420424426fff42842942a42b42d42c42e43042f432431433434fff43543643743a43843b43943f43c44144343e44544c43d4404424444464483c32d71d40d844b447fff44a44d44f44945044e45345145245445545645745845afff45945b45c45f46145d46045e46346246446b46746546a46646846947346c3d12d51d50d546e46dfff47047446f47247147547747647847a47c479480fff47b47d47e48148247f48448348548648748a48948c48849048b48e49249348d4913c62dc1dc0dc496fff49449d49948f4954984974a54a049f49a49b4a24a1fff49e4a74a44a34a84a64ab4ac4ad4aa4af4b24ae4b04a94b44b64b14b74b34b84ba3c52d31d30d33d04b54bcfff4b94bb4bd4c04c14c34c44c64c54c24c74c84d0fff3c94d14c94d55005044d34d250150250350750850d50650950c50a50e50b4d43d22db1d80dbfff50550f51151251051351651451551b51951751d51851afff51f51c51e52152252052552352652452852952c52f52a52753152b52e53052d4d63d42d81d60dafff18e53353453253553653753853953a53b53c53f53d53efff54154054354554254418f54654854d54754b54954c55154a54e54f5525535544d73d32dd1d70ddfff55855655055555755b55a55c55955f55d56155e560562fff56656356556956756456856a56c56b57256d57057156e57356f57a5745755764ca3c72ca1ca0ca578fff57757b57958057d57c57e58258158457f586583587fff58858958558c58a58b58e58d59059458f59159559259359859759959659b59e4d83d62da1db0e1fff59a59f59d5a05a45a25a35a15a55a85a75a65ab5a95ac5aefff5ad5aa5af5b15b25b35b55b45b05b65b75b85bb5b95bc5c46015bd5c05c24d93d52d91d90d93cafff5ba5c35be5c75bf60060460260360560a6086076065c13d860efff5c860960c60f60b60d61061161461661961261361561b61761a5c54cb3cb2ce1ce0cefff61861c61f5d161e61d620622623621624626628627625fff5c962962a62d62b62f62c62e63263463163663063363563863963763b63d5d24dc3d72e11dd0e2fff63a63e63f63c64864364064164264764464564664964a64bfff64c64d64e65065364f65265465165565965665765865d65a65b65e65c5d44db3d92e01e00e066065f666fff66266466166566766866a66966366e66d66b66c67166ffff67267067367467567867767a67667b67967c67d67e68267f6815c64cc3cc2cc1cc0ccfff6846803da68668368568a68768868969068d68c68b68efff3db68f69169269369469669569d69869969f69a69e6976a66a06a46a36a15d04da3dc2e41e10e4fff6a55d66a26a96a76a86ab6aa6ac6b26b06bc6ad6b36b4fff5da6b16b56bb6b76b66be6b96b86ba6bd6c36c46c16c06c26c56c66c76cb5d84dd3dd2de1da0de6c86cafff1de6d36ce6c96d070570270770070170b7036d1fff6d970470670870a19d71070970c70e70d7127117157137167147187176d25d34de3de2e31e30e35cc5cefff7192cb71a71b71e71c72171d7207257237227245db2e25d5fff72672972772872b73173373272d72c72e73472a7397307356cc5ca4cd3cd2cd1cd0cdfff3e04e06d473673a74073773873b73c74374174273d7444e1fff73e3ce7476d674674874574974a74b74c75174e75074d7528117556d55e14e43e12e51e20e55d95dcfff75375475675775975875e75d75a76175b75c7645e0fff5dd76376076276576676876976a76c76776b76e76d7717707757736d85e24e23e22e61e40e6fff7721e677477c77b7766d77778107787798138148128201e5fff6da77d77e78077a78178378278478878778578978678b81781578a6db5e34e33e42e71e70e778c78d79078e795792791794793fff7988227967997a1816fff7a079779a79b79d7a27a37a97a47b18407a57a68187b07b39018237b26e05f04e53e52f01f00f0fff6ae6dc7a77b67b87bb8078007b580380180b802805808fff7c08046cd8096af80e82181980682981b83080a91190281a81e82a7b76f25f24f03f02f21f20f24f2fff82482582682782b831828833834832839836a11835fff83783a4ce83883b84485083e8428419428438479109048458558517d06f15e44e63f12f11f10f184679e848fff69b84984e84b85385291285485685aa018598586e38577bc86185bfff86586086291484a880a20a10a03a3194087079c69c59c49c39c29c19c09cfff3e65d77b48638647ba87286685e868a04a21905a41a00fff3e35de7b97d1875874871873890913903a32a22a12a02a429008a07c16e45f14f43f22f41f40f46e67c2915876fff9189207d3917878922a14a13a52a51a306f0fff8797c387a7a887b916883906941a43a34a23a15a05a539238817d76e15e54e93e72e91e90e9fff82e5cb4e78858848828919078889249219269439519444f1fff8895cd86988789589392595090894592792a91a90aa459528a27c46e25e64ea3e92ea1ea0eafff86a6e57d286b89288688a8678988a58998a38a48a18a6fff6ea7d68a98b08a889488f87e86f85f84f83f82f81f80fa249538b27c66f35f34f33f32f31f30f3fff7d49548778969569606e7955962a25a74961a72a55a40fff6e99287e28c2932964972946982a54a46a33a26a16a06a759a28d27d86f45f54f53f42f51f50f57acfff7bd7e389793389a9309319669709659639929919907aafff7d58ae7be9a18b498197396895894893492b91b90ba719938b87da6e85e84e83e82e81e80e85f48b58aafff93b93a8b193893793693594794a9c29c194bfff5e78c38d18a797199598397496a95a94c93c92c91c90ca739c38b37c76f65f64f63f62f61f60f63f5fff7dd7c886e89b96c95795ba36a76a44a83a82a81a50fff3ea7ae7e18b69889a88c1a78998a58a48a38a28a18a08a859c88d37dc6f85f84f83f82f81f80f8fff8c09849858c598a980a68975a56a65a64a63a62a61a608ab96b976fff8af986996a80a779a0a57a47a37a27a17a07a6699b89f7c96cf5cf4cf3cf2cf1cf0cf87f88e7e0fff88b8be8b98d88d78d68d58d48e38e28e18d07ccfff8da8c88bc8ac89c88c87c86c85c84c83c82c81c80ca889788e87e86ec5e94ec3ec2ec1ec0ecfff5ec7ab89e8c698798ca98a87a86a95a84a93a92a91a90fff5ea7e58ba8e09c09a5a89a70a69a59a49a35a29a19a09a9798b8c77ad6f55fb4fb3fb2fb1fb0fbfff7ca9949a397a99aa79aa8a94aa6aa5aa4aa3aa2aa1aa0fff95c97c7c599c9c5a96a8aa7aa6aa5aa4aa39a2aa1aa0aaaa9a68e57e66fc5fc4fc3fc2fc1fc0fcfff4be6bf9ac9ab9aa8b79b89679b69b59b49b39b29b19b0fff8c46dd9c64bf9a7997989977969959949939929919909a679b78e67e46f75f74f73f72f71f70f7fff7de7cd7fc7d97e77e97f87f77f67f57f47f37f27f17f0fff7ea7db7cf7bf7af79f78f77f76f75f74f73f72f71f70fa3a9ba8c97f96f95f94f93f92f91f90f9fff6de8d99dc97b9da9799d89d79d69d59d49d39d29d19d06fb8e4fff9c49bc9a499d98d97d96d95d94d93d92d91d90da999db8df7df6df5df4df3df2df1df0df8cb8cafff8dc8db8de8e98f88f78f68f58f48f38f28f18f0fff8e78dd8cd8bd8ad89d88d87d86d85d84d83d82d81d80daa79c78fa7fa6fa5fa4fa3fa2fa1fa0fafff9bd9ca9cc9cba9aad9ad8ad7ad6ad5ad4ad3ad2ad1ad0fff9a99d99999b9aa9a9da8da7da6da5da4da3da2da1da0dadd9c98f97fd6fd5fd4fd3fd2fd1fd0fd8cffffacd8cc7cbacaac9ac8ac7ac6ac5ac4ac3ac2ac1ac08fcfffadc7ce8ceaaca9ca8ca7ca6ca5ca4ca3ca2ca1ca0cacc9cd8ec7ec6ee5ee4ee3ee2ee1ee0ee7fbfffafdafc8fbadaaf9af8af7af6af5af4af3af2af1af0fff7eeadeace8eaaaea9ea8ea7ea6ea5ea4ea3ea2ea1ea0eafa9dd8fd7fe6fe5fe4fe3fe2fe1fe0fefff8ee9ad9ec9bb9ea9e99e89e79e69e59e49e39e29e19e08fefff9de9ce9be9ae99e98e97e96e95e94e93e92e91e90eaad9ed8ed7ed6ed5ed4ed3ed2ed1ed0edfff9fe9fd9fc9fb9fa9f99f89f79f69f59f49f39f29f19f0fff9ee9df9cf9bf9af99f98f97f96f95f94f93f92f91f90fafe9ff8ff7ff6ff5ff4ff3ff2ff1ff0ff8bfabeabdabcfffabaab9ab8ab7ab6ab5ab4ab3ab2ab1ab0afbfffadbacb8bbaaba9ba8ba7ba6ba5ba4ba3ba2ba1ba0babb9eb8eb7eb6eb5eb4eb3eb2eb1eb0ebfffaeeaedaecaebaeaae9ae8ae7ae6ae5ae4ae3ae2ae1ae0afffffadfacfabfaafa9fa8fa7fa6fa5fa4fa3fa2fa1fa0faef9ef8ef7ef6ef5ef4ef3ef2ef1ef0ef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 16 16 69 P 2956 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2816

namespace Friedland.Binary.Ex2548
def P : Array Point := #[(6918,6312,12419),(7293,6891,664),(2122,15819,8377),(3981,6635,15045),(6421,13597,4970),(7929,7809,5867),(4780,14609,14879),(1790,8269,2282),(2309,2290,12384),(777,10132,13098),(2053,16176,14906),(4363,16102,11554),(6638,9862,14782),(1204,5082,1619),(5979,1209,14727),(6968,11207,5410),(3868,9172,1650),(2899,7114,5181),(5005,10493,14959),(1676,15837,9053),(3908,7254,14178),(4271,4268,1021),(6595,15049,8990),(7504,231,1529),(5896,13765,6535),(5819,13515,12863),(5474,10245,19),(5013,8087,13567),(7108,5459,3997),(5983,5329,11529),(7131,1032,3131),(7513,9299,3633),(1955,13163,15853),(1168,13160,8897),(3670,1495,1319),(8137,5244,14338),(4162,16351,15284),(4009,1787,4939),(4516,4770,11577),(1023,8970,5452),(6673,15111,8853),(1665,15792,13098),(4942,8966,9628),(2357,7291,1502),(4885,13074,6307),(2598,9432,3967),(2379,3013,3103),(6730,3060,541),(5020,16078,10759),(2131,7808,1132),(736,11121,12413),(1067,14366,2451),(7565,634,13803),(658,14716,11458),(7562,13589,8858),(5600,6411,13728),(5778,8595,4516),(4275,13298,3859),(6959,3526,14665),(5567,9664,13522),(7781,6872,9498),(2255,7383,8072),(5409,10506,16323),(5737,15024,16097),(6499,5856,1350),(2657,10040,1890)]
def ops : ℕ := 0x3fffffffffffffff00100000200400500600800700900b00a01000d00e01100f00cfff01201301601501701401901a01801d01bfff01f01e01c02002102602302502202402802702902c02a02d02b02f03002e031032033035036fff03703803403903a03c03d03b03e03f042040043fff04404104704504604804b04c04904a05004f05104e05505204d05305405705b05605905806005afff05d05c05e06206106305f064067065066068069fff06d06a06b06f06e07107007407207307507607b07907707c07a07807d07e08007f081085082087084fff0c40c608a0c80c50cb0c70c90ca0cc0ce0cf0d0fff0d10d20cd0d30d40d50d60d90d70db0d80da0dc0dd0df0e00e20e30de0e40e10e50e60e7086fff0ed0e90e80eb0ea0ec0f00ef0f40ee0f10f20f50f3fff0fa0f60f70f80f90fb0fd0fc1000fe1010ff10310510610410210b10810710c10e10f11408efff10910a10d11311011611111211511711a11b119fff11811e11d11f12011c12112212512312412912612712812a12e13312b12d12c13112f132135083fff13913613b13413713813a13d13c13e13f140143141142fff14714514414614a14814914b18818b14e18d18918c15218e19018a18f19119a19215008c193198fff19419519b19619719e19919d19c1a01a4fff1a319f1a11a21ac1a71a51a61a81a91ae1aa1ab1b11af1ad1b01b21b31b41b51b61b71b81540901bafff1b91bd1be1bc1bb1c01bf1c11c21c41c31c8fff1c51ca1c61c71c91cf1cb1cc1cd1ce1d01d11d31d21d41d51d71d91db1dc1d61dd1df1d815108dfff1de1da1e11e21e31e41e61e51e01e71e81e91ea1ebfff1ec1ee1ed1f01f11ef1f21f31f71f51f61fa1f81fd1ff1f91fb1fc2001fe202203205155091fff20120720420820620920b20a20c20d20e21520ffff21921424f21224c24d24e25425025125225525625725325925825b25c25e25a25d25f21014c088fff26026326526626126226426826726926a26b26ffff26d26c27027126e27227327427627527727827e27927a27b27c28227d281280283284216158094fff27f28528629028728828928a28b28c28d28e29228f293291294fff29529c29629829929a29729b29d29e2a02a129f2a32a22a42a52a72a621114d0892aa2a8fff2b62a92b02ab2ae2b42b52b32af2b12b7fff2b22bb2bc2ba2be2bd2c02c12bf2c22c52c32c82c42c72c62c92cb2cd2ca2ce2cc2d021715308ffff2cf2d22d82d32d42d52d12d62d93102dc3122dafff31131531331631731431b31831a31c31932031d32131f31e32332432632532a3272de218156092328322329fff32e33332c32b33232d33132f33a330334fff33633b33533833733c33e33933d33f34034134234434634534334734934b34a2db21a157093fff2dd34834c34e34f34d353350351354352356358fff2df35735935b35535e35a35c35d36036135f36336236436536636936736d36b3682e621b15e09a36a36c36e36ffff37137037237537337437637737837937afff37b37e38038338137d37f38a38238438538738638c38b38d39038939138e2e121c159095388392fff38f39539439839a39639339739939c39d39e39ffff3a03a13d43d63d73d53a43d83da3db3d93dc3dd3df3e23de3e33e03e43a22e822416009c3e13e6fff3e83e53e73ea3e93ef3ed3eb3ec3f03eefff3f13f33f23f63f43f73f83f93fa3f53fc3fb3fd3ff4004034023fe4064084043a32e922216109d407fff40140940d40a40540b40e41041140c40f412fff41341541441641841741c41a41b41d41941e41f42442042142342242742842639b2d721314f08b42f42542bfff42942e43742a42d43043143242c433434fff43843543643a43b43c43943e43d43f44344144244444544944744a44644c3aa2ea22616209efff44844b45144d44f44e452450453454455456459fff45b45745c45a45f45d45e45846046146546846646249849b49949c4a149a4673ab2e022315f09bfff2ac49e49d4a349f4a44a24a54a04a74a84aa4a6ffffff4ab4a94ae4ac4ad2ad4af4b04b74b24b34b64b14b44b5fff4b94b84bb4643ac2e72251650a1fff4bc4ba4bd4be4bf4c44c24c04c74c14c64c84c5fff4c34c94ca4cb4cc4cd4ce4d04d14cf4d34d24d54d94d74d44d84d64dc4da46e3b12ee2291660a24dbfff4dd4de4e34df4e24e54e14e04e44e84e94e6fff4e74ea4eb4ec4ed4f24ef4f14f44f04f34f94ee4f54f64f74fb4f84fa4fd46f3ae2ed22b1670a3fff4fc4fe4ff50050150350250550750a50650850950bfff50d50f51051150e50c51251351551651451851a51751b51951c51e51f4733af2eb22716309f469fff51d52052152452852652b52555f52752a532529463533fff55d55c52c56155e56056256356456a56556656756856d56b52d46c3a82e421d15c098fff56957056c57556e56f572571573574576579578fff57b57757c57e57a57f57d58258058158358562258858458658e58a5895364723b02ec2281640a0fff58f58b58758c59058d591594593595599592596598fff59a59b59c59759d59f5a05a159e5a25a55a45a35a65a75a85a95aa5344703b32f122a1690a55ab5ad5aefff5af5b35b15b25ac5b65b05b75b95b85b55b45bbfff5ba5bf5bc5bd5c25c35c05be5c45c65c95c55c15c75cb5ca52e46a3a62e221e15a096fff5cc5ce4745cd5d05cf5d35d15d75d65d45d55d2fff4715da5e05d95d85db5dc5de5dd5df5e45e25e15e55e35ec5ed5e85e953747a3ad2f222d16a0a6fff5e65e75ee5ea5f76246236205f662162762662cfff62562962a63062e62862f63162d62b63663363463263763863563a5ef5384763b42f022c1680a463c63efff2ef63963b63f64363d640642641644645fff64664a6486476492b964b64e64f65064c64d6516526556546536565fe5354753b22f523116d0a95eb5f4fff6573a565965865a65e65b66165f65d65c5fc3b55f9fff66566066266866466766666a66366966c66b66d67366f5f052f46b3a72e321f15b097fff22e53967467267167566e67767667867067967e53afff67b22067a67c67f68067d68268668168368468568868d6876895f853c47c3b82f423016c0a85fb5fffff68f68e68a6936946916956976906996925f2fff60169669869a6a069e69f6a26a469b6a16a56a36a86a66a76ad5fd53d4773b92f623216e0aafff6aa3b66ac6a96ae6b06af6b16b26b46b36b66b53bafff6b86ba6bb6bc6c06be6e56e76e47006c16ea6e86bf6e66ec6bd60053e47e3bd2f92351710ad6e96eb6f26ee6f36ef6ed6f46f5fff6f66f96f76f0fff6fa6f86fb6fc6fd7036fe70170570270470670770870970a70e6c861354048b3c730323f17b0b7fff69c6c370b70c70f71271a71171471071571c7a8fff7137166b771869d71971d71771e72072271f72372472172572c6c460553b4783bb2f723316f0ab54ffff72672a72872772b72d73173072e72f73486cfff73373553073273873673a73973d73b73c7b67aa73e73f7a97446c96045424793bc2f82341700ac740741742fff68b74374874774a74674b7b874c7b974d6c274f75574e751fff7497547527d37c57b77af75686e7c475068c5c850444037c2b81f413006cfff4805fa7577587627597657667ba7637ab93f7adfff47d60275b7647ac7697b17677ae7b07bd7bb7687b47c67d27706ca60655047f3c830424017c0b86cc76a7be7bcfff7bf7c277e7c77c87cd7c97ca9306d8fff7d47717cb75a7cc7d67d07ee88893e94193295a7e07d577f6cb6075474813bf2fb2371730affff7d85f15447da7de7d97d77ef7e27f188a86d889543fff7e35f37e17e67db7e47f28707f088b7f37f494d89a7f77726d06085414833c02fc2381740b0fff7e754576c7e97e87fc7ff7e581c7f57f6800810fff54878080b7fd81880a7fe7fa7ed7df7d17c37b59338a480476b6d661254e48a3c630223e17a0b6fff78180380d80186f80e6cd81189697994089894cfff6cf87277481e87c88c8a58a78a695c9509429319788c28267846d761555148c3c930524117d0b975efff76d78380980c8178aa8028a88b28d08978b375cfff78681276e80f81a81b8998ac89c88e87187495b8cf8197826ce60a5464823be2fa2361720ae61481f821fff88388282488087f87e87d8fa87b87afff60982582881d8ce8d18c08b48ae89e8908848769778dc8277756d961655248e3ca30624217e0ba48dfff7897767ec81389288d89193494e97a985984fff48476078d82a8c68e282c97c8d49609529449369868fe8447886dc6185544903cc3082441800bcfff8348a98c18358c88c396e8b696c96b96a9699688208758b5fff82989f8d795d97b8ad95e95194393596d8c48377776b95f553146d3a92e522115d0997fb80878cfff80583282d84884784684585284384277afff84a83a8308228148067f87ea7dc7ce7c07b298a8b88567926d260b54a4863c22fe23a1760b2fff60e75d8168388c58ca998989988987994993992fff60c78f82e8508f88df98b97696f96194f9459379958c983975f6da61b5574933cf30b2471830bffff7788d28dd8ba8d697d9a69979a49a39a29a19a0fff8a08bc7738d88f999698c97e9709629539469389a88de8517906e061c5584943d030c2481840c0fff5226ab8e68e58e482b8f089b8ee8ed8ec8eb8eafff8366c58fc5238e08d38c78b78ab89d88f88187395f8ef85478e6db61755348f3cb30724317f0bbfff78a77b7a47857917937a079f79e79d79c79b79afff79478777d76f76175374573772971b70d6ff6f19548f283b7a16dd6195554913cd3092451810bdfff6c68499108bb90e8b990c90b90a9099089079066df853fff8fb8f48e18d98cb8bd8af8a189388587799990f84f78b6c760353f47b3b72f322f16b0a783d83cfff84c84b84e85786486386286186085f85efff85584d83f8318238158077f97eb7dd7cf7c17b39a58fd8667a26de61a5564923ce30a2461820befff8f590090290199a9d19d09cf9ce9cd9cc9cb9cafff8e390d8d58f19a799d98f98197396595794993b9d58ff8657a56e161d5594953d130d2491850c1841fff9c783e7799c49c39c29c19c09bf9be9bd9bc868fff9d477c8409aa99c98e98097296495694893a9c690385a7966d461054c4883c430023c1780b47a3fff9f19f08679d29ed9ec9eb9ea9e99e89e79e6fff7989d69c88589ac99e99098297496695894a93c9ee9118697a66e261e55a4963d230e24a1860c2fff85c8e791e8f391c91b91a91991891791691591486afff9129048f68e88da8cc8be8b08a28948868789ab91f85b7976d360f54b4873c32ff23b1770b3fff92e92d92c92b92a929928927926925924923922fff9209139058f78e98db8cd8bf8b18a38958878799f292f86b7a76e361f55b4973d330f24b1870c38339ba9b99b8fff9b69b59b49b39b29b19b09af9ae9effff9d39c582f9a999b98d97f9719639559479399b791d8597956d160d5494853c12fd2391750b1fff9e49e39e29e19e09df9de9dd9dc9db9da9d99d89f3fff9d79c99bb9ad99f99198397596795994b93d9e592185d7996d561154d4893c530123d1790b5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 14 14 66 P 2685 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2548

namespace Friedland.Binary.Ex2028
def P : Array Point := #[(3459,3156,6210),(3647,3446,332),(1061,7910,4189),(1991,3318,7523),(3211,6799,2485),(3965,3905,2934),(2390,7305,7440),(895,4135,1141),(1155,1145,6192),(389,5066,6549),(1027,8088,7453),(2182,8051,5777),(3319,4931,7391),(602,2541,810),(2990,605,7364),(3484,5604,2705),(1934,4586,825),(1450,3557,2591),(2503,5247,7480),(838,7919,4527),(1954,3627,7089),(2136,2134,511),(3298,7525,4495),(3752,116,765),(2948,6883,3268),(2910,6758,6432),(2737,5123,10),(2507,4044,6784),(3554,2730,1999),(2992,2665,5765),(3566,516,1566),(3757,4650,1817),(978,6582,7927),(584,6580,4449),(1835,748,660),(4069,2622,7169),(2081,8176,7642),(2005,894,2470),(2258,2385,5789),(512,4485,2726),(3337,7556,4427),(833,7896,6549),(2471,4483,4814),(1179,3646,751),(2443,6537,3154),(1299,4716,1984),(1190,1507,1552),(3365,1530,271),(2510,8039,5380),(1066,3904,566),(368,5561,6207),(534,7183,1226),(3783,317,6902),(329,7358,5729),(3781,6795,4429),(2800,3206,6864),(2889,4298,2258)]
def ops : ℕ := 0x2fff000ffffff00100500300400600800700900c00f00a00bfff00d01301100e01501001701201401801901a01dfff01601b01c01f02001e02302102202502402602802a02b02702c02903002e03102f032fff03603303803402d03503703a03903b03d042fff03e03c04003f04304104404504604704904804a04b04e04d04f05105004c053055052058fff05a05605905c05b05f05405d05e060061066fff06206306706506406806a06f06e06b06906c06d0700730710a90ab0780aa0ac0b50b007afff0b10af0b20ad0ae0b80b30b40ba0b70b60bc0bd0be0b90bbfff0c10c00bf0c20c40c60c50c80c30c90ca0cb0c70cc0cd0ce0d30d20d00720d50d6fff0cf0d40d70d10d90db0da0df0dd0e0fff0d80e10dc0de0e20e70e30e40e90eb0e60e50ea0ee0e80ec0f00ef0ed0f30f50f60f1074fff0f20f70f40f80f90fa0fb0fd0fc0fe1010fffff10210310410610510910710810b10a10e10c11110d10f11011311211411511611711b07711a118119fff12012311d11c157121153152154155fff15915615815b15a15f15d16415e15c16016216116516316716616916a16816d122079fff16b17116e16c17017216f173174176175177fff17917b17817a17c17d17e17f18018118418718318218518b18a18618818919018d11e07518c19219118efff18f1941931961981951991971a019bfff19a19c1a119d1a31a51a21a41a81ab1a71a61ac1af1ad1ae1b01b41b11b312607d1b21b6fff1b51b71b91ba1bd1bb1b81bc1c01be1bf1c2fff1c41c51c31fc1cc1c61c71ca1c91cb1fb1cf1fd1fe2011ff2022002041c111f076203205fff20820720620a20920c20f20b20e20dfff21021121221321421521721621921b21821a21d21f21c21e2202212252222231ce12507c224fff22622722a22b22823122e22d22f22922cfff23323023223523723623423923823a23e23b23c24123d23f24424524224024a1d512c083249243246fff24724c24824b24d24f24e250254253fff25525125825a25625725b25925d25c25f26125e2622652602642662682631c812b082fff26a26926726e26f26c26b27126d272270274fff2752a42a727d2a82aa2a52a62ac2a92af2ad2ab2ae2b12b02b22b32b42be2761cd12407bfff19e2b72b82b62b92b52ba2bc2bd2bb2bf2c0ffffff2c12c42c22c62c519f2c72c32c82c92cc2cb2cd2cefff2ca2d02cf2d32731d612d084fff2d42d12d22d62d72d52db2d92da2dd2dc2d8fff2e02de2e52e12df2e32e22e42e72e82e62ea2e92eb2f02ed2ec2ef2ee2f12771d712e0852f2fff2f32f42f62f52f82f72f92fd2fe2fc2fafff3003022ff30330530130430630730b30830c30930a30d31030e30f3113122841d4132089fff31731331531431831931634f31a31d31c34d34efff35035135635235435735535335835935c35a35b35d35e36235f36032627e1d812f08631efff36136336536436836736636936a36c36b36e32a36ffff36d37037137237837637437337537937a37b37d37f37c37731f27b1d2129080fff37e38438038538138338638238e38738c392fff38838a38f38938d39039138b39339939739439839539e39639a3a33a231b27f1da131088fff39b39f39d39c3a63a93a13a03a53a73ab3ac3a8fff3b03aa3af3ad3ae3b53b13b33b23b43b73b63ba3b83bb3b93bd3c43202801d91300873be3bc3c3fff3bf3c53c73c23c63c83ca3c93d03f73f93f6fff3fa3f83fb3fd3fe3fc4033ff40040140240440540a4063cb3212791d012707efff40740832240d40940c40e40f40b410413411fff32741441241741541641841d41b41941a41c41e42041f4224214243cf32b2811db13308afff42842342642542742a42942b42c42d42e430fff43242f43143443643743343b43543843943a43d43c43f43e4414423d23282831dc13608d440444fff1df44644344b44c44544744844944afff44f44e4504514521aa45345545645745845445a45945b45c45d4613d83292821dd13408b45f45efff46227846446046646546346b46746a468285469fff46c46f46e46d4704764784a047147949f4a74a24a44723cc32327a1d112807ffff32d3d44a14a54a34a84a94aa4a64ab4ac4ae3d1fff4ad3244b24af4b04b14b34b54b44b64b84bb4b74b94bc4bd47d3d532c2871de13508c47a47cfff4be4ba4bf4c24c34c04c14c74c44c6474fff4824c94c54c84cc4cb4ca4d04cd4ce4d14cf4d24db4d34d54803d332e2861e113808ffff4d62884d74d84d94da4d44dc4df4de4e24e028afff4dd4e14e34e64e44e54eb4e84e74ee5564e94ea4ec4ed4ef47f3dd32f28b1e21390904f14f44f04f24fa4f34f94f74fbfff4fc50854afff4f84fd4fe5005075025014ff50354850454950950a50b54b50d47e3d633028e1e513c093fff50550c51150e51251451050f51751551b516fff51851951a51d50651e51f52352652152452554c52f5295635224853d933128d1e413b0923d7fff52754f54d54e55255a551550553559555fff5585573cd55e55d55b56055f55c5655645665626a956756f53b4813e93402971ee14509c56856b56afff4f556c56957c5706015715725fe574528573575576577fff56d5795785f157a5f257d6005f357e4f644d3a42fb2521a9100057fff33647b58358058557f58258158458658758cfff33448358958a59058e59858b58d58f5975935915a55ff5a352e4863da33528c1e313a09152a59659259ffff59a59459b59959d7455a474351cfff5b059c5a15a65f66035b15f574660469a5b36025fc5cb5304873e23332901e713e095fff59e4733df5a95ca5f760560b60e60d60c6193defff5f847560f61861061162661d6b56a869b7536dc61a5b25324883dc3372911e813f096fff5f43e05a05f961f61e62561c60962762962afff3e35a763361b63461263262862461760a5fd75d6c164c5b453c4923ea3392981ef14609dfff5cc5b76a761363562c53163f63769c744750fff5345a85b55b65b85bd6166386406b66ab69e6306b862b5cf5354943eb3412991f014709e5acfff5ba5d763664463964f6c364d6c56e96b45aafff5ce5be5bb6065b963e6cf6c66b96ac69f7776c26435c053348a3e133828f1e613d09449364562dfff64164e65165764264b6466ea652fff48965e66665069d6ec6c86d06ca6bb6ae6a17786a365b5c153d4963ed34229b1f21490a0344fff5d15c26206236b06aa6af75e75277a75ffff33a5ae5cd6476e06fa65377c6ed7627557487857146545d35404973ee34529c1f314a0a1fff6686c46db6596e26dd76f6d276d76c76b76a6586a26cefff65a6bc6f07877796c976175174776e6df65c5c35204773ce32527c1d312a08163163d5d4fff63a66465f6786776766756746735c6fff67a66b66265564863b62e6216146075fa7896d36855dc53748b3e533c2931ea141098fff48e5ab64a6696de6e4796788794786792784fff48c5d96606817106f778a77b7707637547497936e366a5ad53f49a3f134829f1f614d0a4fff5c46e86f66d56ef77d7a37917a17a079f79efff6bd6d75bf6f171179578b77e77176475674a7a56f96825db54449b3f23492a01f714e0a5fff3c05136fe6fd6fc65d7077066b7704703702fff66752b7123c16f86eb6e16d16c76ba6ad6a07607056835d853e4953ec34329a1f114809ffff5d55c75ed5d05da5dd5e95e85e75e65e55e4fff5de5d25c95bc5af5a259558857b56e56155475770966c5ea5414983ef34629d1f414b0a2fff52c6797256d67236d472172071f71e71d71c543680fff70f70b6f56f26e56d86cb6be6b16a479772467f5d652d4843db3322891e013708e66e66dfff67c67b67e68669269169068f68e68dfff68467d67066365664963c62f6226156085fb7a27136945eb5424993f034729e1f514c0a3fff70c7167187177987cb7ca7c97c87c77c67c5fff6fb7226ee7087a479b78e78177476775a74d7cf7156935ee54549c3f334a2a11f814f0a6672fff7c266f5c57bf7be7bd7bc7bb7ba7b97b8696fff7ce5c86717a779a78d78077376675974c7c17196895e05394903e733e2951ec14309a5ecfff7e97e86957cc7e57e47e37e27e17e07dffff5e27d07c36877a979c78f78277576875b74e7e67266975ef54649d3f434b2a21f91500a7fff68b6ff73270a73072f72e72d72c72b72a729698fff72771a70d7006f36e66d96cc6bf6b26a57a873368a5e153848f3e633d2941eb142099fff74174073f73e73d73c73b73a739738737736fff73472871b70e7016f46e76da6cd6c06b36a67ea7426995f054749e3f534c2a31fa1510a86657b67b57b4fff7b27b17b07af7ae7ad7ac7ab7e7fff7cd7c06617a679978c77f77276575874b7b37316885df53648d3e433b2921e9140097fff7dd7dc7db7da7d97d87d77d67d57d47d37d27ebfff7d17c47b77aa79d79078377676975c74f7de73568c5e353a4913e833f2961ed14409b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 13 13 57 P 2145 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2028

namespace Friedland.Binary.Ex1690
def P : Array Point := #[(865,3156,6210),(912,3446,332),(266,7910,4189),(498,3318,7523),(803,6799,2485),(992,3905,2934),(598,7305,7440),(224,4135,1141),(289,1145,6192),(98,5066,6549),(257,8088,7453),(546,8051,5777),(830,4931,7391),(151,2541,810),(748,605,7364),(871,5604,2705),(484,4586,825),(363,3557,2591),(626,5247,7480),(210,7919,4527),(489,3627,7089),(534,2134,511),(825,7525,4495),(938,116,765),(737,6883,3268),(728,6758,6432),(685,5123,10),(627,4044,6784),(889,2730,1999),(748,2665,5765),(892,516,1566),(940,4650,1817),(245,6582,7927),(146,6580,4449),(459,748,660),(1018,2622,7169),(521,8176,7642),(502,894,2470),(565,2385,5789),(128,4485,2726),(835,7556,4427),(209,7896,6549),(618,4483,4814),(295,3646,751),(611,6537,3154),(325,4716,1984),(298,1507,1552),(842,1530,271),(628,8039,5380),(267,3904,566)]
def ops : ℕ := 0x100300500a004006fff00200700b00900800c00d01200f01301100e01701401001901501601b01801dfff01c01a01f01e02002102302802e029022024fff02502602702a02b02c02d03203003303403903603102f03a03503703b03804103d03f03e040042fff04503c04304404604704804b04904afff04f04c04e04d05005105205405605305505805905b05a06105e05f05c06005d065fff06206606406306706a06906806b06c07106dfff06e06f0720700750740790770730a907d0ac0aa0ab0ad0ae0b00af0b10760b50b6fff0b30b20b70b40b80b90bc0ba0bb0bdfff0be0c00bf0c30c50c10c20c90c40c80ca0cc0cd0cb0c70d00c60d10d40cf0d207a0d5fff0d30ce0d80da0d60dd0d70d90db0dc0e0fff0df0de0e20e10e40e70e30e80eb0e50e60e90ed0ec0ee0ef0f10ea0f00f20f70830f40f80f9fff0fb0f30fe0fa0ff1010fc0fd102105fff10410710310610810a10910c10d10b10f10e111113114110117116115112082fff11811b11911a11c11e12011d12111f123126fff12512212b12c15215415315615a15515715815915d15b16015c15e15f16212407bfff0f516416316116516616716816a16916b16cffffff16d16e16f1701710f6173175172174177179176178fff17b17c17a18112d078fff17f17d17e18018218318618418918518818afff18b18c18718d18e19318f19019219119419519a19619719b19819919c1a112e07c1a2fff19f19e19d1a31a01a41a81a51a61ab1a7fff1ac1ad1b11af1b21b01b31b41b51ae1b91b71b81ba1bb1b61bd1bc1be1c0132089fff1bf1c11c31c51c41c21c61c71c81fc1fb1c9202fff1fd2032001ff2012042091fe20720620520a20820c20d20b21020e1cb12f0861cafff21121421320f21621221821521721a21b21e1cc21ffff21c21922222321d22422522622122022722822b22a22922c1cd129080fff22e22d22f23123223023323423523623723afff23b23824423923c23d24023f23e24124224324624524724924a24f24c1ce131084fff24824e24d24b25125025325725425525925b258fff25a25e25f25d25625c26026126426226526326726926626826b26d1d513008526a271270fff27226c27427327527727627827d27e2a5280fff2ad2a62a42a72a82aa2a92ab2b32ae2ac2b02b12b22af2791d012707efff2b42b61d22b72b92b52b82ba2bc2be2bb2bdfff1d42c22bf2c02c12c42c32c52c72c62c82ca2cb2c92cd2cc2d02cf2831d9133088fff2d12d22d32ce2d62d42d52d72db2d92da2ddfff2d82de2dc2e12df2e22e52e42e02e32e62e72e82ea2ec2e92ee2f02851d613608a2ef2f4fff1db2eb2ed2f12f22f72f32f52f62f9fff2f82fa2fe2fc2ff1aa2fd30030530a30130230330930730630c3042861d713408730b30ffff30e1cf30d3143083103113153123163131d831afff31731831931b31f31c32431d32631e34d32734e35232027a1d112807fffffff28235035435934f35135335835535d35627ffff35bfff35735c35a35f36135e36036336236436536a36636932b2841da13508c32832afff36c36736f36b36836d36e370372371322fff33037337a37437537637737837b37c37d37937e38138038532e2811dc13808bfff37f08d38338238438738c38a38638938838b08ffff38d38f39138e39239039839339539440439639e3973993a032d28b1dd13909039a39b39c39d39f3a53a13a23a7fff3a83b63f8fff3aa3a63a93ac3ad3ab3ae3b03b13f63b23f73b53af3b73f93b832c2871de13c093fff3b33bb3b93ba3c03bc3c23be3c33bf3bd3c4fff3c63c73c53c93b43d13cb3cf3c83cd3cc3d33fa3dd3d54113d03332881df13b09228dfff3d73fd3fb3fc4004083ff3fe401407403fff40640527b40c40b40940e40d40a41341241441055741541d3e932f2971ee14509c416419418fff3a341a41742a41e4af41f4204ac4223d4421423424425fff41b42742649f4284a042b4ae4a142c3a42fb2521a9100057fff1e432943142e43342d43042f43243443543afff1e233143743843e43c44643943b43d44544143f4534ad4513d233428a1e313a0913d644444044dfff44844244944744b5f34525f13cafff45e44a44f4544a44b145f4a35f44b25484614b04aa4793d83352901e113e095fff44c32128e4574784a54b34b94bc4bb4ba4c728cfff4a63234bd4c64be4bf4d44cb56355654960158a4c84603dc3362911e513f096fff4a23de44e4a74cd4cc4d34ca4b74d54d74d8fff3e04554e14c94e24c04e04d64d24c54b84ab60b56f4fa4623ea3402981e714609dfff47a4655554c14e34da3df4ed4e554a5f25fefff3e245646346446646b4c44e64ee56455954c4de5664d947d3e33422991ef14709e45afff4684854e44f24e74fd5714fb573597562458fff47c46c4694b44674ec57d57456755a54d6255704f146e3e133828f1e613d0943414f34dbfff4ef4fc4ff5054f04f94f4598500fff33750c5144fe54b59a57657e57856955c54f62655150946f3eb34429b1f01490a01f2fff47f4704ce4d155e55855d60c60062860dfff1e845c47b4f558e5a850162a59b6106035f66335c25024813ee34529c1f314a0a1fff51657258950759058b61d58061b61a61961850655057cfff50856a59e63562757760f5ff5f561c58d50a4713ce32527c1d312a0814df4eb482fff4e851250d526525524523522521474fff5285195105034f64e94dc4cf4c24b54a863758153348a3e53392931ea141098fff33c4594f851758c592644636642634640632fff33a48750e52f5be5a563862961e6116025f764159151845b3ed34829f1f614d0a4fff4725965a458359d62b65163f64f64e64d64cfff56b58546d59f5bf64363962c61f6126045f86535a75304893f23492a01f714e0a5fff26e3c15ac5ab5aa50b5b55b45655b25b15b0fff5153d95c026f5a659958f57f57556855b54e60e5b35314863ec34329a1f114809ffff48347549b47e48848b497496495494493492fff48c48047746a45d45044343642941c40f4026055b751a4983ef34629d1f414b0a2fff3da5275d35845d15825cf5ce5cd5cc5cb5ca3f152efff5bd5b95a35a059358657956c55f5526455d252d4843db3322891e013708e51c51bfff52a52952c53454053f53e53d53c53bfff53252b51e5115044f74ea4dd4d04c34b64a96505c15424993f034729e1f514c0a3fff5ba5c45c65c5646679678677676675674673fff5a95d059c5b665264963c62f6226156085fb67d5c354149c3f334a2a11f814f0a6520fff67051d47366d66c66b66a669668667666544fff67c47651f65564863b62e6216146075fa66f5c753748e3e733e2951ec14309a49afff69769654367a69369269169068f68e68dfff49067e67153565764a63d6306236166095fc6945d454549d3f434b2a21f91500a7fff5395ad5e05b85de5dd5dc5db5da5d95d85d7546fff5d55c85bb5ae5a159458757a56d5605536565e153848f3e633d2941eb142099fff5ef5ee5ed5ec5eb5ea5e95e85e75e65e55e4fff5e25d65c95bc5af5a259558857b56e5615546985f054749e3f534c2a31fa1510a8513664663662fff66065f65e65d65c65b65a659695fff67b66e50f65464763a62d6206136065f96615df53648d3e433b2921e9140097fff68b68a689688687686685684683682681680699fff67f67266565864b63e63162461760a5fd68c5e353a4913e833f2961ed14409b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 13 13 50 P 1793 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1690

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness3757 : BoundedSquare 13 17 :=
  LiftTwo.bounded 13 17 Ex3757.P 3927 Ex3757.ops (by decide) (by decide) Ex3757.check

theorem witness3179 : BoundedSquare 11 17 :=
  LiftTwo.bounded 11 17 Ex3179.P 3326 Ex3179.ops (by decide) (by decide) Ex3179.check

theorem witness2816 : BoundedSquare 11 16 :=
  LiftTwo.bounded 11 16 Ex2816.P 2956 Ex2816.ops (by decide) (by decide) Ex2816.check

theorem witness2548 : BoundedSquare 13 14 :=
  LiftTwo.bounded 13 14 Ex2548.P 2685 Ex2548.ops (by decide) (by decide) Ex2548.check

theorem witness2028 : BoundedSquare 12 13 :=
  LiftTwo.bounded 12 13 Ex2028.P 2145 Ex2028.ops (by decide) (by decide) Ex2028.check

theorem witness1690 : BoundedSquare 10 13 :=
  LiftTwo.bounded 10 13 Ex1690.P 1793 Ex1690.ops (by decide) (by decide) Ex1690.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3757
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3179
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2816
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2548
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2028
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1690
