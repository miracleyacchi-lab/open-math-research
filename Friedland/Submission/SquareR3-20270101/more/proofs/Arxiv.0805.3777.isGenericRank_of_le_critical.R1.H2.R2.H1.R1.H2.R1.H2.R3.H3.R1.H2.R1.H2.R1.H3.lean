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

namespace Friedland.Binary.Ex3468
def P : Array Point := #[(3459,50495,99347),(3647,55126,5307),(1061,126546,67014),(1991,53076,120355),(3211,108771,39756),(3965,62469,46931),(2390,116872,119029),(895,66151,18255),(1155,18317,99065),(389,81051,104780),(1027,129403,119243),(2182,128816,92429),(3319,78893,118249),(602,40652,12946),(2990,9666,117813),(3484,89652,43280),(1934,73376,13200),(1450,56908,41445),(2503,83942,119671),(838,126696,72421),(1954,58025,113418),(2136,34144,8164),(3298,120386,71920),(3752,1841,12226),(2948,110113,52275),(2910,108115,102898),(2737,81955,150),(2507,64695,108536),(3554,43665,31970),(2992,42626,92228),(3566,8256,25044),(3757,74385,29060),(978,105297,126818),(584,105275,71171),(1835,11956,10545),(4069,41951,114700),(2081,130807,122269),(2005,14295,39512),(2258,38154,92611),(512,71755,43615),(3337,120882,70817),(833,126333,104783),(2471,71727,77021),(1179,58326,12011),(2443,104587,50450),(1299,75452,31734),(1190,24101,24824),(3365,24476,4322),(2510,128621,86070),(1066,62460,9056),(368,88962,99301),(534,114921,19602),(3783,5065,110423),(329,117726,91662),(3781,108706,70858),(2800,51288,109821),(2889,68757,36128),(2138,106382,30868),(3480,28207,117315),(2784,77307,108169),(3891,54975,75982),(1128,59057,64574),(2705,84043,130582),(2869,120186,128774),(3250,46841,10797),(1329,80319,15120),(1993,76950,82595),(1374,110767,24954),(996,2125,95878),(1111,15354,92450),(904,48767,104148),(699,43587,55854),(3342,8152,13187),(3208,19184,112109),(2858,28676,5929),(3347,75218,83127),(3728,122752,70019),(2467,89207,9699),(110,16312,83231)]
def ops : ℕ := 0x1000002005fff00300800400600700900afff00c00b00d00f01000e01301701201101401801901601c01501b02101a01f01d02202301e026020025024fff02a02702802902b02c02e03102d02f033030032fff03403503703803b03603903c03d03a03f04004103e04304204404504704804604b04d04904c04e04a04ffff05505105305405005605205905706005805a05b05c06105dfff05e06406306205f06706806506606b06a06906e06d06c06f07107307207407507007607707b07a07807cfff07907e07d07f08008208408108308608a08c08508808908bfff08708e08d09008f09209109509309409609909a09709b09809c09d0a209e09f0a30a00a10a60a90a40a50a80ab0b00a7fff0aa0ac0ae0ad0b20b10b30af0bb0b50b40bd0b60b8fff0b90ba0be0bc0c00c10c20c40c30bf0c50c80c70cd0c90c60ca0ce0cf0d00cc0d20d40d10d50d3fff0d81230d61240d712112612512712212812912a12b12c12d13012ffff13113413513213312e13613913713813a13b13e13c13d14013f14114214514414314614a14b0da147148152fff14914c15014d14e14f15115415315515615915715815a15b15cfff15d15e16016116315f16516216716a16416616816916e16b16d16c17117217416f1700d9173fff17517617717817a17917b17c17e18018218118617d17f18afff18418518718d18318818918c18e19118b18f19019419219619319519719819a19919b19c19d19f0dffff19e1a01a61a21a11a31a71a81a41a51a91aa1ab1ac1ae1ad1b1fff1b01b31af1b41b21b61b81b51b91b71bc1ba1bb1c31bd1c21c01bf1c11c41be1cc1c91c51c71c60ddfff1ca1c81cb1cd1cf1ce1d21d41d01d11d51d71d31d61d91db1de1da1dcfff1dd1df1e21e11e01e61e51e41e31ea1ee1e91ed1e71e81eb1ef1f01f11f41f51f21f31f60dbfff1fa2481f71fe2421f824324424524724924624c24a24b24f24d25124e250252fff25425325825525725925c25625e25d26025a26126225b25f2632662672642651ec0cb269268fff26d26a26b26c26e27127027626f273275272274277fff27827927a27c27d27b27e28028127f28328228428528628828c28928a29228728b28d29028f2911fb0e0fff28e29329729429629529929829c29b29d2a02a12a22a429afff29e29f2a82a32a92a52a62a72aa2ae2ab2b22ad2ac2af2b12b32b02b42b52b72b92b62b82bc2bd1f90e22ba2bb2befff2c32c02bf2c12c22c52c42c82c62c72c92cb2ccfff2ca2cd2ce2cf2d02d12d22d62d42d92dd2d32d72d52d82db2da2dc2de2df2e02e52e12e22e72e62000e12e42e82e3fff2ec2e92ee2ef2ed2f02f12f32f22f42f62f72fb2f5fff2f82fc3002ff2fd2fe30130230330430a30630930530730830b30c31130d30e30f3123153141ff0defff31031331631931a31731b31831f31d31c365366363368364fff36736a36b36d36c36e36f36937337037137237537437637737837938037a37c37b37d3853823202040e3fff37e37f38138338438938638738838a38b38c38e38f38d390fff39139339239639839439a39539c39739b39939d39f3a139e3a23a33a43a03a83a63a93a53a73212010e63aafff3ad3ab3af3ac3b03ae3b13b23b33b43b53b83b63b73b93bbfff3ba3bc3bd3be3c03bf3c33c53c23c13c43c73c63c83c93ce3ca3cc3cb3cd3cf3d23d03d33242030e7fff3d13d43d53d63d73d83d93dc3da3dd3db3e03df3de3e13e33e6fff3e23e43e73e53e93ea3e83ec3eb3ef3ed3ee3f03f13f23f33f53f43f63f73f93f83fb3fa3222020e4fff3ff3fc3fe4014034084023fd40040440d40540640740b40afff40940e40c41241340f41441041541141941641741841c42241b41d41e41f4234214244254203232070effff32542742642c42942a42b42842f43042e42d432433431435326434fff43843743643b43943d43c43a43e44044248444148548848648948748a48b49048d4443272060e548c48efff49621049149448f49249549349849949c49749a49efff20849d49b49f4a04a24a44a14a34a54a64a84a94aa4a74ab4ac4af4ae4b14ad4b24b34b44433292090e84b7fff4b04b64ba4b54b94b84bb4be4c14bd4c24bf4c54bc4c3fff4c44c04c64c84cc4c94cd4c74ca4ce4cb4cf4d44d24d04d54d84d14d64d34d74d94dd4df44532a2050f0fff4da4db4dc4de4e04e14e44e34e94e54e24e64e74ea4ed4e84ecfff4ef4f34eb4ee4f04f14f44f54f24f64f84fb4f74fd4f94fe4fa4ff4fc50050150250344633020f0eefff21150550450650850b50750a50d51150950c50e50f513512fff5145165101fc51551751851b51951d51e51f51c51a52252152052352552452652952752b4513282120f1fff52852c53253152d52e52f53052a533534536538535537539fff53a53c53d53f53e54054154354454554254854c54a54654954b54d54754f54e55455355644732b20a0e9fff55055155855b55255755a55955d55e55c5555a655f5615635655a75a95a5fff5aa5a85ac5ad5ae5ab5af5b05b15b25b45b55ba5b65b35b85bf5b95b756043f31e1fd0dc5bb567fff5bc5bd5be5c15c05c35c45c55c75c65c95c25ce5cafff5625c85cc5cb5cd5d05d15cf5d35d25d55d65d95d45da5dd5dc5d75df5d85de5e25e55694483332130f2fff5e05e15db5e75e35ed5e45e65eb5ef5e95e85f25f05ea5eefff5f15f35ec5f45f85f75f55f95fa5f65fc5fb5fd5fe5ff6016046026006036056096075644493312150f444b606608fff60b60a60c60d60e61160f61061261361661a614452fff61861561761961b61d61e61f62061c62162262462762662362562a62862b62962d5684533322180f7fff33444a62c62f63063862e63163463363263763563663a63bfff33945764063964163c63d63e63f64264364664764464e64564864a64964b64f64d6505744563352140f3653651652654fff65965565765665865a65b66365d65f65e660661665fff66266a66466666766866966f66c66b66d67067266e67167467767a6736786795664553362160f567d675fff67b67667e67c68568368268468968768668d68c6886ca68afff6c667f6c76cb6c96c86ce6cc6cf6d06d16d56d86d26d36d46cd6dc6d66d968b56b45433a2190f86d76dafff6dd6db6df6e16e06e36e26de6e66e46e56e76e86ebfff6ed6ee6ea6ec6e96ef6f16f36f06f26f46f66f56f96f76f86fa6fb6fc7006fe6ff69456a45b33d21c0fb695fff7026fd70170470370770570670870970b70d70c70e70ffff69671070a71171571371471671771271971871a71b71f71d71c72272071e72372169757645f33e21d0fc57272472bfff72972772672872572a72c72d72f72e730732731735fff57373373473673773873a73973e73d73c73f73b74274174374074774474574669857545e33f21e0fdfff74874f74c74a74974b74d75174e75075475575375275775afff75975b75875c75d75675e76675f76276176776076876376576476c76d76a76b76f69d57745833b21a0f9fff2ea64c76e76977177277377077477577677977777f77877cfff69977b78077a77e7852eb78178278478378678978878a78778b78f78d78c79478e69f57c45a33c21b0fafff79079179379679579279a79879979779c79e79f7a079d7a4fff7a87a67e77e87e97ea7eb7ee7ec7f17ef7ed7f07f47f57f37f77f87f67fa7f97a369a5794593382170f67b7fff7f27a57fb7ff7fe7fc7fd80080180380880780280d805fff7ac80480679b80980c80a80e80b80f81081181281481581381a81681c81b8177b569b57845c3412200fffff81d81881f81e8198218228207a182382482682582c8298277abfff82a82b82e82f82d83383182883083283583483683b83783a83983c83883e7b469c57a45d34222110056cfff7a27a783d84183f84284084584384484884784a8498467ba57b84bfff7ad84e84f84d84c85085185285385485585685885985b85785a8617a968e56d44f32e20d0ecfff85d85c85e7b686385f86086686286486786886586a86b872fff7bb86986d86c87086e87586f87187487387887687787987a87b87e87c88187d7c569e57d460337222101fff88088b88388588688288787f88488888a88988e88f89189088cfff89389889289489789a89589689f89989b8a089c8a29088a18a58a48ac8a37b869357e4623432231028a98a78a8fff8a68ab8aa8b48ae8ad8b08af8b38b58bb8b78b98b88b68bafff8bc8bd8bf88d8be8c18c58c68c28c88c48c08c78cc8cf8cd8c98ca7aa68f56e44d32c20b0eafff8da8d557f8d68d78ce90a90990e90b91190c90d90f910912fff58591b91391791491591991a91692091c92191d91e91f9229249239289268d07d66a0584473344231110fff8cb8d992a92592792b92d92f92c92e930931932935933934fff8d88d393993c93693793893b93f93d94293e9419439409449469459489478de7b96a158146434522410394994afff3528e194c94d94e94f950951954955952956953958fff8e095795e95995a2fa96096195d96296396495f96596796896696c96b96e8db7c16b55964633542331127b07b2fff95b44c96996a96f97097297397497697197597a9787bd4657bffff97b97797f97c97997d98098198398298498798698598c98998a8d17ae69056f44e32d20c0ebfff5836a58dc98898b99098d99299398e99199499599999699a6a6fff9975709988e699c99b99e99d99f9a39a59a49a19a6a299a29a8a839aa8df7c66a45804683472261057be7c0fff9a99a79ae9ac9ab9af9b09b29b39b49b59b79b69b87c8fff7c29b99ba9bc9bd9be9bb9c09c39c49c79c59c69c89cb9c99d6a2a9d58e97c76aa586466348227106fff9cd4699d49ada2ea2b8dda2f9d7a2ca2da30a34a33a31a35475fff8f79daa389dba3aa3da32a3ba3fa3ea3ca45a40a49a41a43a46a429d88e87c96a258946a3492281079de9d99dca4da4ba44a53a4ea4cfffa52a4fa50a51a55a54a5cfff9e0a5a9e7a569caa5da57a5ea5fa62a7ea63a60a61b5ba65a64b4aa669dd8ec7d96b7597476355234113fff8b18e2a6ea67a6ba6da6fa70a72a68a78a76a71a73c6cb5efffa74a758d2a778b2a84a80a79a7fa7cb6ca82a87a89b4bc6bc7cb5ca819f68f97da6b85944773562351146b9fffa8aa88a85a91a8fa90a92a86a8da93a96b6fb6eb6dc6efffa95a94691a97a99a9aa9ba9eaa3aa1ba1aa2c8da98b60b4db70b71aa09f78eb7ca6a9588467346225104aa49c1aa5fff89daa6ab3aa7b4eab2ab5ab1c6fc9eab7c7dc8eaa98eaab49e5ab6b80fffab8ac2bb3b91b9fba2c9fc90c7fc70cafbd5ac49bf89e77d65c53b41a2f91d80b7fff58a7bc9dfabaabc9e8abbad3ac7ac8c80ca1cb2b4ccc1cc0fff5877c39e19f8acaac6ad6b4fb72b50b5fcb0ca0c8fc7ec6dcc2b61ad79e98fa7d86ba5984783572361158ed9e6b52b51fffb53b7e9f9b7fabdb7dc92ca2cd4cb3cd2cc58fbfffac39faad49ccb73b5db81b63ba3cc3cb4ca4c93c81c71cd1ba0ad89fe8e77cb6ae58b46c34b22a109fffacb7af6abac5accad9ae6b82b62b83b84ba4be6bb2bb1bb06a8fffadc7b1aaab75ae9addb64bc2ba6ba5b86b88b74b66b55cc6bb4ae49ea8f17cc6a758d46d34c22b10afffaab6ac9ecaacab9ac9acdaa8ae5aeaad5ae8adaaebaf6ae7fff6af9fcaf5afeaedadead2ac0ab0a9fa8ea7da6ca5ba4aa39ca3bc4af7a088f87d76b6595474353232111fff9fbbb5bc3aefbb6bc68eebc1bc5c82cf8c91cc4cd7cf4cf3fff8f0b8f9fdb06ba8bc8bd3bb7bc7cd3cc7cb6ca5c94c83c72cf9be4b189ff8fc7dc6bb5994793582371169d0fff9e2a0aadbb92ae3b90b85bd4bd2ba7bf8bf7bf6bf5bf49cefffa01af39e3c05afabe3bd6bcabb9baab8eb89b78b67b56cf5bfbb17a078ef7ce6ad58c46b34a2291087dbafbaeefffb9ab77af0b97b93b95b94b99bb8c08bbcc28c27fff7cdaf4b09aecc06bfabe7bd7bccbbbbacb9bb8ab79b68b57cf6c2aaf89ed8fe7dd6bc59b47a35923811759afffa049eeaafadfbceb96babcd5cfacd6d08d07cb1d05d04fff58e9d2a09afcbecc0eb07cfcbfdcdacc9cb8ca7c96c85c74d0ac30b1aa039007df6be59d47c35b23a119fffb08be8be9b0cbeebe5cebbd8cd8ce8ce7ce6ce5ce4ce3ce2b19bcdbd9fffaf9beac00d06cfbc07cd9cc8cb7ca6c95c84c73ce9c29b0a9ef8d47b369257145032f20e0edac1ad1a0bfffaceb04affb20b1fb1eb1db1cb1bb2bb2ab29b289f2fffb22b0fb02af1ae0acfabeaada9ca8ba7aa69a58a47a36d0dbdbb31a108f37cf6b159046f34e22d10cfff7d29cfae2b0dbebbf0d1ed0cd0bd1bd09d19d18d17d16d15fff7d0a0db00b2cc2bc0bd0ecf7ceccdbccacb5ca8c97c86c75d1dbefb0e9d18fd7e26c15a047f35e23d11cfff9f0bf9c09bddbffcfdd2fd1ad2dd2cd2bd2ad29d28d27d26fffbbdbdf9ebc01c2dd1cd0fcfecedcdcccbcb9ca9c98c87c76d31c0cb2ea0e9047e36c25a148035f23e11dfff6808c3c12c11c10afdc1fbc9c1dc1cc1bc1ac19c18c17c16fffb0b8e3c2e681c0dbfcbedbdabcbbbaba9b98b87b76b65b54ceac1eb2fa0c8ff7de6bd59c47b35a239118fffa059f3a25a00a0fa11a21a20a1fa1ea1da1ca1ba1aa19a18fffa12a029f59e49d39c29b19a098f97e96d95c94b93a929918cbac21b10a229017e06bf59e47d35c23b11afff8e4b21c45bdec43bdcc41c40c3fc3ec3dc3cc3bc3ac39c38903b2dfffc2cc23c0ac02bf1be0bcfbbebadb9cb8bb7ab69b58d1fc44b27a068e57c46a358246134021f0feb12b11fffb24b23b26b32b42b41b40b3fb3eb3db3cb3bb3ab39fffb30b25b14b03af2ae1ad0abfaaea9da8ca7ba6aa59a48a37d2ec2fb44a239027e16c059f47e35d23c11bfffc24c32c34c33d20d63d62d61d60d5fd5ed5dd5cd5bd5ad59fffc0fc42bfec20d30d23d12d01cf0cdfccecbdcacc9bc8ac79d67c31b43a269057e46c35a248136023f11eb16fffd56b139f1d53d52d51d50d4fd4ed4dd4cd4bd4ad49d48b46fffd669f4b15d33d22d11d00cefcdeccdcbccabc9ac89c78d55c35b35a148f57d46b359247135022f10ea24fffd89d88b45d64d85d84d83d82d81d80d7fd7ed7dd7cd7bfffa16d68d57b33d35d24d13d02cf1ce0ccfcbecadc9cc8bc7ad86c46b47a279067e56c45a348236124011ffffb37c13c56c22c54c53c52c51c50c4fc4ec4dc4cc4bc4ac49b48fffc47c36c25c14c03bf2be1bd0bbfbaeb9db8cb7bb6ab59d34c57b36a158f47d36b259147034f22e10dfffc69c68c67c66c65c64c63c62c61c60c5fc5ec5dc5cc5bc5afffc58c48c37c26c15c04bf3be2bd1bc0bafb9eb8db7cb6bb5ad8ac6ab49a289077e66c55a4483362241120b05d46d45d44fffd42d41d40d3fd3ed3dd3cd3bd3ad39d38d37d87fffd65d54b01d32d21d10cffceecddccccbbcaac99c88c77d43c55b34a138f27d16b058f46e34d22c10bfffd79d78d77d76d75d74d73d72d71d70d6fd6ed6dd6cd6bd6ad8bfffd69d58d47d36d25d14d03cf2ce1cd0cbfcaec9dc8cc7bd7ac59b38a178f67d56b459347235123010f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 17 17 79 P 3626 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex3468

namespace Friedland.Binary.Ex3328
def P : Array Point := #[(6918,25248,49674),(7293,27563,2654),(2122,63273,33507),(3981,26538,60178),(6421,54386,19878),(7929,31235,23466),(4780,58436,59515),(1790,33076,9128),(2309,9159,49533),(777,40526,52390),(2053,64702,59622),(4363,64408,46215),(6638,39447,59125),(1204,20326,6473),(5979,4833,58907),(6968,44826,21640),(3868,36688,6600),(2899,28454,20723),(5005,41971,59836),(1676,63348,36211),(3908,29013,56709),(4271,17072,4082),(6595,60193,35960),(7504,921,6113),(5896,55057,26138),(5819,54058,51449),(5474,40978,75),(5013,32348,54268),(7108,21833,15985),(5983,21313,46114),(7131,4128,12522),(7513,37193,14530),(1955,52649,63409),(1168,52638,35586),(3670,5978,5273),(8137,20976,57350),(4162,65404,61135),(4009,7148,19756),(4516,19077,46306),(1023,35878,21808),(6673,60441,35409),(1665,63167,52392),(4942,35864,38511),(2357,29163,6006),(4885,52294,25225),(2598,37726,15867),(2379,12051,12412),(6730,12238,2161),(5020,64311,43035),(2131,31230,4528),(736,44481,49651),(1067,57461,9801),(7565,2533,55212),(658,58863,45831),(7562,54353,35429),(5600,25644,54911),(5778,34379,18064),(4275,53191,15434),(6959,14104,58658),(5567,38654,54085),(7781,27488,37991),(2255,29529,32287),(5409,42022,65291),(5737,60093,64387),(6499,23421,5399),(2657,40160,7560),(3985,38475,41298),(2747,55384,12477),(1991,1063,47939),(2221,7677,46225),(1807,24384,52074),(1397,21794,27927),(6684,4076,6594),(6416,9592,56055),(5716,14338,2965),(6694,37609,41564),(7455,61376,35010),(4933,44604,4850)]
def ops : ℕ := 0x2fff00100400300500900600800700a00b00c00f00d00e010fff01101201c01301401501701601801d01f01902001b01efff01a02102202502302402602702802902c02a02b02d02f03102e03003503203803303703403603903a03dfff03e03b03f03c04004104404304504204804604704c049fff04d04f04a04e04b05005105405605505805305205705a05905e05b05d06205f06005c06506106306606406906806a067fff06b06c06d06f06e072070074073075071076077fff07a07907807c07d07e07b08007f08108208308408508808708608908a08f08d08b08e08c091090fff09209509809909309409609d09a09709f09b0a10a30a009e0a6fff0a50a20a40a70a90a80aa0ab0ac0ae0b00b10b20ad0b31020b50b40b61030b910110010510c0b7108104109fff10710610a10d10b10f11010e112111115114118119113116fff11a11b11711d11c11e11f12112012312212612512412712812912a12b12d13012c12f0b8131fff13212e13413713313513613813913b13c13e14213a13dfff14013f14114314414614514914a14714814b14c14f14e15014d1531561511541571521551581590bafff15a15b15c15d16115e16015f16416516616216316716a169fff16b16816c16d16e17016f17217317417617517117917717a17817d17c17b17e17f1801811831840bdfff18618518818c18718a18218918f19118b18d19218e193190195199fff19419619719e19819b19d1a019a1a519f1a11a21a61a31a71a41a81a91ac1ad1ab1aa1b10bbfff1ae1b31b01b21ba1b41b61b71bb1b81b51b92001bd206201203205204202fff20720a20820920c20b20d20e20f21321021121221621421721521921821d21b1af0af21c21afff22221e22421f22022322522122622722822a229fff22b22f22c23022d22e23323223123423523723623823b23923c23d23e24324123a24024224423f1bc0bcfff24824524624724a24b24c25024925124e24d252253254fff24f25525925a25625c25825725b25e26025d25f26126326226426926626826526a26d26726b26c1be0be26f270278fff26e27527227427627127327727b27927d27afff27c28128027e27f28228328528428b28628728928d28a28e28829128f28c2922902932962942971c00c0295298299fff29a29b29d2a129f29e2a02a22a32a62a42a52a7fff2a92ad2a82ab2aa2b32af2ac2b22b02ae2b12b42b52ba2b73013002b62b83023042b93032c01c10c1fff2bb30530630730a30b30830930c30d30e30f310311313fff31231431731531831631931a31b31c31d31e31f32032132532732232332932632432a32b3282bd1c20c2fff33032c32f33132e32d33733233333b33433633933a33dfff33833e33c33533f34034334234634434134534834734934a35034b34c35334d34f34e3543522c11c30c3357fff35535135635835935a35b35d35c35f36135e362360363fff36436636936536a36736837436b36c36d36e37037336f37137537637737837237a37b37c2bc1c50c5fff37d37e38238137937f38038338438538838738a38c389386fff39038b39239638d39339439139739539e3983993a439f39a3a23a03a539b3a33a93a13a62c21c60c6fff3a73a83ac3b23af3aa3ab3b13ae3b03ad3b53b33b43b6fff3b73ba3b83b93bb3bc3c03bd3be4003c23c540340140240440540740640840940a40b40d3c12c51c70c7fff40c40f40e41041241341b41641841141541441741941c41a41dfff41e41f42042142242542342442842a42b42642c42742942d42e43043142f4324333c42c41c40c4434435fff43943743643a43b43c43e43843d43f441440443fff44444744244844544644944b44a44c44e44d45045145245344f45845545645445745945b3c62c31c80c845ffff45a45c46245d46146045e46346446546746846a466fff46d46946c46b46f46e47747247047147447647547a47c47347947847b48547d47e47f4823c32c61c90c9fff48048348648748448a48148849048948c48e48b49148d494fff49548f4934964974924984994a049f49d4a149b49e4a34a24a44a54a64a84ab4a94aa3c72c71d10d1fff2c94ac4b04ad4ae4a74b44af4b14b24b34b64b94b54b7fff4ba4b84bb2be4bc4be5014c45024c14c750050350450750550650850b50950a50c50e4bd3c92d01d00d0fff51150f51050d51551651751351251d51451851a51c519fff51e51b51f52152252052352652452552752852c52952b52f52a52e53052d5335315324c33c82d11d20d2fff53453553653953753a53c53d53b53e54554053854353f542547541544fff54a54654954b54854c54f55054e55154d55255355455555655755855a4bf3bf2bf1bf0bf55b55ffff55956155c55d55e562563567566568564560565fff56956b56a56c57656f56e56d57257157057357557457857757957b57d57a57c57e5804c23d02d21d70d7fff58157f58258358658458558c58958858a58d58758b58efff59159059258f59559659459859759959b59a59359f59d59e5a05a15a25a35a65a75a44c03d12d61d60d64c55a55aafff5ab5a85a95ae5ac5af5ad5b05b25b65b45b14c8fff4d15b35b95b549a5bc5b75bb5b85be5bd5ba5c46005bf5c05c15c26016026035c84c93cb2c81cb0cbfff3d24c66045c760660860560760960b60a60e60c60d610fff3d64d061261560f61361861161661761461961b61a61d61c62062361e62161f6245c54d43d42d41d40d4626628629622fff62c62563062d62b62762e63162a63462f633632fff63563863663a63763b63964163c64063d63e63f64364464264a64764664c5c34d73d82d81d80d8648649fff64565165264e65064f64d65464b655653656657659658fff65c65d65e65a65b66065f66266366466166766566966866c66b66667066a5d14d23d52d51d50d566f66dfff67266e67367167667467867f67567767967b67efff67a67d67c68068268168468968368568668768868b68c68e68f68a6916906926935c64dc3dc2d71dc0dc694fff69869569669769b69969a69f69d69e6a16a26a56a0fff6a36a76a46a86a66aa6a96ab6ae6ac6af6ad6b06b16b26b36bb6b76b46b56b96b65d34d33d32d31d30d35d06bc6b8fff6bd6ba6c16c46c06c56c26c86c76c36c66c96d1fff5c97027006d070170470370670570770870970a70c70d71070b70e71170f6d25d24d53db2db1db0dbfff71271371771471871971a71571e71671c71b72271f71dfff72072172372472672872572972772b72e72a72f72c72d7327307347397367356d35d44d63d72da1da0dafff38e68d73173373773873d73a73b74173c74574074273efff6d574374773f74474d38f74674974874a74b74c74f74e7507517527537567576d45d64d83dd2dc1dd0ddfff75475575975d75875a75b75e75c761763760762766764fff75f76576776976876a76d76e76b76c77076f77277377177577477877677777a6ca5ca4ca3ca2ca1ca0ca779fff77c77d77b77f77e781780785783782784786788789fff78a79278c78779078e78b78d78f79579379679179879979779f79a79479b79d6d65d84da3e12e11e10e1fff79e7a37a67a17a07a27a47a57a97a77a87aa7ae7ab7ac7adfff7af7b17b07b27b47b37b57b67bc7b87b77bd7b97ba7bb7c07c17be7c27c46d85d54d93d92d91d90d95cbfff7bf7c37c78008017c880480b80280580680880c8077c95d9809fff7d180380d80a80e81281180f81381081581681981781b8188147c56cb5ce4ce3ce2cb1ce0cefff81a81c81d7d482081e82182281f82382682582782482afff7d082982d82c82882f82b82e83083283383483583683783983d83183a8387d26d75d74dd3e22dd1e20e2fff83b83c84284183e83f84084584784384484884684a84b84dfff84984e85084c84f85285185685585385985885785d85e85b86285485c7d66d95db4db3e02e01e00e085a861867fff86386085f86586486986686a86886c86b86d86e86f870fff87287187387487587687787c87887987a87d87e87b87f8808817c66cc5cc4cc3cc2cc1cc0ccfff8888835da88288988488588688788b88a88c89188e88dfff5e088f89489889389989289089589689789d89a89e8a089f8a18a28a38a47da6da5dc4e13e42e21e40e4fff8a58a78a68a98ac8aa8b08a88ad8b58b48b28b38b18b6fff8ab8b78bb8b88bd8b98bc8c18c08ba8c28c38be8c48c68c98c58c78c88ca7d86dd5dd4de3da2de1de0de8cb8cefff3de8d18d08d58d390590290790090190b9038d4fff8d990490690890a39d91090990c90e90d9129119159139169149189178d27d36db5de4e33e32e31e30e37cc7cefff9194cb91a91b91e91c92191d9209259239229247db4e07d5fff92692992792892b93193393292d92c92e93492a9399309358cc7ca6cd5cd4cd3cd2cd1cd0cdfff2e46e08d693693a94093793893b93c94394194293d9446dcfff93e2ce9478d894694894594994a94b94c95194e95094d952a119558da7e16e15e14e23e52e51e50e57d97dcfff95395495695795995895e95d95a96195b95c9647e0fff7dd96396096296596696896996a96c96796b96e96d9719709759738db7e26de5e24e43e62e61e60e6fff9724e697497c97b9768d7977a10978979a13a14a12a204e5fff8e597d97e98097a98198398298498898798598998698ba17a1598a8e07e36e35e44e73e72e71e70e798c98d99098e995992991994993fff998a229969999a1a16fff9a099799a99b99d9a29a39a99a49b1a409a59a6a189b09b3b01a239b28e27f06e55e54f03f02f01f00f0fff8ae8dc9a79b69b89bba07a009b5a03a01a0ba02a05a08fff9c0a048cda098afa0ea21a19a06a29a1ba30a0ab11b02a1aa1ea2a9b78f27f26f05f04f23f22f21f20f26f2fffa24a25a26a27a2ba31a28a33a34a32a39a36c11a35fffa37a3a6cea38a3ba44a50a3ea42a41b42a43a47b10b04a45a55a519d08f17e46e45f14f13f12f11f10f1a4699ea48fff89ba49a4ea4ba53a52b12a54a56a5ac01a59a588e3a579bca61a5bfffa65a60a62b14a4aa80c20c10c03c31b40a7099c89c79c69c59c49c39c29c19c09cfff5e67d79b4a63a649baa72a66a5ea68c04c21b05c41c00fff5e37de9b99d1a75a74a71a73a90b13b03c32c22c12c02c42b00aa09c18e47f16f45f24f43f42f41f40f48e69c2b15a76fffb18b209d3b17a78b22c14c13c52c51c308f0fffa799c3a7a9a8a7bb16a83b06b41c43c34c23c15c05c53b23a819d78e17e56e95e74e93e92e91e90e9fffa2e7cb6e6a85a84a82a91b07a88b24b21b26b43b51b446f1fffa897cda69a87a95a93b25b50b08b45b27b2ab1ab0ac45b52aa29c48ea7e66e25e94ea3ea2ea1ea0eafffa6a6e79d2a6ba92a86a8aa67a98aa5a99aa3aa4aa1aa6fff6ea9d6aa9ab0aa8a94a8fa7ea6fa5fa4fa3fa2fa1fa0fc24b53ab29c68f37f36f35f34f33f32f31f30f3fff9d4b54a77a96b56b608e7b55b62c25c74b61c72c55c40fff8e9b289e2ac2b32b64b72b46b82c54c46c33c26c16c06c75ba2ad29d88f47f56f55f44f53f52f51f50f59acfff9bd9e3a97b33a9ab30b31b66b70b65b63b92b91b909aafff9d5aae9beba1ab4b81b73b68b58b48b34b2bb1bb0bc71b93ab89da8e87e86e85e84e83e82e81e80e87f4ab5aaafffb3bb3aab1b38b37b36b35b47b4abc2bc1b4bfff7e7ac3ad1aa7b71b95b83b74b6ab5ab4cb3cb2cb1cb0cc73bc3ab39c78f67f66f65f64f63f62f61f60f65f5fff9dd9c8a6ea9bb6cb57b5bc36c76c44c83c82c81c50fff5ea9ae9e1ab6b88ba8ac1c78b98c58c48c38c28c18c08c85bc8ad39dc8f87f86f85f84f83f82f81f80f8fffac0b84b85ac5b8ab80c68b75c56c65c64c63c62c61c60aabb6bb76fffaafb86b96c80c77ba0c57c47c37c27c17c07c66b9ba9f9c98cf7cf6cf5cf4cf3cf2cf1cf0cfa7fa8e9e0fffa8babeab9ad8ad7ad6ad5ad4ae3ae2ae1ad09ccfffadaac8abcaaca9ca8ca7ca6ca5ca4ca3ca2ca1ca0cc88b78ae89e88ec7e96ec5ec4ec3ec2ec1ec0ecfff7ec9aba9eac6b87b8cc98c87c86c95c84c93c92c91c90fff7ea9e5abaae0bc0ba5c89c70c69c59c49c35c29c19c09c97b8bac79ad8f57fb6fb5fb4fb3fb2fb1fb0fbfff9cab94ba3b7ab9ac79ca8c94ca6ca5ca4ca3ca2ca1ca0fffb5cb7c9c5b9cbc5c96c8ac7ac6ac5ac4ac39c2ac1ac0acaaba6ae59e68fc7fc6fc5fc4fc3fc2fc1fc0fcfff6be8bfbacbabbaaab7bb8b67bb6bb5bb4bb3bb2bb1bb0fffac48ddbc66bfba7b97b89b77b69b59b49b39b29b19b09c67bb7ae69e48f77f76f75f74f73f72f71f70f7fff9de9cd9fc9d99e79e99f89f79f69f59f49f39f29f19f0fff9ea9db9cf9bf9af99f98f97f96f95f94f93f92f91f90fc3abbaac99f98f97f96f95f94f93f92f91f90f9fff8dead9bdcb7bbdab79bd8bd7bd6bd5bd4bd3bd2bd1bd08fbae4fffbc4bbcba4b9db8db7db6db5db4db3db2db1db0dc99bdbadf9df8df7df6df5df4df3df2df1df0dfacbacafffadcadbadeae9af8af7af6af5af4af3af2af1af0fffae7addacdabdaada9da8da7da6da5da4da3da2da1da0dca7bc7afa9fa8fa7fa6fa5fa4fa3fa2fa1fa0fafffbbdbcabccbcbc9acd9cd8cd7cd6cd5cd4cd3cd2cd1cd0fffba9bd9b99bb9ca9c9dc8dc7dc6dc5dc4dc3dc2dc1dc0dcddbc9af99fd8fd7fd6fd5fd4fd3fd2fd1fd0fdacffffccdacc9cbccacc9cc8cc7cc6cc5cc4cc3cc2cc1cc0afcfffcdc9ceacecacc9cc8cc7cc6cc5cc4cc3cc2cc1cc0ccccbcdaec9ec8ee7ee6ee5ee4ee3ee2ee1ee0ee9fbfffcfdcfcafbcdacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0fff9eecdecceaeacaec9ec8ec7ec6ec5ec4ec3ec2ec1ec0ecfabddafd9fe8fe7fe6fe5fe4fe3fe2fe1fe0fefffaeebadbecbbbbeabe9be8be7be6be5be4be3be2be1be0afefffbdebcebbebaeb9eb8eb7eb6eb5eb4eb3eb2eb1eb0ecadbedaed9ed8ed7ed6ed5ed4ed3ed2ed1ed0edfffbfebfdbfcbfbbfabf9bf8bf7bf6bf5bf4bf3bf2bf1bf0fffbeebdfbcfbbfbafb9fb8fb7fb6fb5fb4fb3fb2fb1fb0fcfebffaff9ff8ff7ff6ff5ff4ff3ff2ff1ff0ffabfcbecbdcbcfffcbacb9cb8cb7cb6cb5cb4cb3cb2cb1cb0cfbfffcdbccbabbcabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bcbbbebaeb9eb8eb7eb6eb5eb4eb3eb2eb1eb0ebfffceecedceccebceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0cfffffcdfccfcbfcafc9fc8fc7fc6fc5fc4fc3fc2fc1fc0fcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0ef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 16 16 78 P 3483 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex3328

namespace Friedland.Binary.Ex2916
def P : Array Point := #[(69,149214,222150),(411,200219,16544),(131,30912,129876),(390,117832,123797),(334,99514,206760),(108,24605,127889),(15,234178,219091),(200,113448,159237),(391,201106,553),(357,116756,69817),(370,210194,59969),(303,247798,26799),(462,83213,8019),(12,6671,170275),(278,2414,246193),(452,99931,179958),(111,254029,110656),(372,7613,138315),(114,200200,114790),(481,129975,144929),(120,90624,60521),(347,57353,199478),(236,249626,75965),(475,5634,109100),(429,240195,145872),(473,168374,26215),(96,164982,260190),(371,225430,77697),(62,194812,87215),(459,189133,255133),(365,131282,245483),(496,110653,133096),(425,238600,175717),(98,79527,74491),(301,255185,231337),(256,221826,246655),(259,103116,154404),(437,9051,125889),(125,194965,209035),(207,108610,174259),(89,96240,143865),(452,184298,203382),(346,193519,98227),(45,115072,174001),(261,28294,204065),(84,136561,220189),(202,97131,128371),(376,7753,123030),(23,80880,184388),(435,257737,161169),(304,151566,103180),(332,44657,44196),(258,59491,257446),(7,201989,52303),(277,241196,225520),(281,60864,106026),(264,90132,249684),(434,151466,92609),(236,238487,70590),(338,143654,159632),(491,191208,1497),(197,205431,224645),(421,250255,232307),(481,194119,134349),(415,33882,135969),(399,147157,53867),(219,248964,14713),(247,228068,95614)]
def ops : ℕ := 0x2003004fff00000100600500800700900a00b00d00c00efff00f01001201401301101501601801701901a01d01e01b01f01c02002102202302602902802402702502b02a02cfff03602e02d02f030032033031037035038039034fff03b03a03d03e03c03f04004104304604704204904504a04804404b04e04c04f04d053050054051052055fff05605805705c05905b05d05f05a06005e061062067064fff06306806a06606906d06b06506e06f06c07007107307407507707207b07607807c07a07908307dfff08407e07f08608208008908108508808708a08c08e08b08f08d090092fff09109309409509909609709809a09c09d09b09f09e0a00a10a20a40a30a60a50a70a90aafff0a80ae0abfff0ac0af0ad0b00b40b30b50b20b10b60b70b80bbffffff0c10b90ba0bc0bd0be0bf0c00c30c50c20c60c80c40c70c90cd0ca0cb0cc0ce0d20d40cf0d1fff0d00d30d50d90d80d60dc0da0e00dd0db0e30de0e10df0e50e2fff0ef0ec0e40ea0eb0ed0ee0f40f00f20f50f70f10f30f80fb0f60f90fd0fe1001440ff1011470fcfff14514614c14914a14d14814e14b15015515214f154153156151fff15715815915b15c15a15f15d16316016116615e16216416516716a16916816c16b16d16f17010217317117517216e174177fff17617a17817917c17b17e17d17f180fff18118218318418518718618b18a18818918c18e18f18d19019119519219319719819619919a105fff19419e19b19c19f1a019d1a11a21a41a71a91a61a51ab1a81acfff1ad1ae1aa1b11a31b01af1b51b21b61b31b41b71ba1b91b81bc1bd1bf1be1bb1c01c21c11c31031c6fff1c41c5fff1c71c81cb1cd1c91cc1cf1d01ce1d11ca1d41d6fff1d71d3fff1de1d81d21d51d91da1dc1dd1df1db1e01e71e11e61e21ea1e31e51e81e91ee1e410410afff1eb1ec1ef1f31f11f01ed1f21f51f41f61f91fa1f71f81fcfff1061fd1fe1fb2001ff20220120320620520420720820920a20b20c21320e20d20f21021421110efff21221621521721821d22421a21c21f21e220221222226223228227fff22e22f23023223423123923523323623723a23b23d24023824424324228824628a28924111028bfff28d24728c29028e29129329228f29629429929529829c29a29d2a0fff29f29e29b2a52a12a32a22a42a82ac2a72aa2ad2a62b02ae2ab2b12b22b82af2b3245108fff2b624a2b42b52ba2c12b72be2b92bf2bd2bc2c02c22c32c42c5fff2c62c72cc2c82c92192cb2ce2d42ca2d02d12d32cf2dc2d22d62d52d82da2db2d72e12d924910f2dd2defff2e22e62e02e52e42e92e32e72ea2eb2ed2e82f02ee2effff2ec2f62f22f42fa2f32f52f72f82fb2fc2f12df2cd2bb2a92972fd2f92fe2ff300301304248113fff11130330624c30830230c30530730930b30a30d30e31231031424d112fff31631531331730f31131931a31831d31c31e31b32231f32032132732632332432525511424f328fff32b32932d32c32a32e32f331332330335333334337336339252fff33833b33d33c33e33a33f34334034134234634434534834a34935134734b34c34e25911734ffff35034d35235435535735335635935835b35a36135c360362fff36336437636536936637436a36837737537237337937b37a37c37d37f37837e385384380256115fff38a38738138938638838c38b38d39039738e3983cc3963cd399fff3cf3ce3d63833d03d53d13d23d33d43d83d93db3d73da3de3df3e03e13e33e23e43e539c253118fff3e83e73e63e93ea3eb3f03ec3ed3f13f23f33f43f53f63f83f93fbfff3fa4023f73fc3fd4043fe4033ff40540b40640740840940c40a40d40e41041540f39e25711b414fff41641741141841941a41b41c41e42141f42041d42242842342642a42742c429fff42b43142d42e42f43343243043443543943a43d43843c43b43f44036b2290e6254fff39a43e44544444644144344b44a44744c44d44e44f442450451fff25845345239b45445745545945845c45645d45f46145e46046646346246546446939d25a11dfff46746b46846a46f47247346e47547447047947747b47647147dfff47848048148248348948548648848448c48748b48a48d48e49649249549349449949839f25b116fff39239149749c49b49a4b64b74b84b94bd4c94ba5115105125193a33a4514fff51351651752051551a51851e51f52152251d52451c51b5235255265284bb39325110dfff52b52a52752e52952c52d52f53053153253353453553753853b539fff53a53653c53e53d54153f54354654054754854254454a54954b54554e54f5544ca3a025c11c122fff54c55154d55255055855355555b55655755c55a55955e55dfff56311e55f56056156556656256456756856b56a56956c56f56d56e5755735705724bc3a5261120ffffff4be57157647a57457a57957757f57b57857e58057c57d581ffffff47c5834c058258558458958658b58758d58858c59258a58e58f8dc5905935944cc3a125d119fff59759159559859659959b59a59c59e59d59f5a15a05a25a35a55a6fff5a75a85ac5a45a95aa5ad5ab5ae5af5b45b55b05b15b25b65b35b75b95b85ba4cd3a225e11afff5bb36c5bc5c05c35bf5bd5be5c15c25c45c55c75c85c65cb9005cafff5cc5c95cf36d5d15d45cd5ce5d05d25d75d55d65d85d95db5dc6795de6545e04cb3ad25f125fff49d3a65da5dd5e25ea5e35e15e85e95e55ec5ed5ee5eb5fa5fffff3a84cf5fb5fe5f05fc6015fd65860065765560260365665965b65e65c65f65a60c4db3ab260121604fff60565d66066566266166366766b66966666866d66a66c66f61e66e670672fff6745e467167367567767a67c67867b67d67f67e6816806826836064bf38223e0fafff26968468568a68668768960768d68b68c68e69068f69169d694262fff6926956966995e669c69869369769e69f6a86a06ab6a26a16a66a46a36a56084dc3b226e12afff6a76aa6a96ae6af6ad6b060d6b36b56b16b76b46ba6b28e28eefff6bd6b96b66bc6b85df6bb6bf6c06c46c26c16c36c98e18ef8dd6c76c56c66c860b4da3a9264123fff6cd6ca23c6cf6cc6ce6d26cb6d46d58f39266d86d38de902905fff6d96d66dc23f6d76dd6da6db6e06e16de6df6e46e58f48f08df6e69016e96ea60e4d03aa265126266fff4c14c46096ec60a6e86ed6e76ee6eb6f76f06ef6f26f16f326afff6104ce49e6f569b6146f66f96fa6fd6fb6fe6fc7016ff7056e39036f870060f4de3ae26b127fff70235d70370470970b70a70e70c7087117148f270d7107aa8f1fff70f71271371a71b35e71771c71d71e72072372d72e7417ac7228f89147b072461f4c23b1267132fff72172c73e61574079874479c72f7997ab8e08e48e59138f691271ffff73061172573173f79b74274379d79e79f7a079a7a18f58e38f79047ad7466124df3af26f12bfff4c86226186257477ae6d17a47a37b17b39297af9159167b5924fff4d26216137b65ef74a7b27bd7cf92a7337bc9189199078fa8e89089287bf7456204ed3ba26d133fff4c363161a7be3bb7c07ce7c27277c47c17f391b7f290690a8e6fff3b34dd61d7d05f374b7f47d27d191c7f57c37d391790b8f98e793b95c8057326234e03bc276134707fff75071671572674973574873475174c74d755752754763762fff75775a75674e73a72a7187066f46e26d06be6ac69a68867666495a95f7f67676444ee3bd279135395fff1097e26167297e07537d47c57c890991d93692794a925948fff63075910b91a3677647f791f91e9397e193892b93a94c95b990a4496c7f97656274e13c0278137fff4ec5d34ef6267d57c77197697d67d97e37fa7d77f87e4806807fff49f6244d176a7e67fe6287fd7fb8178087fc7e57d87c67b47a29a297e8047766334f23bf27713864327b75cfff80964280a80b80c80d81081a90c92092e92d949a20fff6356297688292257e780f8188e995d82893782aa5790d8fb92f93096183b7886484f33c227c13afff7867da76692c81680e81976b8ea93c93d94b94f94da34a33a32fff77476d81b82b73783a87094095095293f96096e9809ea9a4a21a2399281f78a6464c53be27a1365f2fff73682f9315f482c90e83194e96296596f970a47a22a45a567ea63662a77782dfff83c95395e9839719959c69a7a35a46a37a25a499b985e7385f54a037022a0e8789fff81c8fc94195495596494296797396d9cb9729819c89749effff7759eb83d9c79b49a399197f97696895193e93292190f8fd8eba5ba0e84d78b6454d73c127d139fff76f77181e62b82e81d76c943963966978a91979a59a58a68a8c78762dfff77b83e73983f84095697a969977945933975a4ba39a27a8f99484c77062f4e23a726311f74f4f1fff63963282282083282183083384284184f88584e8838824e4fff64761b78d8448468508458378258138017eb7dd7cb7b97a7a6a9ec8547786344f03ac268124fff85f75d87294476e97b985843982a5d993a69997a6ba7ca7ba7a7effff7727588608719849a8996a0f9b5a8d9f0a6ea5ca4aa38a26a7f9cc88477c6384f43b026c128773fff84962c6497ec8518347e97e88ad8ac8618738a98a88a78a6fff77962e6198868748628528478358238117ff7ed7db7c97b77a5a6da138aa78c64a4e53c428013cfff5f836e87573c9b78779b69869baa6fa80aa39b8a7da8ea9fa933c563b88777a9edfff8639a5989a109c9a90a7ea6ca5aa48a36a24a9e9bb87673b5f748f36f22b0e777dfff85b27e86b85885786485588a85386587a88888d8ba8b98b8fff77f8ab24e88987e8678568488368248128007ee7dc7ca7b87a6aa4a148bd78e64d4d43ca28113dfff88e9988b098b4e699d9ca88b9ceaa0ac8ac7aa1ac5ac4ac3ac28aefff4e788c9ee87d9579a698da11aa6a92a82a70a5ea4ca3aa28ac99d18bb78163d4f73b527112dfff86686872898c98a869988987ab8a81ab6ab5aa2ab3ab2ab1ab07918b38be88f9f59befff99bacda19aa9a94a85a73a61a4fa3da2babb9ad86d72b5e74a135f21b0d7fff22c4b34b24b14b04af4ae4ad4ac4ab4aa4a94a84a74a64a54a42864f64ea4d54c6fff4a249047e46c45a4484364244124003ee3dcab49c087873d5f94b437122d0e99f18b199986c9d3fffa979f2879ac6aedaecaebaeaae9ae8ae7ae686afff8af99a9d087c9f99acaccab7aa8a96a84a72a60a4ea3ca2aaf09f48b277e63a4f53b427012c8598918b5fff9f79f6b39aba9f3acab35b34b33b32b31b30b2fb2efff85a8b48909f89c1af39afacfabdaaba99a87a75a63a51a3fa2db36a128bc79264c4d63c628213e79064efff99eb17a15af1b149bdaeeaa5b10b0fb0eb0db0cb0bb0afff637b3a7809cd9bcaf29a9aceabcaaaa98a86a74a62a50a3ea2cb11a168bf7956514e93c928514175efff99c9aaae1ae0adfade9abadcadbadaad9ad8ad7ad6ad5ad4a1afffb3d75fb129c2af599fad1abfaada9ba89a77a65a53a41a2fae39b08c078263c4f83b627212e9c3142b075f6b05b04b03b02fffb00affafeafdafcafbafaaf9af8fff129b379cfb135f1aefaddacbab9aa7a95a83a71a5fa4da3ba29b01a178c178f64b4e33c327f13bfff8c39b19d4a099aea07a06a05a04a03a02a01a009ff9fe9fd9fca1dfff9fb87f9d59c59b39a198f97d96b9599479359239118ff8edb19a0b8c778363f4fb3b727312ffff50e50d4e84f950a5095085075065055045035025015004ff4fefff4fa4eb4d94c74b54a349147f46d45b4494374254134013ef3ddb3ba1b8c579364f50b3c728313f761fff8a38a28a18a087b89e89d89c89b89a8998988978968958947968c48b6fff89288086e85c84a8388268148027f07de7cc7ba7a8b159bf89f75b6174d338f24b107fff9d2b2ba0ab29b16b27b26b25b24b23b22b21b20b1fb1eb1db1ca18fffb389d7b1bb09af7ae5ad3ac1aafa9da8ba79a67a55a43a31b2da0d8c27856414fd3b9275131b3ffffb4f63eb4db4cb4bb4ab49b48b47b46b45b44b43b42b41b40652fffb3eb28b1ab08af6ae4ad2ac0aaea9ca8aa78a66a54a42a30b50a088c87846404fc3b82741309e9fff9e79e69e59e49e39e29e19e09df9de9dd9dc9db9da9d99d8a1ea0c9fafff9d69c49b29a098e97c96a9589469349229108fe8ecb2c9e88a476061c4d839425010cb51b62b61fffb5fb5eb5db5cb5bb5ab59b58b57b56b55b54b53b52fffb4eb3cb2ab18b06af4ae2ad0abeaaca9aa88a76a64a52a40a2eb60a1c8c679465050c3c8284140fff8da8d98d88d78d68d58d48d38d28d18d08cf8ce8cd8cc8cb8cafff8c98b78a589388186f85d84b8398278158037f17df7cd7bb7a9b63a1f8db79765350f3cb287143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 18 18 68 P 3058 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2916

namespace Friedland.Binary.Ex2700
def P : Array Point := #[(3459,12624,24837),(3647,13782,1327),(1061,31637,16754),(1991,13269,30089),(3211,27193,9939),(3965,15618,11733),(2390,29218,29758),(895,16538,4564),(1155,4580,24767),(389,20263,26195),(1027,32351,29811),(2182,32204,23108),(3319,19724,29563),(602,10163,3237),(2990,2417,29454),(3484,22413,10820),(1934,18344,3300),(1450,14227,10362),(2503,20986,29918),(838,31674,18106),(1954,14507,28355),(2136,8536,2041),(3298,30097,17980),(3752,461,3057),(2948,27529,13069),(2910,27029,25725),(2737,20489,38),(2507,16174,27134),(3554,10917,7993),(2992,10657,23057),(3566,2064,6261),(3757,18597,7265),(978,26325,31705),(584,26319,17793),(1835,2989,2637),(4069,10488,28675),(2081,32702,30568),(2005,3574,9878),(2258,9539,23153),(512,17939,10904),(3337,30221,17705),(833,31584,26196),(2471,17932,19256),(1179,14582,3003),(2443,26147,12613),(1299,18863,7934),(1190,6026,6206),(3365,6119,1081),(2510,32156,21518),(1066,15615,2264),(368,22241,24826),(534,28731,4901),(3783,1267,27606),(329,29432,22916),(3781,27177,17715),(2800,12822,27456),(2889,17190,9032),(2138,26596,7717),(3480,7052,29329),(2784,19327,27043),(3891,13744,18996),(1128,14765,16144),(2705,21011,32646),(2869,30047,32194),(3250,11711,2700),(1329,20080,3780),(1993,19238,20649),(1374,27692,6239)]
def ops : ℕ := 0xffffff001004ffffff00700200800c00600900b00500a00d00300f01100e010012013fff01501401801701b01e01601901a01d01c01f022023fff02402102002702602902c02802a02d02502b02e02f03303003203603103403803503a03d03703b03903c03efff03f040041042046047048043044049045fff04c04b04d04a04e05104f05005305205405805905705605a05505b05c05d06005e06205f065063066061067fff06406a06906d06b06806c06e06f070071076fff07207307407507707807907b07e07a07f08408107d08708508007c08608208908808b08d08ffff08a08c08e09309109009509909209409609809a097fff09e09b09c09d09f0a60e20e40e50e10e30a10e90e80e70ea0ed0eb0ef0e60f00f10ec0ee0f20a2fff0f30f40f50fa0fb0f70f60fc0fd0f91010f80fe0fffff10210010910310510410a10b10610710c11010810e10d11410f11511111311611911b1171120a0118fff11a11d11c11f11e122124120123121125128129127fff12a12e12612d12b12f12c13013113213513813413613313913713a13d13e13b14213f13c0a8fff14014314114414514a14714614b14914815014c14e14ffff15114d15315215515415615c15d15715915815a16015e16215b15f1611631661681671690a3fff16516b16f16a16c16d16e17417017217317517117afff17717617817917d17c17b1c418018217e17f1c21c31811c61c51c71c91cd1ca1c81ce1d31830a7fff1cb1d01cf1d41d21d11cc1d61d71d51d91da1dc1d81df1dbfff1dd1e01de1e51e11e61e21e41e71e31e81e91ea1f21ec1eb1ef1f01ed1f41ee1f118a0a91f31f5fff1f61891f91f81f71fa1fb1fd1fe1ff1fc201fff18720020320420220520720920620820a20b20c20f21020d21121420e21221621521321a1880aa217fff21b21e21921d21821c21f221222224223227220fff22b22922622822a22522c22d22e23322f23123023223a23423523723d23623c23b2412401860a5fff23e23f24324424224824a24d24724924e24b25025124ffff24c25225725325425525625c25825925d25b26225a25f25e2602612672642632652681900affff18b26926c2a32a52a82a42a72ab2a62b02ae2aa2adfff2a92af2ac1842b22b12b32b42b52b62bd2b72b82ba2b92bb2be2bc2c02bf2c22c32c126a18d0acfff2c42c72c82c62c52c92d02ca2cf2cb2cc2ce2cd2d4fff2d12d32d22d52d72da2d62d82d92df2dd2db2e12e22dc2e52de2e32e42e02e62e72e926b1960b5fff2eb2ea2e82ec2ed2f02f12ee2ef2f22f32f52f42fb2f82f62f92f7fff2fd2fc3002fa2ff3022fe30130330430630530830730a30c31030b30d2661850a430e30ffff30931131231331531431631831731a31931bfff31c31d32331f32031e32232832132932432a32532b32d32c32732e32f33033133333426d18c0abfff33533633233b33733833a33933e34233d34134033cfff33f34434334534634734b38738838934938a38f38538639038c38439138b39238d34826e1950b434c39538efff39639739839339439939b39a39c39d39e34dfff39f3a03a23a13a53a43a33a63a73a83a93aa3ab3ac3ad3b03af3b13ae3b23b434a2711970b6fff27734e3b63b33b53b73b83b93ba3bb3bc3bd3be3c1fff2763583c03c23bf3c43c33c53c73c63c93ca3c83cc3cb3cf3ce3d03cd3d23d33d135026f18e0ad3d43d53d63d7fff3d83da3db3d93dd3dc3df3de3e23e93e03e3fff3e13e73e53e43e63e83ea3eb3ec3f23ee3f13ed3ef3f03f53f63f43f33f835127018f0ae3f93f7fff3fa3fd3fb3fc3fe4004034014064093ff402408404fff40c40b40540d40a40f41241040e41541641141441741841341e41a4204193572791980b741b41dfff41c41f42342142242542442642842742a429fff46546746b42b46946646d46c46846f46a47147347047247446e47747547b47642c35b2781990b8479fff48047847a47e47c47d48248347f481485487484fff48848648948c48b48d48e48a48f49149449049349249549949649749c49a49b42e35927a19b0ba42d49849dfff49e4a04a149f4a24a34a44a64a74a54aa4abfff42f4ac4a94a84ad4ae4af4b04b34b14b24b44b64b84b74ba4bb4b54bc4b943134f27d19c0bbfff4bd4be4c04bf4c24c14c54c34c44c84c74c64c94cafff4cb4cd4ce4cf4d04d24d34d14d84d74cc4d64d54dc4d44dd4db4d94de4df4e043035c27b19a0b9fff2384da4e14e24e64e74e34e44e54e94ea4eb4ed4ecfff4ee4ef4f04f24f34f12394f54f44f64f74f84fa4fc4fb4f94fd4ff5015024fe43a35e27c19d0bcfff50450050550350b50a50750650c50e50f511513510fff50d51951b54654751c54854954c54a55254b54d54e54f55055155455955c51243936827e1a60c5553fff55755555655855a55b55e56255d55f563565560fff56756156456856656956d56c56b57056e56a57257656f57157357757a57951d43b36027f19e0bdfff57457557b57f57c57857d57e58058358158258458a585fff58658758d58b58958e58858f59059258c59159559359659a59759859451f43835a28019f0be432fff59959e59b59c59f5a059d5a35a15a45a75a25a55a643d5a9fff5aa5a85ad5ab5af5ae5ac5b05b15b25b35b45b75b55b65b85bb5144333552741930b2fff5ba5b95bd5bc5be5bf5c15c25c45c05c35c75c55c6fff5c85ca5cb5cd5cc5ce5cf5d15d35d25d05d45d55d65da5d75d85d95dc5dd51a44035d2811a00bffff5db5e05e15df5e65de5e25e35e55e75e85e95ea5e45ecfff5eb5ed5ef5fa5ee5f15fc6296275f262c62a62f62862b62e6336305fb52043c3612821a10c062d631634fff63563263663a63763d63f63863b63963e64064163cfff64364564464264664764864b64964a64d64e64c64f6516505f05154343532721910b0fff65265543e65365865465765a65b65665e65f65d659fff43f65c66066366266166566866666766a66967066d66466b66f66c66e5f352144135f2851a40c3fff67167367267467667867a67767567d67968167b67efff67c67f68068268468368568668768868968b68d68a68c68f68e6906945fd5224423642831a20c1692696fff28769369a69169769869969569b69c69d69efff69f6a06a16a26a52466a46a36a66ab6ac6ad6af6ae6a76b06a86b16b35fe51e4433622881a70c65f65f8fff6b23526b46b86b56b66b76b96be6bd6c06bf6013665fffff6c16c26ba6c56c36c76c96c46c86c66ce6ca6d06cd71a6cc5f45164353542731920b1fff4445246d36cf6db6d26d16d46d66d56d77096dd70852bfff6dc43670b6de70d70c6df70f70a71071171771270e71471b7196e06035254453632891a80c7602605fff71371571d71872072371c71e72171f724722604fff60672772672a72972c72872d72e72b72f7327357307367387316e460952644736928a1a90c8fff6d936b73b6e27377336e173973c73a73d74273e74036afff6e573f74474174574674774974874a74b74e75074f74c74d7566ec60b52a44a36c28b1aa0c975175475375575775c75a75f758fff75975d75b75e8f7fff76076376276476676776876576b76a76976c76e7ea76f77576d7716ed61a52344b3772961b50d4fff6bb6ee77277377877977777477677a7eb77d77e780fff77b77c6d87816bc7837827847887867877857897ec78a78c7fc7906e660a5284483672861a50c452cfff78f79179379279479579e7977fa7ed8178197a1fff79f7a25177a37a07e97ee7f67ef7f08087f27f87fd7f17f98257bc6e360c5374563752941b30d27f378d7fbfff6a97fe7ff80180080580b80780e80980d80a6ea8027ad80c810fff80f81681881a81b81e8269ab9ba8ca82778b6aa5c94e8407326245164083fff44c6007a48118147a781c81d82081f9ca82982a9d8fff4496077a57a982b82382882c82d83883482e82f9ac9bb8d98367ae6f961853a4583782971b60d56ef7a8844843fff8378cc7bd8358398db8cd9c99e89ad6fbfff8457af84879684784a8cb8528f89d99cc9bd9af9e78da8467c26eb60d53044d36e28d1ac0cbfff8325f552d83b84b84984d8538548ce8d18dd9078f9539fff8565f783c85986585a84c8d08628fa8df8e28d39dc9068637b06f360e52944f36f28e1ad0ccfff83d52e7b283e85585785b83a861858866864871870fff5317be8738748758688608508428338248158067f79ae8dc8777a66fa6195384573762951b40d3fff7bf8cf8fb8699089156f09099169bea089bc9daa05fff6f28de7cb86a8728e090b8fc90a9ea9dd9cb9bf9b0a099188787c36fc61c53b4593792981b70d679afff7aa7c18678e886f8ea8e991a925924917943942798fff7c087d7ab91987993492691c90d8fe8eb8e38d49eb94787a7cc6f161052f44e36d28c1ab0ca61b88287efff8f28f187f8ef8ee8ed8ec8fd901944900fff60f88e89d87695194693392791e90f9028f38e48d5a0696f8817b36fe61d53c45b37a2991b80d745afff7c57b484186b92090c9109cea0a9db9e9a15a14fff45079c7c888393a958884a0c9499ee9df9d09c19b2a189768867c770061f53e45d37c29b1ba0d9fff89093693789293c9359fd9289ec9fa9f99f89f79f689e91f929fff88093894ca16a0b9529ed9de9cf9c09b19fb97088f7b56da5f95184373562751940b385185f7cdfff85c88c8878a48a38a28a18a089f8ad8ac7b8fff8a689588a87b86c85d84e83f8308218128037f4a1b92b8b37d26f56115334523712901af0cefff61479986e89393993ea2aa1aa19a27a17a25a24a23fff6127cf8888ae971955a1ca079fe9ef9e09cd9c29b3a2993d89479b6fd62254146037f29e1bd0dcfff7b694595392d94ba0da39a26a37a36a35a34a33a32fff91192f7b194d973a28a1da0e9ff9f09e19d19c39b4a3b9568b07d070462354246138029f1be0ddfff5086cb95c95b95a88596791b965964963962961960fff8916e797450995794893b92a91d90e8ff8f08e18d29fc9668b17ce6ff61e53d45c37b29a1b90d8fff7c97b97e57c47d17d37e17e07df7de7dd7dc7db7dafff7d47c67bb7ac79d78e77f7707617527437347257169d29698967e270162053f45e37d29c1bb0dafff6e88a598992e98792c98598498398298198097f97e7038affff97296b95494e93f9309219129038f48e58d6a2b9888ab7ca6e96085274463652841a30c2898897fff8a88a78aa8b48c28c18c08bf8be8bd8bc8bbfff8b28a989a88b87c86d85e84f8408318228138047f5a389758c47e370262154045f37e29d1bc0dbfff96c97897a979a2ca67a66a65a64a63a62a61a60a5ffff95998694a968a3aa2fa20a11a029f39e49d59c69b7a6b9778c37e67056245434623812a01bf0de89cfffa5c8997b7a59a58a57a56a55a54a53a52a51a508c6fffa6a7ba89ba3da2ea1fa10a019f29e39d49c59b6a5b97b8b77d66f76165354543732921b10d07e4fffa89a888c5a68a85a84a83a82a81a80a7fa7ea7dfff7d8a6ca5d8b5a3fa30a21a12a039f49e59d69c79b8a8698a8c77e77066255444633822a11c00dffff8b995d99896a99699599499399299199098f98e98d8c8fff98b97c96d95e94f9409319229139048f58e68d7a3e9998b87d76f66155344533722911b00cffff9a99a89a79a69a59a49a39a29a19a099f99e99d99cfff99a98c97d96e95f9509419329239149058f68e78d8a8a9aa8c97e87076265454643832a21c10e088da4ea4da4cfffa4aa49a48a47a46a45a44a43a42a41a87fffa69a5a889a3ca2da1ea0fa009f19e29d39c49b5a4b9978b67d56f461353245137028f1ae0cdfffa7ba7aa79a78a77a76a75a74a73a72a71a70a6fa6ea8bfffa6da5ea4fa40a31a22a13a049f59e69d79c89b9a7c99b8ba7d96f86175364553742931b20d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 15 15 68 P 2838 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2700

namespace Friedland.Binary.Ex2352
def P : Array Point := #[(3459,6312,12419),(3647,6891,664),(1061,15819,8377),(1991,6635,15045),(3211,13597,4970),(3965,7809,5867),(2390,14609,14879),(895,8269,2282),(1155,2290,12384),(389,10132,13098),(1027,16176,14906),(2182,16102,11554),(3319,9862,14782),(602,5082,1619),(2990,1209,14727),(3484,11207,5410),(1934,9172,1650),(1450,7114,5181),(2503,10493,14959),(838,15837,9053),(1954,7254,14178),(2136,4268,1021),(3298,15049,8990),(3752,231,1529),(2948,13765,6535),(2910,13515,12863),(2737,10245,19),(2507,8087,13567),(3554,5459,3997),(2992,5329,11529),(3566,1032,3131),(3757,9299,3633),(978,13163,15853),(584,13160,8897),(1835,1495,1319),(4069,5244,14338),(2081,16351,15284),(2005,1787,4939),(2258,4770,11577),(512,8970,5452),(3337,15111,8853),(833,15792,13098),(2471,8966,9628),(1179,7291,1502),(2443,13074,6307),(1299,9432,3967),(1190,3013,3103),(3365,3060,541),(2510,16078,10759),(1066,7808,1132),(368,11121,12413),(534,14366,2451),(3783,634,13803),(329,14716,11458),(3781,13589,8858),(2800,6411,13728),(2889,8595,4516),(2138,13298,3859),(3480,3526,14665),(2784,9664,13522),(3891,6872,9498),(1128,7383,8072)]
def ops : ℕ := 0xfff00100600300900500700200400800b00cfff00e00f00a01000d01301101201501701401801601a01901b01c01d02101f01e020023024fff02202602902502702802a02b02c02d02e02f031032fff03003303403603503803703903a03c03e04003b03d03f04204304404604504104804704cfff04a04904b04d04e04f050053051055052054057fff05805605905d05e05a05f06005b06305c06406606806106206506906706b06e06f06d06a070fff07b07107307207407507607707807907c07d07e07f07afff08008108208308408a0850860c50c40870c80c70c608e0cb0c90cc0d00cd0ca0ce08c0cf0d3fff0d20d10d40d60d70d50d80db0da0dc0d9fff0df0dd0de0e00e10e20e60e30e40e50ea0eb0e80ed0e70ee0f10ef0e90ec0f00f30f40f50900f2fff0f60f90fb0fa0ff1010f80f70fe0fd0fc102fff10310010410510610710910810b10a10e10d10f11011411311510c11111211611911a11808dfff11711b11d12112211f11c12012311e12612512b128fff12412712d12913112a12f12c12e13513313213813613413913713a13c13b13d13e13f091fff14214114014414514314714814914a14614b150fff15115218814e15415518a18c18918b18f18d19118e19019319219419919619519719a14c088fff19819d19e19c19b1a119f1a41a71a31a01a21a5fff1a91a61ab1a81ac1ad1af1ae1b11b51b21b91b01b41b31aa1b61b71ba1b81bc1bb1bf158094fff1bd1c01c11be1c31c21c41c71ca1cc1c81c51c61cf1c91ce1d0fff1d11cb1cd1d21d41d31d51d61d81da1dc1d71d91dd1de1db1df1e01e414d0891e11e2fff1eb1e31e51ed1e71e61ea1ec1ef1ee1f2fff1f11f31f91f01f61fa1f81f72011fb2041ff1fd1fc1fe20020320620920a20820720215308ffff20d20e20520c20b20f21021221821421121524cfff21624d24e24f25025225125425725525325825625a25d25925c25f25b26425e26121a156092260262268fff26526626326726a26926d26b26c26e26ffff27027327227127727427527927827627c27b27a27d27f27e280283282286281217157093fff21928428d28728528a28828b28928c28e29028ffff21b29129229629329529429729929a29829b29c2a329d2a02a229e29f2a12a62a422215e09a2a72a52a82aafff2a92ab2ac2af2ad2b02b12ae2b32b22b6fff2b42b72be2b92b52ba2bb2bc2bf2c22c32c02c42c12bd2c52c62c82c72ca21d1590952c92cbfff2cc2ce2d12cd2cf2d02d22d52d32d42d82db2d6fff2dd3102d93112da3152dc2e031331231431831b31631931c31e31731f2de22416009c31a31dfff32132332032232532432832732a329326fff32b32e32f32c33333532d33133033933433633733233833b33a33c33d33f33e2df22516109d342fff34134534334634a34c34434734834034934bfff34e34d35035135234f35535635735335435835935b35a36035d35c35e36135f2d721314f08b362366363fff36836936536436a36c36d36b36e370372fff36f36737437137337737537837b37637937a37d37f38037e3823813843862e622616209efff38738538838338938b38a38c39038d38e39238ffff39439539139339739639839939a39b39c39d3a23d43d539e3d63d73d83d93a12e721c15f09bfff1e83da3dc3e03dd3e13db3e23df3de3e33e43e5ffffff3e73e83e63e93ea1e93ec3eb3ee3ed3f03ef3f53f13f4fff3f83f23f63a02e82231650a1fff3f73f93fa3f33fb4003fe3ff4014023fc4033fdfff40440540a40740640840d40e40b40941040f40c4124134114144154164173aa2ed22a1660a2419fff41a41c41d41b41841f41e42042242142342afff42442642542842942e42742c43042b42f43542d4314324334374344364393ab2ea2291670a3fff43843a43b43c43d43f43e441443446442444445447fff44944b44c44d44a44844e44f45145245045445645345745545845a45b3af2eb22716309f3a4fff45945c45d46046446246746149b46346646e46539f46ffff49949846849d49a49c49e49f4a04a64a14a24a34a44a94a74693a32e422015c098fff4a54ac4a84b14aa4ab4ae4ad4af4b04b24b54b4fff4b74b34b84ba4b64bb4b94be4bc4bd4bf4c155e4c44c04c24ca4c64c54723ae2ec2281640a0fff4cb4c74c34c84cc4c94cd4d04cf4d14d54ce4d24d4fff4d64d74d84d34d94db4dc4dd4da4de4e14e04df4e24e34e44e54e64703a52ef22d1690a54e74e94eafff4eb4ef4ed4ee4e84f24ec4f34f54f44f14f04f7fff4f64fb4f84f94fe4ff4fc4fa5005025055014fd50350750646a3a62e221e15a096fff50850a3ac50950c50b50f50d51351251051150efff3ad51651c51551451751851a51951b52051e51d52151f5285295245254733b02e922e16a0a6fff52252352a52653356055f55c53255d563562568fff56156556656c56a56456b56d56956757256f57056e57357457157652b4743b22f022c1680a457857afff22b57557757b57f57957c57e57d580581fff5825865845835851f558758a58b58c58858958d58e59159058f59253a4713b12ee23116d0a9527530fff5932e159559459659a59759d59b5995985382f1535fff5a159c59e5a45a05a35a25a659f5a55a85a75a95af5ab52c46b3a72e321f15b097fff3b64755b05ae5ad5b15aa5b35b25b45ac5b55ba476fff5b73a85b65b85bb5bc5b95be5c25bd5bf5c05c15c45c95c35c55344783b82f423016c0a853753bfff5cb5ca5c65cf5d05cd5d15d35cc5d55ce52efff53d5d25d45d65dc5da5db5de5e05d75dd5e15df5e45e25e35e95394793b32f523216e0aafff5e62f25e85e55ea5ec5eb5ed5ee5f05ef5f25f12f6fff5f45f65f75f85fc5fa62162362063c5fd6266245fb6226285f953c47a3ba2f92351710ad62562762e62a62f62b629630631fff63263563362cfff63663463763863963f63a63d64163e64064264364464564664a60454f47c3c730323f17b0b7fff5d85ff64764864b64e65664d65064c6516586e4fff64f6525f36545d965565965365a65c65e65b65f66065d6616686005414773b42f723316f0ab48bfff66266666466366766966d66c66a66b6707a8fff66f67146c66e6746726766756796776786f26e667a67b6e568060554047e3b52f82341700ac67c67d67efff5c767f6846836866826876f46886f56895fe68b69168a68dfff68569068e70f7016f36eb6927aa70068c5c850444037c2b81f413006cfff3bc53669369469e6956a16a26f669f6e787b6e9fff3b953e6976a06e86a56ed6a36ea6ec6f96f76a46f070270e6ac60654248c3bb30424017c0b86086a66fa6f8fff6fb6fe6ba70370470970570686c614fff7106ad70769670871270c72a7c487a87d86e89671c7116bb6075434833bd2fb2371730affff71452d48071671a71571372b71e72d7c67a97c547ffff71f52f71d72271772072e7ac72c7c772f7308897d67336ae60c54447d3bf2fc2381740b0fff7234816a872572473873b72175873173273c74cfff4846bc74773975474673a73672971b70d6ff6f186f7e07406a761254e48a3c630223e17a0b6fff6bd73f74973d7ab74a60974d7d28b587c7d4888fff60b7ae6b075a7b87c87e17e37e289888c87e86d8b47fe7626c061355148d3c830524117d0b969afff6a96bf7457487537e673e7e47ee80c7d37ef698fff6c274e6aa74b7567577d57e87d87ca7ad7b089780b7556be60a5464823be2fa2361720ae55075b75dfff7bf7be7607bc7bb7ba7b98367b77b6fff54576176475980a80d7fc7f07ea7da7cc7c07b28b38187636b161555248e3ca30624217e0ba3c9fff6c56b272874f7ce7c97cd87088a8b68c18c0fff3c069c6c976680281e7688b881089c88e8808728c283a7806c46185544903cc3082441800bcfff7707e57fd7718047ff8aa7f28a88a78a68a58a475c7b17f1fff7657db8138998b77e989a88d87f8718a98007736b35f553146d3a92e522115d0997377446c8fff74176e76978478378278178e77f77e6b6fff78677676c75e75074273472671870a6fc6ee8c67f47926ce60e5474863c22fe23a1760b2fff54a6997527748018068d48c58c48c38d08cf8cefff5486cb76a78c83481b8c78b28ab89d88b8818738d180577569b6165574933cf30b2471830bffff6b480e8197f68128b98e28d38e08df8de8dd8dcfff7dc7f86af8148358d28c88ba8ac89e88f8828748e481a78d6cc61c5584943d030c2481840c0fff45e5e782282182076782c7d782a829828827826fff77260183845f81c80f8037f37e77d97cb7bd7af89b82b7906ca61755348f3cb30724317f0bbfff6c66b76e06c16cd6cf6dc6db6da6d96d86d76d6fff6d06c36b96ab69d68f68167366565764963b62d89082e7776dd6195554913cd3092451810bdfff60278584c7f784a7f584884784684584484384261b78ffff83783081d8158077f97eb7dd7cf7c17b38d584b78b6c760353f47b3b72f322f16b0a7779778fff78878778a7937a079f79e79d79c79b79afff79178977b76d75f75174373572771970b6fd6ef8e18397a26de61a5564923ce30a2461820befff83183c83e83d8d690d90c90b90a909908907906fff81f84981182d8e38d98cb8bd8af8a189388587791183b7a16e161d5594953d130d2491850c177dfff90377a6b59008ff8fe8fd8fc8fb8fa8f98f87a4fff9106b877c8e68d88ca8bc8ae8a089288487690283f7966d261054c4883c430023c1780b46dffff92d92c7a390e929928927926925924923922fff6d49129047948e88da8cc8be8b08a289488687892a84d7a56e261e55a4963d230e24a1860c2fff79882385a82f8588578568558548538528518507a6fff84e8408328248168087fa7ec7de7d07c27b48e785b7976d360f54b4873c32ff23b1770b3fff86a86986886786686586486386286186085f85efff85c84f8418338258178097fb7ed7df7d17c37b592e86b7a76e361f55b4973d330f24b1870c376f8f68f58f4fff8f28f18f08ef8ee8ed8ec8eb8ea92bfff90f90176b8e58d78c98bb8ad89f8918838758f38597956d160d5494853c12fd2391750b1fff92091f91e91d91c91b91a91991891791691591492ffff9139058f78e98db8cd8bf8b18a389588787992185d7996d561154d4893c530123d1790b5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 14 14 62 P 2478 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2352

namespace Friedland.Binary.Ex1210
def P : Array Point := #[(865,789,1553),(912,862,83),(266,1978,1048),(498,830,1881),(803,1700,622),(992,977,734),(598,1827,1860),(224,1034,286),(289,287,1548),(98,1267,1638),(257,2022,1864),(546,2013,1445),(830,1233,1848),(151,636,203),(748,152,1841),(871,1401,677),(484,1147,207),(363,890,648),(626,1312,1870),(210,1980,1132),(489,907,1773),(534,534,128),(825,1882,1124),(938,29,192),(737,1721,817),(728,1690,1608),(685,1281,3),(627,1011,1696),(889,683,500),(748,667,1442),(892,129,392),(940,1163,455),(245,1646,1982),(146,1645,1113),(459,187,165),(1018,656,1793),(521,2044,1911),(502,224,618),(565,597,1448),(128,1122,682),(835,1889,1107)]
def ops : ℕ := 0xfff001fff002fff00400300600500700900800a00c00dfff00e00f00b010012011016014015fff01301801701901a01b01c01d01f02002102302202401e02502702602802bfff02902c02e02f03002a03103203702d034fff03503c03803a03b03903603d03e03f041040042047043045044049048046fff04a04b04c04e05107905004d07b04f07d07afff07f07e07c08208108308a08508408708608b08008808908c052fff08e08f09008d095091092093094096fff09709809909a09e0a109c09b09d09f0a00a20a30a40a80a50a70a60a9058fff0aa0af0b00ad0b10b20ab0ae0b30b80b4fff0b50b90b60bb0b70bc0ba0bd0c00be0c30c10c20bf0c50c40c70c80560c90cb0cafff0d10c60d30cf0d50f30f50f60f40f2fff0f70f90f80fb0fa0fc0fd0fe0ff1011031001021051070cc053fff10410610a10910b10810d10f10c110fff11111311411511210e11611b11711811e11911a12011d11c1221210d405bfff11f12312712412f12812912a12c12bfff12e13112d13213513013413713313613913813a13b13c14a13e13d0d205914213ffff14414016c14c16e16b16f173fff16d17017a17117212617417717617817517917c17b17d18018114e0d705c17e17ffff18314318218518618418718b18a14b18efff18918818c19218d18f19019119319419919519619a1410ce055ffffff19d19719819c1a01a119f19b1a21a4fff1a3fff1a51a61a91a71ab1a81aa1ac1af1ad1ae1b01b21b314d0d905e1b81b1fff1b41ba1b51bd1bc1b91be1c31e4fff1c01c41c61ea1e51e81e61c51e91e71eb1ed1ee25e1ef1c714f0d605afff1ec05d1f01f31f21f11f41f61f81f9060fff1f71fa1f51fb1fc1fe1ff2001fd2052032022082012041bb1450cd05420b20620720920a20d20e21120cfff20ffff21021221321421621821521921a21d21c21b21e22321f2201c91500da061fff22222522122a22422f226228229227fff1c822c22d22e22b23123023323423523223623823f24023c1cb1520dc0631ccfff23d25d25f260241262261264265fff2632661bf26926826726b26a26c26d26f27027327126e2421d91530e706e277274272fff27527f27627a27b2782e227d28127e27c279282fff28328435b2872802e12892f728521719e1250ac033fff14814623a28628828a28b28d28e291fff14723e28c29328f29029429229929529629829c29729b2431ca1510d805f29a29e2e5fff29d29f2e62e42e335d35a2a0fff2a12a32a22a52a62a42a82e72aa2d635c3712ec2ac2481cf1560dd064fff2ab2371c12af2ae2b52ad2b82ba2b61cefff2b92392a72bb2c02da2d83d42cb2d92dd2de2e92b72441d31550e1068fff2b22b32d72db2b02dc3522df2e82f0fff2b12f22ed2ea2ee2ef2f12f335e2fb2f42fa34f3032c12451d11580df066fff2f82f92f53022fc3052c33062ff354fff2bc30b3042fd3083503073643d530e44130a35f30d2c52531da1600e806f310fff30f31131a37031831b3733df374312fff32f32331932e31c3e03303d33513583e93723332c22471d01570de065252360363fff320353366368309369365fff24936736b3553863f63ea3de3d837b37a3d93913252c424a1d21590e0067161fff3312fe36e36f3da3e33d644d44cfff15a31631431e31d36a30032137c37d44e3ee3753262cc2541db1620e9070fff37e37f38033638838138f3ca3c84583873eb3c9fff38938a3f440045744f4424633f53943272b423b1c21490d005735937933afff37638b3953aa3a93a83a732afff39239a39838d38237736c3613564623cd3ac3352c724b1d515c0e306afff24e31338439d3ec3f046546446e46dfff24c31f3963b24153fa46645a45044346f3ef39e3152cd2581df1660ed074fff3283e13ff3e43f945b47b459479478fff3e53cf3243fb41647046745c45144547d4013b333b2d22591e01670ee075fff1b62a940640540439339f40c40b40afff39c2bd4181b74023f73ed3e23d73cb44440d3b53392ce2551dc1630ea071fff33732b34b33233c33d347346345344fff33e33432d32231730c3012f62eb2e044640f3a03482cf2561dd1640eb072fff2be3ab4273ce4253cc4234224214202d1390fff38541138c3fc3f13e63db3d04714263b13382bf2461cd1540db0623a23a1fff3ae3ad3b03b63c03bf3be3bdfff3b43af3a439938e38337836d36235747a4173c23492d02571de1650ec073fff41241a41c41b47249d49c49b49a499fff4034243f840e47c47546a45f4544494a14193c134c2d325a1e11680ef0763a6fff4963a332949349249149048f48e3c4fff4a032c3a547f47446945e45344849541d3b93402c92501d715e0e506c34afff4b74b63c349e4b34b24b14b04affff3424a24973b748147646b46045544a4b44283c534d2d425b1e21690f0077fff3bb40743241043042f42e42d42c42b3c6fff42941e4134083fd3f23e73dc3d14804333ba3412c824f1d615d0e406bfff43f43e43d43c43b43a439438437436fff43442a41f4144093fe3f33e83dd3d24b84403c734e2d525c1e316a0f107839b48c48b48afff4884874864854844834b5fff49f49439747e47346845d4524474894313b833f2c624d1d415b0e2069fff4ad4ac4ab4aa4a94a84a74a64a54a44b9fff4a349848d48247746c46145644b4ae4353bc3432ca2511d815f0e606d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 11 11 41 P 1295 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1210

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness3468 : BoundedSquare 12 17 :=
  LiftTwo.bounded 12 17 Ex3468.P 3626 Ex3468.ops (by decide) (by decide) Ex3468.check

theorem witness3328 : BoundedSquare 13 16 :=
  LiftTwo.bounded 13 16 Ex3328.P 3483 Ex3328.ops (by decide) (by decide) Ex3328.check

theorem witness2916 : BoundedSquare 9 18 :=
  LiftTwo.bounded 9 18 Ex2916.P 3058 Ex2916.ops (by decide) (by decide) Ex2916.check

theorem witness2700 : BoundedSquare 12 15 :=
  LiftTwo.bounded 12 15 Ex2700.P 2838 Ex2700.ops (by decide) (by decide) Ex2700.check

theorem witness2352 : BoundedSquare 12 14 :=
  LiftTwo.bounded 12 14 Ex2352.P 2478 Ex2352.ops (by decide) (by decide) Ex2352.check

theorem witness1210 : BoundedSquare 10 11 :=
  LiftTwo.bounded 10 11 Ex1210.P 1295 Ex1210.ops (by decide) (by decide) Ex1210.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3468
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3328
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2916
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2700
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2352
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1210
