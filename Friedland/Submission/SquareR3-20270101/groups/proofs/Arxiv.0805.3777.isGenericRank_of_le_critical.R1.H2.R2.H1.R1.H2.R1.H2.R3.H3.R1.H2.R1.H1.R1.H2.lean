import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1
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

namespace Friedland.Binary.Ex1584
def P : Array Point := #[(1171,134,1757),(989,2368,61),(423,1895,3332),(1007,3374,1137),(1339,3321,657),(71,2133,2008),(672,312,1024),(1951,3903,3054),(2041,1480,183),(861,3524,569),(1236,1455,1564),(863,1162,3387),(1383,1075,1872),(358,2810,1242),(1356,1486,545),(936,3146,3523),(2012,981,3971),(901,2513,1537),(91,2388,17),(483,549,799),(1928,3726,1241),(1099,1500,3163),(1840,984,1288),(1366,2249,1846),(893,1926,267),(1338,2395,1330),(1729,2056,641),(1725,919,3973),(846,977,152),(66,2035,1234),(1676,2485,2695),(148,2186,3786),(1752,332,614),(788,2324,3874),(767,3740,2463),(307,463,3948),(1589,3167,396),(905,682,4023),(1654,783,3882),(715,1775,3976),(849,1826,1006),(1395,1126,588),(1265,2138,731),(1772,490,1094),(934,1240,676),(1353,2658,3863),(1682,714,3185),(361,1967,3166)]
def ops : ℕ := 0x100200500300800600400700900b00afff00e00c00f01000d01301101201601401701b01c01501801d01901a01f021022fff02001e02402802302502602a02702902b02c02dfff03002f02e03103203603303703403503803b03c03904003a03d03e04203ffff04104504304404604704804c04904a050fff04b04e04d05704f05105305505205405605905b05805a05c05f09009205d060061095091fff09309a09709409909809609b09c09efff0a009d0a20a10a509f0a40a30a70a80a60aa0ac0ae0ad0ab0b00a90b20b10630b3fff0af0b40b50b60b80ba0b70bb0b90bd0bf0bc0befff0c30c00c60c10c20c70c40c50c90c80cc0d00ca0cb0cd0ce0cf0d40620d30d1fff0d60d70d20d50d90db0da0d80dcfff0df0dd0de0e00e50e10e40e20e30e90e70e80eb0e60ec0ed0ef0ea0f00f10f20650f50f3fff120123122121124126128125127129fff12c12d12b12f13412e13012a13213113313513613713813913c13b13a0f606613f13efff13d14014314214514414114714614afff14814b14914d15214f15014c14e15415315515715115a15c15815b15d0fc06cfff15915616315f15e162160161164165166168fff16a16716916b16e16f17016c16d17517117217617c17317a17417d1770ff064fff17818317917b17f1801841811861b21821851b0fff18c1b41b11b61b51b31bb1b71b81b91ba1bc1bd1be1c11c21bf1870f7067fff1c41c51c01c61c31c81c71ca1c91cc1cd1cb1d0fff1d11d51cf1d21ce1d61d71d31da1d91d81db1dc1de1df1dd1e318f1000701d41e01e2fff1e41e71e11e51e61e81f01f3fff1e91ed1ea1eb1ef1ec1ee1f11f41f21f61f51f91f81fb1fd1f71fa1ff188101068fff1fc2012022002032042051fe20820720620920d210fff20a20b20c20f21421221121721521621f22021321c24521b18b0f406bfff240218241242246247248244243221249fff25124b24a24c25024d24e25424f25325625825725525225925b25a228191108071fff25d26225c25f26125e263267260264265fff26626826c26927226e26a26f26d26b27027127427327527927627a21d18d0fd06d277278fff27b27f27c28527d27e286282284283280289fff28728828128a28b28e28d29328f28c2922902912972942191890f8069fff29629529829c29b29a2992a029f2a129dfff2d12a32a22d32a52d52d02d22d62d82d92d72d42da2df2dc2db2a62221900fb06ffff2e02de2dd2e22e52e12e32e72e42e82e6fff2ed2e92ea2ec2ef2eb2ee2f12f02f22f32f42f92f52f62fb2f72af2361981020862f8fff1922fe2fa2fc2fd2a82ff3023003011a6fff3082ac30330430630530b30730e30930a30c30d31030f3152b82291991090722b03162b2311fff31231431831931331731b2ad2b1fff31a31f32032231c31e32632132332731d3243283253292b3223193103073fff32b32d32a32c33132f33233533033c3f0333360fff3563613653663633623673f136936c36836b36e36d33e2ae21e18e0fe06e37136ffff37337237437a37737837937b408fff37d38338037e3853843f23814093fc3f338c3f44814023903372c42341a4114084386fff07938738b38a3893f539239c484480fff07839139339d37f3973f63cc39f39e3f83f73f93fd3ff38d3342ba22a19a0f907a3403fa33ffff3ce3fb3fe40140440340042c354fff33640540640740c40f40a40b40d41140e41241042e3d13412b922e19e10e07e414fff2c641637533b41541741848e48d48cfff2be41334a41b42241c41a4a74823a948342042448f42f3a33572c72371a711608741ffff42742641d42142542342842a42943242b430fff43339642d43443141e43543743643943843a43c3d23422b4224194104074fff43f43b43d43e44444545044644745145e452fff45348544c44049b45c4a44585ac4b04985244b345f3a133d2bc22c19c10a07c2abfff4484903b44544945a04604923a85dcfff3aa3a42a74494634554b149949a5ad49c5a146149d45d3cd3442b62261961060763b6442fff4884624864914a64a94b24a54be4763b5fff49e4bc4b54bd4b84ac4a04954895c44c44d54643cf3452b522519510507539b2a93993983a23a5395fff3ab3ad3c13aefff3a73d02a43b73ac3a039438837c3703645af4a84bf46b3af3462bb22b19b10b07b348fff3b14c84434413b94654d74874d4510fff34b4933bf3b84664c054044a52851c5125a35304ec4783c03582c82381a8118088fff3c34565483434b44b65a45b051e5c55c738f34cfff5134a14b75d04c53c251f5b15a55d44cb4e34673c43472b7227197107077fff3c645951845749f3b051454f54e511558fff3b357e3cb45b4d654c54146852951d5175dd5594e247a3d835a2ca23a1aa11a08a520338fff4b93c74c15bd5bc5bb5235b95b83c8fff4aa3394c24c95c85d25c64c35ae5a25ba52a4ca46a3da34e2c12311a110c081474fff4ad4d04cf4ce4cd4cc4ef4d84d9504fff46c4f04e04db4d24c64ba4ab4a249648a5c957c5054753d53552c52351a5115085550fff3bd4e44f254d5d15e05d35de5e16003bafff5844e84dc5535e45d85cc5c05b45a85df5604f44703d43502c02301a0110080fff46e11153c5064ae419538537536535534117fff57d4e144f55b55754347752b52751b60153f4ed4693d93492bd22d19d10d07d54bfff4d15f03dd53b5d55ec5eb5ea5e95e8508fff5806023bb55a5e25d65ca5be5b25a65ee5424ee4723de3512c22321a211208253344bfff56c52f4da46d52c567566565564fff4715834e744d55c55454453d53152551960456850b47b3dc35b2cb23b1ab11b08b3d74e9549608fff61e5ed61c60361a6196183d3fff55f6075475ef5e35d75cb5bf5b35a761f56b4f346f3df34f2bf22f19f10f07ffff4f557f61461361261161060f60e60d60cfff61b56360b56f5f35e75db5cf5c35b75ab61758550747f3db35f2cf23f1af11f08f57bfff5555615774e64e557457357257157050a4f6582fff56a55e55254653a52e5225166065764ea45a3c933a2aa21a18a0fa06a3effff3e13e03eb3ea3c53e83e73e63e53e4fff3e23d63ca3bc3b23a639a38e38237636a62057850c47c3ec35c2cc23c1ac11c08c62f4f1fff62c62b62a605628627626625624fff6216156094dd5f15e55d95cd5c15b55a961d57950d47d3ed35d2cd23d1ad11d08d587fff59159058f58e34d58c58b58a589588fff35258657a56d56255654a53e53252651a62d59250e47e3ee35e2ce23e1ae11e08efff5025015004ff4fe4fd4fc4fb4fa4f94f850ffff4f74eb4df4d34c74bb4af4a349748b6235935034733e33532c32331a311308359f59e59d59c59b59afff598597596595594fff58d58157556955d55154553952d5215156295995094793e93592c92391a91190895fffff5fd5fc5fb5fa5f95f85f75f65f55f462e62261660afff5f25e65da5ce5c25b65aa5fe56e4de44e3be32e29e20e17e0ee05e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 12 12 48 P 1679 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1584
namespace Friedland.Binary.Ex1728
def P : Array Point := #[(3459,1578,3105),(3647,1723,166),(1061,3955,2095),(1991,1659,3762),(3211,3400,1243),(3965,1953,1467),(2390,3653,3720),(895,2068,571),(1155,573,3096),(389,2533,3275),(1027,4044,3727),(2182,4026,2889),(3319,2466,3696),(602,1271,405),(2990,303,3682),(3484,2802,1353),(1934,2293,413),(1450,1779,1296),(2503,2624,3740),(838,3960,2264),(1954,1814,3545),(2136,1067,256),(3298,3763,2248),(3752,58,383),(2948,3442,1634),(2910,3379,3216),(2737,2562,5),(2507,2022,3392),(3554,1365,1000),(2992,1333,2883),(3566,258,783),(3757,2325,909),(978,3291,3964),(584,3290,2225),(1835,374,330),(4069,1311,3585),(2081,4088,3821),(2005,447,1235),(2258,1193,2895),(512,2243,1363),(3337,3778,2214),(833,3948,3275),(2471,2242,2407),(1179,1823,376),(2443,3269,1577),(1299,2358,992),(1190,754,776),(3365,765,136),(2510,4020,2690),(1066,1952,283),(368,2781,3104)]
def ops : ℕ := 0x1ffffff00200300000400700bfff00600800c00e00500900a00d01101001200f01501601301801401c01e01701b01f01901d01a022fff02002302502702102602402802afff02902b02f02c02d03003102e03303203403503703603803c03903b03a04003f046fff03e04103d04204704504904304804a04bfff04e04f04c04d05005205105405505305805605705905b05e05c05d05a06209209005f091094095096fff09309709a09b09d09c0980990a1fff09f09e0a20a00a40a30a50a60a90a70a80aa0ac0ad0af0ab0ae0b00b20b10610b80b6fff0b90b50b30b70bd0bf0ba0b40be0bc0c3fff0bb0c00c10c20c40c70c50c80cc0ca0cd0cb0c90d20c60d10ce0cf0d00d90630d30d5fff0d60df0d70da0db0d80dc0dd0e0fff0e30de0e40e10e20e60e50e70e80e90eb0ec0ed0ef0f10ee0ea0f31210f21200f0060122fff12512412312712b12612c12912812efff12d12a13012f13113413313513613813713913213b13a13c13f13e14013d1410f7067144142145fff14314614714a14e14b14914c152fff14815414d15014f15115715315515615815d15f15915c15e1601661621610f5065fff16716916816316c16b16a16d16e16f173fff17117417517217617017817b17718117917a17c17d17e17f1821871831801840f4064fff15a1b01b11b21b31b41b51b81b61b91b7ffffff1ba1bb1bc1bd1be15b1c01c31bf1c41c61c21c5fff1c11c71cb1c81ca1860f6066fff1c91cc1cd1ce1d21cf1d11d01d31d71d4fff1d51d61d81da1d91de1db1dc1df1dd1e41e01e21e11e61e31e51e71e81eb1850fc06c1e9fff1ed1ea1ee1f11ec1ef1f21f51f31f6fff1f01f91f71fa1fb1f82001fe1fc1fd1ff20920320220120420520720821118f0ff06ffff20620b20c20e20d20f20a24121c243210213fff24421421524024224824624724524924c24a24b24d25224e24f251220190100070256fff25325925425525025825725a25d25b25c25e25ffff26026426126226326726526826d26626f26926b26a26e27021a18a0fa06afff26c27127227427b27527827327627a277fff28227c27d27e28527f27928128328c28028a28828628728b28928d29221218c0fd06dfff28e29628f29329029729429829129929529cfff29a29b29f29d29e2a72a02a22a12a32d02d22d12d32d52d42d62af2161911010712d72d82dbfff2da2dd2df2d92de2e12e02e32e42e22dcfff2e82e52e62e92eb2e72ea2ed2ef2ee2f12ec2f02f22f42a42181880f8068fff2f72f52a52f32f62fa2f82fb2fc2f92fdfff2a62ff3022fe30030130430530330830b30630a30930c30f30730d2b021d18d102072fff30e31031231131331a31531631731831bfff31c31e31d31932132332031f32232432532632732c32a32832b3292ac21e18e0fe06e32d330fff19233f33233433133336636333cfff33633536136036216536836536c36736936a36d36437036e36f33d2ad21f193103073371373fff36b21737237437637537937837a37d221377fff37c37f37b37e3803813833853863843873823883893382a82191890f9069fff2ae33938b38d38c38f38a39038e391392340fff3932a939439539639939c39a3973983a139b39d39e3a039f3412aa2231951050753a53a9fff3a23a33ad3a63a73a83ab3ac3b03aafff3b13ae3b23af3b33b43b63b83b53ba3b93b73bc3bb3be3bd33e2b2225196106076fff3c12223bf3c33c03c43c23c53ca3c83c6226fff3cc3ce3f03d03d13f33f13f63f23f53f83f43f73f93fc3cd3452b32281981080783fa3fd3fb4023fe4004014033fffff404405fff40940640b40740840c40a40d40e41340f4104114124144163d43422b1224194104074fff41741541c41b41941a41e41841d41f420fff42542142342442242642742942a42842b42d42c43042f4313d53462b6229199109079343fff42e43243643843543943743c43b43dfff43a43e33a44144043f44544344444244744644c44a4814483d23542b52341a411408444944e450fff43344b45145248244d491453454456455457458459fff45a45c45e46045d46148045f4624343a43142841f41640d4044fff2b93cf48348448548648748848d489490fff2b43d348c48a48f49248e49349549449849949b49a49c4753e43552c52351a511508546849649dfff49e49f4a14a24a04a44a64a5474fff4a74a94ad4ab4a84aa4ae4b14ac4b44b04b54b24b34633d63442ba22a19a10a07afff4b63c73374b74bd5114b94ba4d55294b8348fff4c03c94bc4be4bf4c24c15104c45144c34c85124cb46a3d834a2b822e19e10e07efff4c93494ca4c54d751551d4c652152a4cdfff34e4da4d44db52c4d651351c51e52051651f52d5344d94693d934c2bc22c19c10c07cfff4d84ed4e051a52651b46c52752253652efff46452b4cc5174f054052354154d6315a46305385284ec46e3e83582c42381a81180884d0fff4dd4dc5375435355bb5a35395b95424cefff4ef53e4de52f53a5455c45335445a05585c554c4e246b3da34b2bb22b19b10b07b3e554b546fff53b54e5595b05af55d5a15acfff3db55154f55755b5df5a75c75bc55c5a66545b25624e346d3dc34d2bd22d19d10d07d2c8fff4f24e453255055255e5a263263d63cfff2be4d24ee5535b45c655f6565a863f6336575e055a4f44773e73572c72371a7117087fff5645d15d05655d65d35be64b64a64964857c5ad5b8fff5665b35c86606555dc6405d464c6005704e545b3cb33b2ab21b18b0fb06b53f54a4f5fff54756356958057f57e57d5884e8fff56857256c56055454853c5305245186625ca5824f84703dd3502c02301a0110080fff3e04cf5565735d25d866466366e66166cfff3de4fc56a58c6045ec66565864d6416346705d75744d14783eb35b2cb23b1ab11b08bfff4e65dd5e85cb5e265967c66d67a679678fff5cc5c04e15e45e366f66665a64e64263567e5eb56e4fb47c3ec35c2cc23c1ac11c08cfff32e44f5f05ef5ee5675f85f75ae5f55f4fff57146560232f5ea5de5d55c95ba5b15a563e5f658a4f94763e63562c62361a6116086fff4f64e950c4f14fa4fd508507506505504fff4fe4f34eb4df4d34c74bb4af4a349748b6365fa5755094793e93592c92391a9119089fff4665816145bf6125bd61060f60e60d60c47b589fff6015fc5e95e55d95cd5c15b55a96716135874f74673d73472b7227197107077577576fff58458358658d598597596595594fff58b58557956d56155554953d53152551967b60359a50a47a3ea35a2ca23a1aa11a08afff5fd6066086076726a16a069f69e69d69cfff5ed6115e15f967d67566965d6516456396a560559950d47d3ed35d2cd23d1ad11d08d57bfff6995784e769669569469369269169059cfff6a44ea57a68067466865c6506446386986095905004723e23522c22321a211208250bfff6bd6bc59b6a26b96b86b76b66b56b4fff5026a669a58e68267666a65e65264663a6ba61559d50e47e3ee35e2ce23e1ae11e08efff5925f16205fb61e61d61c61b61a61961859efff61660a5fe5f25e65da5ce5c25b65aa6816215915014713e13512c12311a1111081fff62e62d62c62b62a629628627626625624fff62261760b5ff5f35e75db5cf5c35b75ab6be62f59f50f47f3ef35f2cf23f1af11f08f56f68e68d68cfff68a6896886876866856846bbfff6a369756b67f67366765b64f64363768b61f58f4ff46f3df34f2bf22f19f10f07ffff6b26b16b06af6ae6ad6ac6ab6aa6a96a86bffff6a769b68f68367766b65f65364763b6b36235935034733e33532c32331a3113083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 12 12 51 P 1833 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1728

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness1728 : BoundedSquare 12 12 :=
  LiftTwo.bounded 12 12 Ex1728.P 1833 Ex1728.ops (by decide) (by decide) Ex1728.check












theorem witness1584 : BoundedSquare 11 12 :=
  LiftTwo.bounded 11 12 Ex1584.P 1679 Ex1584.ops (by decide) (by decide) Ex1584.check


end ResearchVerification.Friedland.SquareH2.Smaller

open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1584
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1728
