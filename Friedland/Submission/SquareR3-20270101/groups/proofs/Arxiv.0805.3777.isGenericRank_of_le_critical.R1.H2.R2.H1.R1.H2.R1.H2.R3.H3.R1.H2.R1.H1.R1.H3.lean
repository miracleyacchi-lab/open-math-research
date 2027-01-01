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

namespace Friedland.Binary.Ex1800
def P : Array Point := #[(141,2495,11333),(154,27685,19849),(74,2843,16723),(238,11267,12876),(107,612,31912),(9,3400,27769),(114,21372,7367),(206,11455,2803),(128,10791,30064),(156,17770,13751),(215,23936,6533),(115,32018,5585),(57,14219,25695),(105,22095,25976),(176,18436,17155),(51,17814,22081),(109,9778,9119),(132,24592,7205),(210,13460,31413),(202,15483,16899),(37,24653,10063),(194,9808,19238),(182,21141,15447),(102,26902,20250),(218,25469,29337),(26,23956,30725),(228,12034,28098),(36,8654,4916),(177,11164,26279),(18,18092,13038),(42,13602,20486),(168,13960,15290),(73,30648,20234),(169,5102,10520),(191,28669,27671),(179,31894,31698),(163,24063,23948),(248,22097,6725),(172,9122,499),(249,24742,717),(103,30270,13578),(234,17975,4454),(112,4941,9510),(235,311,31448),(224,28497,1584),(186,1294,24897),(166,10088,3950),(2,30833,20575),(133,28909,1918),(243,1264,16870)]
def ops : ℕ := 0x100400200300700500600800b00900a00c00f00e013010011fff01201501901601400d01f01701a01802001e01b01c01d02102202302602502402afff02802702902b02d02c03002f02e031fff03503203303403803603903a03e03b03704003c03d03f043042041045049044046fff04704a04b04804d04c04e05205004f051054053058fff05c05505705a05f05b05e05606106006205d06406305906606506a06806c06706b06d06906efff07407207306f07107907507007607707d07efff07807a07b07f07c08008208308108808508908708b08c08d08a09008e08f092fff09609109309409909809e09a09d0970a509c09f09b0a10a70a60aefff0a00a80e70a30e10e30e40e20e50e60ea0e80e90ec0ed0eb0ee0a20ef0f20f00f3fff0f40f10f90f50f60f70f80fd0fa0fcfff0fb0fe1010ff10010210410310510610710810a11010d10910c10e11310b1120a4fff10f08411411111611511711811911a11b11c12011d0aa11f11e121122126fff12712312412512812912a12d12b12f12c13612e131130086132fff13413813913313513713d13f13a14313b13c14213e145fff14414614014714114c14814914a14d14b14e15014f1511551521531560ab15715afff15415815915b15e15c15d16015f163165161fff16916616716216416a17116816b16d16f16c17216e17b17017317517717917d0af0b4fff17c17817e17f18017a181183182188186184185fff1870b118b18918a18c18f18d1961901c21c41951c71971c61c31c51c81ce1990a91c91cb0b71d01cafff1cd1cc1d21d41cf1d11d31d51d7fff0b51d81d91d61da1dc1db1e11de1df1dd1e01e31e71e21e51e41e81e61e91980b61eb1ed1ea1ee1f21f7fff1ef1ec1f01f41f61f31f51f11f8fff1fa1f91fb1fe1fd1ff2031fc20220020520120920720420620820a20c1a50b820b20dfff21020f20e211213218212214215216217219fff21b21e21a21c21f21d22022322222522122822422722922622a22b22c22d1920b9fff22e22f23023123223423323723523623923a23e238fff23b23d23c24124224024423f24524624324924724824a24c24d24e24b24f19a0bbfff19b19c25025125325225425925a25825525b25f25cfff19d19e26025e26125d26226326926426526626726e26a26826b26c2a326d19f0bafff2a42702712a62722a82a52a72a92ab2ad2af2aa2b3fff2ac2b02b22ae2b42b72b92b52b62bb2bd2b82bc2ba2be2bf2c12c22c52731a10be2c3fff0ac2c72c42c82c62c92ca2cc2cd2d02cb2d22d12d30bcfff2ce2d42d62d72d52d82d92dd2db2da2e02df2e12dc2e32e72e22761a20bdfff2ea2e41a62e82e62e52eb2ee2e92ec2f12ef2f02f2fff2f32f51912f42f62f72f92fb2f82fa2fe2fd2ff3033013043023083062791a00bf305fff30030730a30c30930d30e30f317310312313316311fff31831531931431b32031d31e31c31f32132332632532232e3243272771a90c0fff32a32832b32c32f33133332d33933433533a33c38433efff33b33d38738638538838938a38b39438d47639038e38f38c3933572781a30c233ffff39639839539739b39e39a39d39939c3a239f3a3fff3a43583a53a63a83a93aa3ac3ab3a73ad3af3a03913ae3b23b63b535927b1b30d2fff0b027a3b33b13b43b73b83be3bb3b93ba3bd3bc3c40c1fff27d3c03c13c23c53c33d03c63c73c83ca3d13cf3d23d33d43d535a27c1a80c33d60c4fff3d83da3d73d93db3de3dc3e03e13df3e23e60c7fff3e73e53e33e43e83e93ea3ef3ed3eb3f04654683ee3f23f83f535b2871ac0c5fff3303f33f73f13f43f63fa3f93fd3fe4863fc466474400fff4693ff40133240342046746a47546d47847746c46e47049240635c2821a40c9fff3cd3cc3cb4023c940940440740540840b40c41a40dfff40e41c40f41d41140a3fb3ec3dd3ce3bf3b03a139246f47d47b41b35d2801b50d4fff41436336847e41041847947c48347f46b484485636fff35e41f34248741e42142548848e43c48a48947a48b49449649742336027f1aa0d3fff36736636b42943943b41348d49549849a49949b4a1fff35f36142443833749349c49d4a34a94a24a54a84a44ab4a64aa42b3782941b60d527efff4b24ac4b14b34b04b44b94b54b74b84c04c14bafff4bf2834bb4c94c24c44c64c54c84cf4c74ce5554d155b4ed4de43f3752961b70d6fff41542a3404d03624ee4d35465565594a756463756543afff3643444d643e4dd4df5475836634fb54b63862763a5574ec42c36e2851ad0c843dfff4404ca4e74d74e24e04e34f14c34ef4e44d54fefff42e4454fd4ff4f04e14d24cb4bc4ad49e48c48047162958251b4563762951b40d7fff42d4412815005664e556756856965850362b628654442fff28442f5015945494fc58466566455856a63962a65758550a4493692881a70c6fff4b62894434e855a5865875915fb649648647646645298fff44654a4f359255c51e54d65666665b56b63d62e64c5894f644436a28a1ae0cb297377fff4224274e656c66a573574667673675682672fff2865a034343344750c5755af67a66b65564d63e62f6835fd51a45837b29a1b80d828dfff28e43044848f54e59654c5c35955985485bf5be299fff5c143245a25650d5b25a359958b57656d55d54f6815c652044e36d28c1ab0cafff37a4da4f44d84e950b5024f2506505519521538537fff36c51d5115074f74ea4d44cc4bd4ae49f4904814726845fa53a45937c29b1ba0d9fff50f53951f59a53b6856795975936766a26746a0688fff51c5a15135044f55795b068a67b66c65c64e63f63069f5fe53d45737e29d1bc0dbfff5081b944a42655e58a5a75885a55a45df5a25c25dcfff44b60050e4281745c45b35a659b58c57756e55f5506a35e053f45b37929c1bb0dafff52652552452352253052f52e52d52c52b52a52952853cfff5275105094f84eb4dc4cd4be4af4a049148247365d5ff53144f36f2911b00cd450532fff0cc57d57c57b57a5a857860d60c5a960a609fff0cf6015145dd4125c55b65aa59c58d57e56f56055168961053e45d37d29f1be0dd5c7540fff45f5e46a16e36e25e25e16df6de6dd6dc6dbfff44c5fc5b160b5c06a453468667766865964a63b62c6e05de54145c37f29e1bd0dc28bfff4534165c96a86a76a65c86b36b26b16b06af6aefff28f6e543560e4516a95b468b67c66d65e64f6406316b56025444603802a11c00dffff37044d5e56b66c66c56c45e36c26c16c06bf6be6bd461fff6e13455e66b46a55b568767866965a64b63c62d6c360f5364553722931b20d15b74db5abfff69a699698697696695694693692691690604fff6e65b96c76b86aa4d968c67d66e65f65064163269b6135334523712901af0ce45e542fff60562260362061f61e61d61c61b61a619618fff6116065155e74175ca5b85ac59d58e57f5705615526e46245434623812a01bf0defff34635435335235134134f34e34d34c34b34a349348382374365fff34733632931a30b2fc2ed2de2cf2c02b16c85e851243135026f18e0adfff4f95bb5ba5d75d65d55d45d35d25d15d05cf5ce5cd6216126075165e9fff5cb5bc5ad59e58f5805715625536b75d84fa419338257176095614fff6156f56f46f36f26f16f06ef6ee6ed6ec6eb6ea625fff6e75d96c96ba6ab69c68d67e66f6606516426336f66165354543732921b10d0fff5da5f75f65f55f45f35f25f15f05ef5ee5ed5ec5eb623617608fff5ea5db5cc5bd5ae59f5905815725635546b95f95184343562751940b3fff4637057047037027017006ff6fe6fd6fc6fb6fa6f9fff6f86e94376cb6bc6ad69e68f6806716626536446357076265454643832a21c10e06dafff6d86d76d66d56d46d36d26d16d06cf6ce6cd6cc7066f76e8fff6ca6bb6ac69d68e67f6706616526436346d95f85174363552741930b2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 15 15 50 P 1899 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1800
namespace Friedland.Binary.Ex2025
def P : Array Point := #[(433,12624,24837),(456,13782,1327),(133,31637,16754),(249,13269,30089),(402,27193,9939),(496,15618,11733),(299,29218,29758),(112,16538,4564),(145,4580,24767),(49,20263,26195),(129,32351,29811),(273,32204,23108),(415,19724,29563),(76,10163,3237),(374,2417,29454),(436,22413,10820),(242,18344,3300),(182,14227,10362),(313,20986,29918),(105,31674,18106),(245,14507,28355),(267,8536,2041),(413,30097,17980),(469,461,3057),(369,27529,13069),(364,27029,25725),(343,20489,38),(314,16174,27134),(445,10917,7993),(374,10657,23057),(446,2064,6261),(470,18597,7265),(123,26325,31705),(73,26319,17793),(230,2989,2637),(509,10488,28675),(261,32702,30568),(251,3574,9878),(283,9539,23153),(64,17939,10904),(418,30221,17705),(105,31584,26196),(309,17932,19256),(148,14582,3003),(306,26147,12613),(163,18863,7934),(149,6026,6206),(421,6119,1081),(314,32156,21518),(134,15615,2264),(46,22241,24826),(67,28731,4901),(473,1267,27606),(42,29432,22916),(473,27177,17715)]
def ops : ℕ := 0x700100400200300000500600800900cfff00a00e00bfff00f00d01201001601401101301901801701501d01f01a01b01c01e022fff02002302102402702802502902602b02d02c02e030fff02a02f03203103303503803403903703603a03b03c04104303d03f04404203e045048fff04004604904c04b04704a04e05304d05405205005105504f05c057fff05605805b05905a05d06205e06005f06306106a06506906406b06d06606c068fff06e06707006f07107207307707407507a076fff07907b07807d07e07f07c08108408208008508608708808908a08b08c08d08e090092fff09508f09109409609909a09709809e09309b09f09cfff0a00a209d0a30a10a40a60a50a70a90a80e10b50aa0ab0e30e20e60e40e50ec0e80ac0e70ea0e9fff0eb0ed0ee0ef0f20f10f00f50f80f30f70f6fff0f90f40fa0fb0fc1030fe0ff1011020fd10010810b10910410610510710a10d0afffffff10c10e11111011211311511411611911710f118ffffff11a11c11b11d11e11f12212312012112712412912612b12512812c12a12e12d0ad13312f130132fff13113813513613713413913b13c13d13e13afff13f14014214114314c14414514714614a14d14814b14e14914f1501531510ae152154fff0b615515715815b15915615c15a15d15e16015f0b4fff16116216616e16316716916816c16b16d16a16f1711701721761751741730b717817bfff17f17a17717d17c18218317e186179180184fff18118718518c1881c518f18a1c31c21ca1c41c61c71cd1c91d01c81cc1ce1cb1950b81d1fff1cf1d31d41d51d71d21d61d81d91da1dc1db1ddfff1de1e01e21e41e31e61ea1e11df1e51e71eb1e81f11e91ed1ec1ee1ef1f01f41970ba1f21f31fafff1f71f51f61f91fb1f81fd1fc1ff1fe200201fff20420220320520620820a20720e20920b20d20f20c21121021221321721418b0bbfff21621521821921a21b21c21d21e21f220221223224fff22222622522722922c22822b22a22f22e23022d2312322352332372392342381890b9ffffff23623a24223f23c23b23d23e240249241243244fff24824a24c24724624dfff24f24b24e25025125225425325625725525a25825918d0bcfff25b26025c25f25d25e26126226326726926426826afff26c26b26e26f26d2a42a32a62a52702a82a92a72ad2ab2aa2ae2af2b32ac27719c0c52b0fff2b12b52b42b22ba2b82b72be2b92bb2c02b62bcfff2bd2bf2c22c12c32c62c42c72c82c92ca2c52cb2cc2cd2ce2cf2d02d12d22781990bdfff2d42d52d32d62d72d92dc2d82da2dd2df2db2de2e02e3fff2e12e22e52e42e62e82e92ec2e72ea2ed2eb2ef2f02ee2f12f22f42f32761960be18efff2f52f72f62f82f92fa2fc2fb2fe2fd3033052ff301198304fff30030630730a30230b30930c30d30f31030e3113083133123162711930b2fff31531431731931a31b31831e31d31f31c322320321fff32a32332c32432532732832b32d32932e32f33033333133233733433533627919a0bffff33c33a33833933b33e33f34034134334534234434633dfff34838634734e34934a34b34c38835938c38438538938b38a38d38735727c19f0c039038e391fff39238f39339439639539839939739a3a039c39b39dfff39e3a53a33a13a43a23a63a83aa39f3ab3a73a93ac3af3b434d2721910b0fff3ad3ae27e3b13b23b03b83b33b93b53bd3b73ba3bffff27a3bb3be3bc3c03c13c23b63c43c33c53c63c93cf3ca3cb3c73c83cd35027d19b0c3fff3cc34f3ce3d23d33d03d13d43d63d53d83d73d93dafff3583db3dc3df3de3dd3e03e13e23e33e43e53e63e93e73e83ea3eb3ef35a27f19d0c13ed3ecfff1a23f13ee3f23f63f43f53f03f33f73f83f9fff3fc3fa3fb4003fe1653fd4014023ff40440340540940840a40b40c40e35b27b1a00c6353355fff40d19041041241540f41141341441741b41635e19e35cfff41c41e41a42041d42342242141f42542742642442a4774293512731920b1ffffff28342b42d42e42c43342f430431438466432465281fff43cfff46843b46a46943446c46746d46e47446f46b4714784764393602821a10c735f362fff47047247a47547d48047947b47e47c48147f361fff36348448348748648948548a48b48848c48f49248d49349548e43d3662851a70c8fff4361a449843f49449043a49649949749a49f49b49d1a8fff44249c4a149e4a24a34a44a64a54a74a84ab4ad4ac4a94aa4b343e3682801aa0c94ae4b14b04b24b44b94b74bc4b5fff4b64ba4b84bb654fff4bd4c04bf4c14c34c44c54c24c84c74c64c94cb5474cc4d24ca4ce4493772871b50d4fff41844a4cf4d04d54d64d44d14d34d75484da4db4ddfff4d84d94354de4194e04df4e14e54e34e44e24e65494e74e95594ed4433672861a50c4288fff4ec4ee4f04ef4f14f24fb4f455754a5745764fefff4fc4ff2745004fd54654b55354c54d56554f55555a54e5565825194403692891b30d25504ea558fff40655b55c55e55d56256856456b56656a56744155f50a56956dfff56c57357557757857b5837087176275844e8407326245164083fff1a935d50156e57150457957a57d57c727586587735fff1a636450250658858058558958a59559158b58c70971863659350b4563752941b60d544c5055a15a0fff59462951a59259663862a72674570a458fff5a250c5a54f35a45a76285af65573672971a70c7446375a351f44736a28a1ac0cbfff58f35228b5985a85a65aa5b05b162b62e63a664656296fff5b33545995b65c25b75a962d5bf65763c63f6307396635c050d44836b28d1ad0ccfff59a44b50f59b5b25b45b85975be5b55c35c15ce5cdfff45051b5d05d15d25c55bd5ad59f59058157256355470b6395d45034573762951b40d3fff51c62c6585c666567244d66667371b765719737762fff44f63b5285c75cf63d66865966774773a72871c70d7666755d55204593792971b70d64f7fff50751e5c46455cc6476466776826816746a069f4f5fff51d5da5086765d669168367966a65b6486406317486a45d752944e36d28c1ab0ca3785df5dbfff64f64e5dc64c64b64a64965a65e6a165dfff36c5eb5fa5d36ae6a369068467b66c65f6506416327636cc5de51045b37a2991b80d7298fff52251159e5c867d66966d72b767738746772771fff28e4f95255e06976b55e17696a674b73c72d71e70f7756d35e352445d37c29b1ba0d9fff5ed6936945ef69969275a6857497577567557547535fb67c686fff5dd6956a97737686af74a73b72c71d70e7586cd5ec5124373562751940b35ae5bc52afff5b95e95e46016005ff5fe5fd5fc60a609515fff6035f25e75d85c95ba5ab59c58d57e56f56055177868861052f45236e2901af0cefff3714f65cb5f069669b787777776784774782781780fff36f52c5e560b6ce6b277976475b74c73d72a71f71078669a5f14f845a37f29e1bd0dcfff5136a26b068a6a876a79678379479379279179078ffff66e68c50e6aa6d078577a76b75c74d73e72e7207117986b360d52d46138029f1be0ddfff2654286b96b86b75e26c46786c26c16c06bf6be6bdfff5ee4446d12666b46a569868767a66b65c64d63e62f7596c360e52b45c37b29a1b90d8fff52651654252152e53053e53d53c53b53a539538537fff5315235185094fa4eb4dc4cd4be4af4a049148247372f6c65f353f45e37d29c1bb0dafff4456026e668b6e46896e26e16e06df6de6dd6dc6db46060cfff6cf6c86b16ab69c68d67e66f6606516426337886e56085274463652841a30c25f55f4fff60560460761161f61e61d61c61b61a619618fff60f6065f75e85d95ca5bb5ac59d58e57f5705615527956d262154045f37e29d1bc0dbfff6c96d56d76d67897c47c37c27c17c07bf7be7bd7bcfff6b66e36a76c579778c77d76e75f7507417327237147c86d46205434623812a01bf0de5f9fff7b95f65147b67b57b47b37b27b17b07af7ae7ad623fff7c75175f879a78b77c76d75e74f7407317227137b86d86145334543732921b10d0541fff7e67e56227c57e27e17e07df7de7dd7dc7db7dafff5357c97ba61279c78d77e76f7607517427337247157e36e76245444633822a11c00dffff6166ba6f56c76f36f26f16f06ef6ee6ed6ec6eb6ea625fff6e86d96ca6bb6ac69d68e67f67066165264363479b6f66155344533722911b00cffff7067057047037027017006ff6fe6fd6fc6fb6fa6f9fff6f76e96da6cb6bc6ad69e68f6806716626536446357e77076265454643832a21c10e05ea7ab7aa7a9fff7a77a67a57a47a37a27a17a079f79e7e4fff7c67b75e679978a77b76c75d74e73f7307217127a86f461353245137028f1ae0cdfff7d87d77d67d57d47d37d27d17d07cf7ce7cd7cc7cb7e8fff7ca7bb7ac79d78e77f7707617527437347257167d96f86175364553742931b20d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 15 15 55 P 2141 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2025

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary


theorem witness1800 : BoundedSquare 8 15 :=
  LiftTwo.bounded 8 15 Ex1800.P 1899 Ex1800.ops (by decide) (by decide) Ex1800.check










theorem witness2025 : BoundedSquare 9 15 :=
  LiftTwo.bounded 9 15 Ex2025.P 2141 Ex2025.ops (by decide) (by decide) Ex2025.check



end ResearchVerification.Friedland.SquareH2.Smaller

open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1800
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2025
