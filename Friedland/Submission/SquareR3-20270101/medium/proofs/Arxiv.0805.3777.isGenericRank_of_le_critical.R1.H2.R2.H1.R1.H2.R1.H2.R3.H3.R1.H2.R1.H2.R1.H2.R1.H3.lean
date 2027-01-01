import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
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
    let j := ops % 4096
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 12,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 12,used)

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
    by_cases hj : op % 4096 < w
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

theorem verify_of_pass (a b c r : ℕ) (P : Array Point) (m op : ℕ)
    (hw : 0 < a*(b*c)) (hm : m ≤ r*(a+(b+c)))
    (hp : pass (a*(b*c)) (geometric (a*(b*c)) (r*(a+(b+c)))) m
      (groupRows (a*(b*c)) (a+(b+c)) (row a b c P) r 0,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex3757
def P : Array Point := #[(6918,50495,99347),(7293,55126,5307),(2122,126546,67014),(3981,53076,120355),(6421,108771,39756),(7929,62469,46931),(4780,116872,119029),(1790,66151,18255),(2309,18317,99065),(777,81051,104780),(2053,129403,119243),(4363,128816,92429),(6638,78893,118249),(1204,40652,12946),(5979,9666,117813),(6968,89652,43280),(3868,73376,13200),(2899,56908,41445),(5005,83942,119671),(1676,126696,72421),(3908,58025,113418),(4271,34144,8164),(6595,120386,71920),(7504,1841,12226),(5896,110113,52275),(5819,108115,102898),(5474,81955,150),(5013,64695,108536),(7108,43665,31970),(5983,42626,92228),(7131,8256,25044),(7513,74385,29060),(1955,105297,126818),(1168,105275,71171),(3670,11956,10545),(8137,41951,114700),(4162,130807,122269),(4009,14295,39512),(4516,38154,92611),(1023,71755,43615),(6673,120882,70817),(1665,126333,104783),(4942,71727,77021),(2357,58326,12011),(4885,104587,50450),(2598,75452,31734),(2379,24101,24824),(6730,24476,4322),(5020,128621,86070),(2131,62460,9056),(736,88962,99301),(1067,114921,19602),(7565,5065,110423),(658,117726,91662),(7562,108706,70858),(5600,51288,109821),(5778,68757,36128),(4275,106382,30868),(6959,28207,117315),(5567,77307,108169),(7781,54975,75982),(2255,59057,64574),(5409,84043,130582),(5737,120186,128774),(6499,46841,10797),(2657,80319,15120),(3985,76950,82595),(2747,110767,24954),(1991,2125,95878),(2221,15354,92450),(1807,48767,104148),(1397,43587,55854),(6684,8152,13187),(6416,19184,112109),(5716,28676,5929),(6694,75218,83127),(7455,122752,70019),(4933,89207,9699),(219,16312,83231),(1545,79474,108802),(4719,15689,51277),(750,48515,109294),(8033,15211,4770),(4961,2836,25506)]
def ops : ℕ := 0x1ffffff002fff000fff00300500600400700a00800b01600900c00f00d01001200e01101401301701501a019fff01801f01b01e01c01d020021025023024022028026027fff02902a02b02c02e02d02f03003303103603203403503703803903a03b03d03e04204504403c041fff03f04004304704904604804b04a04c04d04e04f050052054053fff05605805105705d05a05905c06005505e05b05f06406106206306506706606806a06c06e06d06b070071069fff06f07207407307607807707507a07e07b07907d07f08007c081085fff08208808408608b08308c08708908a08e08f09008d09209309409609509709a09b09109909809cfff09e09d09f0a10a30a40a00a20a50a60a70a80ab0ae0aa0b1fff0a90ac0b00b20af0b30b40b50ad0b60b90b80bb0ba0bc0bd0be0c10bf0c00c30c50c70c20ca0c40c90cc0c6fff0cd0c80ce0cf0d20d30d01220d112112612312512412712d12812b12afff12e12c13512913212f13013113313413813a13713613913d14013b13e13f14414114213c1430d514514e146fff14814914a14d14b14c14714f151152150154157fff15b15515315815615c15915d15e15a15f16016116216516616816416716916e16316a17216b17017416d0d6fff16c16f17617117c17a17317517717817b17917d17e18117ffff18318418018218818518618918718a18e18b18d18c18f19419019319219619519119819a19719919b1a20d4fff19c19e19d1a119f1a01a31ab1a41a51a61a71a81a91aa1b0fff1b41ad1b11ac1b31af1b61ae1b21b51b91b81b71ba1bb1bc1bd1c01bf1be1c31c11c41c51c21c61c81c90d71cb1c71ca1cefff1d01cc1cf1d31cd1d21d51d11da1d71d61db1d41ddfff1d91dc1df1de1e01e41e31e11e21e51e61e81e91e71eb1ea1ed1ee1f21ef1f01f11f71f31f41f50d8fff1f91f61f824224424524324624724a24824924c24d25124b24e24ffff25225025425525825925325a25b25625725c25f25e25d26526026126326426626226726a2681fb0da26926b26efff26c26d26f27027227127527327427827927627727b28027c27dfff27a27f27e28428128328528828228d28628928728a28c29028b28e29129428f2922971fa0d9295fff29329629929c29b29829a29d29e2a229f2a12a02a32a52a4fff2a72a62a82ab2aa2ac2a92ae2ad2af2b02b32b62b22b42b12b52b82b72b92ba2bb2bc2bf2bd2be2000dffff2c52c02c42c12c22c32c82c62c72ca2c92cf2cb2cc2cd2ce2d1fff2d32d02d42d22d72d52d82d92d62dc2da2db2dd2e12de2e32df2e02e42e22e62e52e72e82eb2e91fe0ddfff2ea2ed2ef2ec2ee2f02f12f52f22f32f42f62f72f82fc2fa2fd2fb2fefff3003023012ff30430330530b30c30730e30830930630f31230a3133113153103213163191fc0dbfff31436331831736531f36736636436836a36b36936c36d37636e36f373370374fff37a37137737537b37837937237c37e38138037f38537d38238338438838938730d1ec0cb38a38bfff38638e38c38d38f391390392393394397396395398fff39d39939e39a39b3a03a439f39c3a53a13a73a63a83a23a33aa3a93ac3ad3af3ab3ae3b13b23b031a2010e0fff3b43b63b53b33b73b93bc3bd3b83bb3ba3be3bf3c03c23c3fff3c53c13c63c43c73c83c93ca3cb3cc3cd3cf3ce3d03d43d13d33d53d63d23d73d93dc3d83db3dd31b2030e23df3da3e2fff3de3e43e13e63e33e73e53e93ea3e03ec3e83effff3eb3ee3f03ed3f23f43f13f53f33f73f63f83fa3fc3f93fd3fb4014003fe4023ff4054044034063222020e1409407408fff41240a40d40f40e41041141541441341741641941dfff41841c41f42142042441e42242542b42642842342742a42c42d42942e43342f4354314324343201ff0defff43843743043943643b43a43d43c43e442440441484485487fff48848648b48948a48d48c49048f48e49549149649249349749449849b49c49949a49d49e49f44331c2040e3fff4a24a04a44a54a64a14a84a94ab4aa4a74ae4b14a34af4adfff4b24ac4b04b44b74ba4b54b34b64bd4bb4b84b94be4bf4c04c44bc4c34c54c14c64c24c84c94453252070e64ccfff4ca4c74cd4ce4cb4d04cf4d14d34d24d64d44d54de4d74d8fff4d94da4db4e04dd4df4e14e34e44dc4e24e54e74eb4e84e94e64ea4ed4ec4ee4f24f34f04463282080e7fff4ef4f14f54f64f94f44fa4fc4f84f74fb4ff4fd5004fe502504fff50350150550650f50750b50950a51050850d50e51350c51151251451551751a5165185194473232050e4fff51b51d51c51e52051f52152252452552652352a52852b52cfff52952753452d53352e53153552f53053653853a54053253e53953c53754153f54654253d5434443312100effff54454554a54854b54954f54754c55054e55154d553555552556554fff55755955855e55a55b55d55c5615a555f5a85aa5a65ad5a75ab5ac5a95b15af5b05624483272060e55bc5b3fff5b25635b45ae5bd5b65b55b85b75bb5b95c25ba5c4fff5655be5c15bf5c35c05c75c95c65c85ca5c55cb5cd5cc5ce5d25cf5d35d65d15d05d45d556444a32a2090e85d8fff5da5e05d75db5d95dc5dd5df5de5e25e35e45e15e55e6fff5e85e95ea5eb5e75ec5ed5ee5ef5f15f05f25f45f35f55f85f75f65fa6045fe5f95fc5fb56644b3262110f0fff5fd6026006055ff60160360660760860960a60b60c60f60e611fff61061461261561360d61961661861b61761a61c61d61e61f62062162262662462362556745132920f0eefff33062862762962a62b62f62c62d63063462e632633631635fff63763663931d63863d63e63c63a63b64063f64264164464864a64564664764964364e64b5724493322120f1fff64d65064f64c65165265665365465565865b65965d65765ffff66065a65e66166266566466666a66766366866f66966c66e66b67066d67167267467767356844c32420a0e9fff67567b67667867a67c67d67967e67f68368268868068968468668c6c66c7fff6c96ca6d16c86cd6cf6ce6cb6cc6d46d36d26d56d06d76d86da6d66d968156043f31e1fd0dc6db6dcfff6dd6de6e06df6e26e16e56e36e46e86e66eb6e96eafff6e76ef6ec6ee6f36ed6f16f26f06f56f76f46f66f86f96fb6fa7036fd6fc6fe70070168a5694543342130f2fff7046ff70870270570970670770c70a70b70d70f70e710711fff71371471571271671771871b71c71971a72a72071d71e72171f72372472272572672768556a4523362150f456c72d728fff72972c72b72e73672f730734731733732737735573fff73973873a73d73c73e73b73f74374274074474874774b74574175174974a74e74c68b5744533392180f7fff45556b74674d74f75275075675375775875475575a75975dfff45a57875f75e75b75c76076176376476276976576676776876b76a77177276c76f7706955774563352140f377376e774779fff77577677777a77e77c77877b78078478278578178afff77f78378778978678878c78e78b78d79478f7907937967917927977997957986875764573332160f579a79bfff79c79d79e7a37a67a479f7a77a57a87aa7a97ad7ae7e97abfff7e77a07ea7ec7e87eb7ef7ed7f07ee7f17f27f37f77f47f57f67f97fb7fd7ac69857545b33a2190f87f87fafff7fc8027fe7ff80180580080380880480680780980cfff80b80a81380d80e81180f81281081781681581481881981a81b81f81c82181d81e7b568d57c45e33d21c0fb7b6fff82082282582782482d82682382882b82982f82a83482cfff7b783282e83083383583183983683783b83883a83d83c83f83e8408418428438467b869758045f33e21d0fc693844845fff84784884b84984d84f84e84a85185284c853850855fff69485785885485985c85b85a85685e85f85d8628608618638658648668678687b969657f46033721e0fdfff86986a86b86c86d86f86e871870874873876872877879875fff87887a87d87e87b87c88088188387f88588688288488788888988a88e88c88b8917be69957945c33b21a0f9fff40b76d88d89388f89489089289589889989d89a89b896897fff7ba89c8a889f8a08a140c8a28a48a38a68a58aa8a98ab8ac8a78ad8af8ae8b18b07c069d57b45d33c21b0fafff8b28b38b58b48b78b68b88bb8b98bc8be8ba8bd8bf8c08c5fff8c18c98c78d890c90990890e90d90b90f91490a9109119169129139159179198c47bb69a57a4593382170f68c6fff91b91891a91c91e91f91d920925921926928922923924fff92b9298cd92792a92c92e92d92f93093193393293493593693b93793d93c9388d67bc69c57d46233f2200fffff93e93994093f93a9429439418c294494594794694d94a9488ccfff94b94c94f95094e95495294995195395695595795c95895b95a95d95995f8d57bd69b57e46334222110068efff8c38c895e96296096396196696496596996896b96a9678db69e96cfff8ce96f97096e96d97197297397497597697797997a97c97897b9828ca7af69157044f32b20d0ecfff97e97d97f8d798498098198798398598898998698b98c993fff8dc98a98e98d99198f99699099299599499999799899a99b99c99f99d9a299e8e67bf6a0581458343222101fff9a19ac9a49a69a79a39a89a09a59a99ab9aa9af9b09b29b19adfff9b49b99b39b59b89bb9b69b79c09ba9bc9c19bd9c3a299c29c69c59cd9c48d97b469f5834643442231029ca9c89c9fff9c79cc9cb9d59cf9ce9d19d09d49d69dc9d89da9d99d79dbfff9dd9de9e09ae9df9e29e69e79e39e99e59e19e89ed9f09ee9ea9eb8cb7b068f56e44d32c20b0eafff9fb9f66a49f79f89efa2ba2aa2fa2ca32a2da2ea30a31a33fff6a6a3ca34a38a35a36a3aa3ba37a41a3da42a3ea3fa40a43a45a44a49a479f18f77c16a5594465352231110fff9ec9faa4ba46a48a4ca4ea50a4da4fa51a52a53a56a54a55fff9f99f4a5aa5da57a58a59a5ca60a5ea63a5fa62a64a61a65a67a66a69a689ff8da7c26a2585466345224103a6aa6bfff473a02a6da6ea6fa70a71a72a75a76a73a77a74a79fffa01a78a7fa7aa7b41ba81a82a7ea83a84a85a80a86a88a89a87a8da8ca8f9fc8e27d66b75844753542331128d18d3fffa7c56da8aa8ba90a91a93a94a95a97a92a96a9ba998de5868e0fffa9ca98aa0a9da9aa9eaa1aa2aa4aa3aa5aa8aa7aa6aadaaaaab9f28cf7b169056f44e32d20c0ebfff3417c69fdaa9aacab1aaeab3ab4aafab2ab5ab6abaab7abb7c7fffab832eab9a07abdabcabfabeac0ac4ac6ac5ac2ac7b4aac3ac9ba4acba008e77c56a15894683472261058df8e1fffacaac8acfacdaccad0ad1ad3ad4ad5ad6ad8ad7ad98e9fff8e3adaadbaddadeadfadcae1ae4ae5ae8ae6ae7ae9aecaeaaf7b4baf6a0a8e87cb6a7587469348227106fffaee58aaf5aceb4fb4c9feb50af8b4db4eb51b55b54b52b56596fffa18afbb59afcb5bb5eb53b5cb60b5fb5db66b61b6ab62b64b67b63af9a098ea7c36aa58b46a349228107affafaafdb6eb6cb65b74b6fb6dfffb73b70b71b72b76b75b7dfffb01b7bb08b77aebb7eb78b7fb80b83b9fb84b81b82c7cb86b85c6bb87afea0d8fa7d86b8597476355234113fff9d2a03b8fb88b8cb8eb90b91b93b89b99b97b92b94d8dc7ffffb95b969f3b989d3ba5ba1b9aba0b9dc8dba3ba8baac6cd8cd9dc7dba2b17a1a8fb7d96b55984773562351147dafffbabba9ba6bb2bb0bb1bb3ba7baebb4bb7c90c8fc8ed8ffffbb6bb57b2bb8bbabbbbbcbbfbc4bc2cc2bc3daebb9c81c6ec91c92bc1b18a0c8eb7ca6a9588467346225104bc5ae2bc6fff9bebc7bd4bc8c6fbd3bd6bd2d90dbfbd8d9edafbcaa0bbd5b06bd7ca1fffbd9be3cd4cb2cc0cc3dc0db1da0d91dd0cf6be5ae09bf89e77d65c53b41a2f91d80b7fff6ab8ddb00bdbbddb09bdcbf4be8be9da1dc2dd3c6dde2de1fff6a88e4b02b19bebbe7bf7c70c93c71c80dd1dc1db0d9fd8ede3c82bf8b0aa1b8f97db6b9599478357236115a0eb07c73c72fffc74c9fb1aca0bdec9edb3dc3df5dd4df3de6a1cfffbe4b1bbf5aedc94c7eca2c84cc4de4dd5dc5db4da2d92df2cc1bf9b1fa088ec7cf6ac58d46c34b22a109fffbec8d07ccbe6bedbfac07ca3c83ca4ca5cc5d07cd3cd2cd17c9fffbfd8d2bcbc96c0abfec85ce3cc7cc6ca7ca9c95c87c76de7cd5c05b0ba128ed7c86ae58e46d34c22b10afffbcc7cdb0dbcdbdabeabeebc9c06c0bbf6c09bfbc0cc17c08fff7d0b1dc16c1fc0ebffbf3be1bd1bc0bafb9eb8db7cb6bb5adc4ce5c18b29a198f87d76b6595474353232111fffb1ccd6ce4c10cd7ce7a0fce2ce6da3e19db2de5df8e15e14fffa11cb0b1ec27cc9ce9cf4cd8ce8df4de8dd7dc6db5da4d93e1ad05c39b20a1d8fd7dc6ba59a479358237116af1fffb03b2bbfccb3c04cb1ca6cf5cf3cc8d19d18d17d16d15aeffffb22c14b04d26c1bd04cf7cebcdaccbcafcaac99c88c77e16d1cc38b28a108ef7ce6ad58c46b34a2291088fcc1cc0ffffcbbc98c11cb8cb4cb6cb5cbacd9d29cddd49d48fff8eec15c2ac0dd27d1bd08cf8cedcdcccdcbccabc9ac89c78e17d4bc19b0ea1f8fe7dd6bc59b47a3592381176bbfffb25b0fbd0c00cefcb7cccdf6e1bdf7e29e28dd2e26e25fff6afaf3b2ac1dd0dd2fc28e1dd1edfbdeadd9dc8db7da6d95e2bd51c3bb24a219007df6be59d47c35b23a119fffc29d09d0ac2dd0fd06e0ccf9df9e09e08e07e06e05e04e03c3aceecfafffc1ad0bd21e27e1cd28dfade9dd8dc7db6da5d94e0ad4ac2bb109f58d47b369257145032f20e0edbe2bf2b2cfffbefc25c20c41c40c3fc3ec3dc3cc4cc4bc4ac49b13fffc43c30c23c12c01bf0bdfbcebbdbacb9bb8ab79b68b57e2ecfcc52b31a148f07d26b159046f34e22d10cfff8f3af0c03c2ed0cd11e3fe2de2ce3ce2ae3ae39e38e37e36fff8f1b2ec21c4dd4cd2ce2fe18e0ddfcdebdd6dc9db8da7d96e3ed10c2faf2a1e9037e26c15a047f35e23d11cfffb11d1ad2acfed20e1ee50e3be4ee4de4ce4be4ae49e48e47fffcded00b0cd22d4ee3de30e1fe0edfddecddadcadb9da8d97e52d2dc4fb2fa259047e36c25a148035f23e11dfff7a19e4d33d32d31c1ed40cead3ed3dd3cd3bd3ad39d38d37fffc2ca04d4f7a2d2ed1dd0ecfbceccdbccacb9ca8c97c86c75e0bd3fc50b2da208ff7de6bd59c47b35a239118fffb26b14b46b21b30b32b42b41b40b3fb3eb3db3cb3bb3ab39fffb33b23b16b05af4ae3ad2ac1ab0a9fa8ea7da6ca5ba4aa39ddbd42c31b43a229017e06bf59e47d35c23b11afffa05c42d66cffd64cfdd62d61d60d5fd5ed5dd5cd5bd5ad59a24c4efffd4dd44d2bd23d12d01cf0cdfccecbdcacc9bc8ac79e40d65c48b27a068e57c46a358246134021f0fec33c32fffc45c44c47c53c63c62c61c60c5fc5ec5dc5cc5bc5afffc51c46c35c24c13c02bf1be0bcfbbebadb9cb8bb7ab69b58e4fd50c65b44a239027e16c059f47e35d23c11bfffd45d53d55d54e41e84e83e82e81e80e7fe7ee7de7ce7be7afffd30d63d1fd41e51e44e33e22e11e00defddedcddbcdabd9ae88d52c64b47a269057e46c35a248136023f11ec37fffe77c34b12e74e73e72e71e70e6fe6ee6de6ce6be6ae69c67fffe87b15c36e54e43e32e21e10dffdeeddddccdbbdaad99e76d56c56b35a168f57d46b359247135022f10eb45fffeaaea9c66e85ea6ea5ea4ea3ea2ea1ea0e9fe9ee9de9cfffb37e89e78c54e56e45e34e23e12e01df0ddfdcedbddacd9bea7d67c68b48a279067e56c45a348236124011ffffc58d34d77d43d75d74d73d72d71d70d6fd6ed6dd6cd6bd6ac69fffd68d57d46d35d24d13d02cf1ce0ccfcbecadc9cc8bc7ae55d78c57b36a158f47d36b259147034f22e10dfffd8ad89d88d87d86d85d84d83d82d81d80d7fd7ed7dd7cd7bfffd79d69d58d47d36d25d14d03cf2ce1cd0cbfcaec9dc8cc7beabd8bc6ab49a289077e66c55a4483362241120c26e67e66e65fffe63e62e61e60e5fe5ee5de5ce5be5ae59e58ea8fffe86e75c22e53e42e31e20e0fdfededddcdcbdbada9d98e64d76c55b34a138f27d16b058f46e34d22c10bfffe9ae99e98e97e96e95e94e93e92e91e90e8fe8ee8de8ce8beacfffe8ae79e68e57e46e35e24e13e02df1de0dcfdbedadd9ce9bd7ac59b38a178f67d56b459347235123010f
open Friedland.Binary.PivotSteps
def mask := geometric 3757 3948
def z0 : State := (groupRows 3757 47 (row 13 17 17 P) 84 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3757 mask 128 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3757 mask 128 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3757 mask 132 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3757 mask 132 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3757 mask 137 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3757 mask 137 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3757 mask 142 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3757 mask 142 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3757 mask 148 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3757 mask 148 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3757 mask 155 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3757 mask 155 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3757 mask 163 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3757 mask 163 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3757 mask 172 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3757 mask 172 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3757 mask 183 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3757 mask 183 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3757 mask 196 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3757 mask 196 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3757 mask 212 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3757 mask 212 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 3757 mask 233 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 3757 mask 233 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 3757 mask 261 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 3757 mask 261 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 3757 mask 302 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 3757 mask 302 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 3757 mask 369 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 3757 mask 369 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 3757 mask 506 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 3757 mask 506 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 3757 mask 487 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 3757 mask 487 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3757 mask 1 z17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 17 17 84 P 3927 ops=true :=
  PivotSteps.verify_of_pass 13 17 17 84 P 3927 ops (by decide) (by decide)
    (PivotSteps.append 3757 mask 128 3799 z0 z1 step0 (PivotSteps.append 3757 mask 132 3667 z1 z2 step1 (PivotSteps.append 3757 mask 137 3530 z2 z3 step2 (PivotSteps.append 3757 mask 142 3388 z3 z4 step3 (PivotSteps.append 3757 mask 148 3240 z4 z5 step4 (PivotSteps.append 3757 mask 155 3085 z5 z6 step5 (PivotSteps.append 3757 mask 163 2922 z6 z7 step6 (PivotSteps.append 3757 mask 172 2750 z7 z8 step7 (PivotSteps.append 3757 mask 183 2567 z8 z9 step8 (PivotSteps.append 3757 mask 196 2371 z9 z10 step9 (PivotSteps.append 3757 mask 212 2159 z10 z11 step10 (PivotSteps.append 3757 mask 233 1926 z11 z12 step11 (PivotSteps.append 3757 mask 261 1665 z12 z13 step12 (PivotSteps.append 3757 mask 302 1363 z13 z14 step13 (PivotSteps.append 3757 mask 369 994 z14 z15 step14 (PivotSteps.append 3757 mask 506 488 z15 z16 step15 (PivotSteps.append 3757 mask 487 1 z16 z17 step16 lastStep)))))))))))))))))
end Friedland.Binary.Ex3757






namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness3757 : BoundedSquare 13 17 :=
  LiftTwo.bounded 13 17 Ex3757.P 3927 Ex3757.ops (by decide) (by decide) Ex3757.check






end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3757
