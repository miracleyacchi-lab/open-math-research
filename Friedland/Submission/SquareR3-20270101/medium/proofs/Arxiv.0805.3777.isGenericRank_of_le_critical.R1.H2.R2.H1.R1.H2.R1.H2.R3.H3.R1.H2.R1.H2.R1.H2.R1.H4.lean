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
namespace Friedland.Binary.Ex3179
def P : Array Point := #[(1730,50495,99347),(1824,55126,5307),(531,126546,67014),(996,53076,120355),(1606,108771,39756),(1983,62469,46931),(1195,116872,119029),(448,66151,18255),(578,18317,99065),(195,81051,104780),(514,129403,119243),(1091,128816,92429),(1660,78893,118249),(301,40652,12946),(1495,9666,117813),(1742,89652,43280),(967,73376,13200),(725,56908,41445),(1252,83942,119671),(419,126696,72421),(977,58025,113418),(1068,34144,8164),(1649,120386,71920),(1876,1841,12226),(1474,110113,52275),(1455,108115,102898),(1369,81955,150),(1254,64695,108536),(1777,43665,31970),(1496,42626,92228),(1783,8256,25044),(1879,74385,29060),(489,105297,126818),(292,105275,71171),(918,11956,10545),(2035,41951,114700),(1041,130807,122269),(1003,14295,39512),(1129,38154,92611),(256,71755,43615),(1669,120882,70817),(417,126333,104783),(1236,71727,77021),(590,58326,12011),(1222,104587,50450),(650,75452,31734),(595,24101,24824),(1683,24476,4322),(1255,128621,86070),(533,62460,9056),(184,88962,99301),(267,114921,19602),(1892,5065,110423),(165,117726,91662),(1891,108706,70858),(1400,51288,109821),(1445,68757,36128),(1069,106382,30868),(1740,28207,117315),(1392,77307,108169),(1946,54975,75982),(564,59057,64574),(1353,84043,130582),(1435,120186,128774),(1625,46841,10797),(665,80319,15120),(997,76950,82595),(687,110767,24954),(498,2125,95878),(556,15354,92450),(452,48767,104148),(350,43587,55854),(1671,8152,13187),(1604,19184,112109)]
def ops : ℕ := 0x200100300000700600900400b00800d00a00e005014fff00c01200f01001101301501801601b01f01702101901c02001e02201d01a02302502402602702802902cfff02a02b02d02f03102e03003403303203603803a03503703c039fff03b03d03e03f04404004304104504204804704904604b04c04a04f04d05105004e054052fff05605305705505905a05805f05e05c06206005b05d061063fff06406606506706806906b06a06c06e06f06d07107007407307207707507607807c07b07d07907ffff07a07e08208008308108508708408808608908b08d08a08e08ffff09008c09309509109209809709409609909a09d09c09e09f09b0a00a30a20a50a10a70a40a60a8fff0ab0ac0a90b60aa0ad0ae0b10af0b00b20b40be0b30b50b80b90bb0bffff0ba0c10c30bc0bd0c20c70c00c60c40c80c90ca0c50cf0cc0cd0ce0d20d30d10d00d40d5fff0d71211221240d812512312a12712912812d12612c12e12b12f130133131132fff13413513913613713c13813b13a13d13e14014214114514913f1431441481470cb14614bfff14e14a15114c14d15015314f155152156154158157fff15915b15c15d15f15e16115a16216016316d16416616716916516816b16c16f16e16a1701711720ddfff0da17417717317617a17517817917d17e17b18217f17c180fff0e018118318518718618818b18418918a18c18e19018d19119318f19219419719519819619919b0d919c19a19ffff19e1a019d1a11a31a51a91a21a41a71ad1a81aafff1a61ab1ae1af1b01ac1b21b31b41b11b51b61b71bb1bc1b81bd1b91ba1be1c21bf1c41c31c01c60d61c51c81cbfff1c71cc1d01ce1cd1cf1c11d31d41d21d11d71d61dafff1dc1db1dd1d51de1df1e01e11e31e41e51e61e21e81e71e91eb1ec1ee1ed1ea1ef1f31f01f40defff1f11f21f61f51f81fa1f91fc1fb245244243242247246248fff24b25024924c24a24d24e24f25425125225825325525925b25625725c25a25e25d25f2612621fe0dbfff26326026626426526726826a26926d26e26b26c27026f272fff27427827327527127927627727a27c27b27d28127e28328027f28528228628428928828728b1f70e128dfff28a28c28e29228f29329029429129529d29629729829a299fff29b29c29e29f2a12a22a32a52a02a42a62a82a92ab2a72aa2af2ac2b12ad2ae2b02b52b22000e2fff2b32b42b92b62bf2b72b82be2ba2bc2c02bb2bd2c12c22c32c5fff2c62c42c82c92ca2c72cb2cf2cd2cc2d02ce2d12d32d42d22d52d92d72d82e02da2d62db2010dffff2dc2e12dd2de2df2e22e32e42e52e72e82e62e92eb2ec2edfff2ea2ee2ef2f12f22f32f42f02f52f82fa2f72f62fd2fc2fe2ff3002fb3013033043023063071ff0e6fff20230530b30a31030930830c30d30f30e312314311313315203316fff31731831b31f31c31931a32032332432536532136336636e36436736936a36836b3272040e436c36dfff3710e536f37037237337437737637837937537a37dfff0e337c37f37b38237e38138038538438338738838938638a38c38b38d38e39138f3903923222050e7394fff39539339639739939e39b39839a39c3a139d3a039f3a2fff3a33a43a53a73a83aa3a63a93ad3ac3ab3b43ae3b63af3b23b13b33b53b83b03b93bc3b73262060e8fff3bf3be3ba3c23bb3c03bd3c13c33c43c53c63c73c83c93cc3cafff3ce3cb3cf3cd3d03d13d23d43d33d53d63d83d73d93da3db3dc3e33de3dd3e03df3e13282070eefff3303e23e53e73e43e83e93eb3ec3ea3e63f13ed3ef3f03eefff3f23f33f431d3f63f83f73f53fa3f93fd3fe3fb3ff3fc40140040340c40240640440540733120f0f0fff40840d40f40940a41140b40e412416413410414418415419fff41742341b41d41e41c41f42142042442242542742942842642a42b42c42d42e4324304313292090e9fff42f43543443343643943c43743b43a44243843d44048443e48a48648548bfff48844448e48748948c48d49148f49049349249449649549749949849b43f31e1fd0dc49a446fff49c49d4a049e4a549f4a34a14a24a44a64a84aa4acfff4414ad4a74a94af4ae4ab4b04b14b44b74b34b24b54b64b94bb4ba4b84bc4bd4c44bf44833220a0f1fff4c34c04be4c14c24c54c64c74cc4c94cb4cd4ca4cf4c84d1fff4d04ce4d24d34d94d44d74d54d84d64da4db4dc4dd4de4e24e04df4e14e54e44e64e744332a2100ef3364e34eafff4e84ed4e94f24ec4eb4f04ee4f14ef4f34f64fb333fff4f74f94f54f44f84fa4fd4ff4fc5014fe50250350050650550450850a50750950e4473342120f2fff0f420850b50d50f50c51151051251551751351a519516514fff0f721151851b51c51f52251e51d52152052752452352552852652c52b52e52f52d52a4533352140f3532535529536fff53053753953453153853353d53a53c53e54253f544fff54154054654754954354854554c54a54e54d54b55055254f5535545555585574453372130f5551556fff55c55a55955b56255d56456356156656956557756a567568fff56c55e57356b5a55a65a75a85a95ac5aa5ae5ad5af5b05b15ab5b25b45b357444a33a2150f85b65b5fff5b75b85b95bc5ba5be5bd5c05c25bb5bf5c15c55c7fff5c45c65c95c35ca5cb5cc5c85cd5cf5ce5d05d85d25d35d15d55d65d75d95d45dc57944933d2190fb575fff5da5db5dd5de5df5e25e05e15e35e45e75e85e55eb5ecfff5785e95e65ea5ed5ef5f25ee5f35f05f15f55f85f65f95f75f45fb5fa5fd5fc60057645533e21d0fc4515fe608fff5ff60560760260160a60660360460b61160960c60dfff45260e60f61061261561661361961461861761a61b61c62061d62661f62762157c45433f21c0fdfff62262462862b62c61e62962362d62562a63262f62e631630fff63463363663563863763963b63a63e63c64163d64463f64364064564264764664857d45633b2180f9fff1c964a64c64d64964b65064e65264f654653655656658651fff65d65965a65e6606571ca65f66166265b66366566466866666766966b66c66d66a57e45b33921b0fafff66e66f67167667467067267567867767967367c67b67d67efff6c667f6c76836c86c96cc6cd6ce6ca6cb6d76d06cf6d26d16d36d66d46d56d868257a4583382170f6685fff6dd6846da6d96db6e06dc6de6df6e16e36e26e56e66e4fff68b6e76e867a6ea6e96eb6ec6f06ed6f36ef6ee6f16f56f66f46f96f26f76fb68757f45733c21a0fffff6fa6f86fe6fc6fd6ff70170468070270570870970670070c68afff70a70770d70370f71071171270b71570e71371871771471671971d71c71b69357b45934122110044bfff68168671e71a71f72172072372272472572972b72872669945a727fff68c72c72e72d73172a72f73473373273073673573773873973b73a68856d44c32e20d0ecfff73c73d74069573e73f74274174474374774674574874974afff69474c74b74d74e74f75075275175375575875475975675a75775c75d76075b69658145c343216101fff75e75f76176676276776376476576876977076a76b76d76e76ffff77177277477377777577877977b77677a78177f77e7e778078278378678469757245d34221e102785787788fff78978b78c78d78e79278a78f79379479579779679979e79bfff7a079879c76c79a79d79f7a17a47a57a77a37a87a67a97ad7ab7ae68956e44d32c20b0eafff7b47b545e7aa7ac7af7e97e87ed7ea7f07eb7ec7ee7ef7f1fff4647fa7f27f67f37f47f87f97f57ff7fb8007fc7fd7fe8018038028078057b66b5580463352220110fff7b869a80980480680a80c80e80b80d80f810811814812813fff6a47b281881b81581681781a81e81c82181d82082281f8238258248278267b9698583460345222103828829fff2317b782b82c82d82e82f830833834831835832837fff7bd83683d8388391d983f84083c84184284383e84484684784584b84a84d7ba6a059447535422311268f691fff83a32b84884984e84f85185285385585085485985769c34469efff85a85685e85b85885c85f86086286186386686586486b8688697b068d56f44e32d20c0ebfff4625847bb86786a86f86c87187286d870873874878875879585fff87644f8777bf87b87a87d87c87e8828848838808859088818879628897be6a558945f34722610569d69ffff88888688d88b88a88e88f8918928938948968958976a7fff6a189889989b89c89d89a89f8a28a38a68a48a58a78aa8a88b59098b47c56a658a465348224106fff8ac2278b388c90d90a7bc90e8b690b90c90f913912910914233fff7d68b99178ba91991c91191a91e91d91b92491f9289209229259218b77c76a85864683492281078bd8b88bb92c92a92393292d92bfff93192e92f93093493393bfff8bf9398c69358a993c93693d93e94195d94293f940a3a944943a299458bc7c06b8596476355234113fff7907c194d94694a94c94e94f951947957955950952b4ba3dfff9539547b195679196395f95895e95ba4b961966968a2ab4ab5ba3b9608d57d86b9597473356235114598fff96996796497096e96f97196596c972975a4ea4da4cb4dfff97497357097697897997a97d982980a80981b6c977a3fa2ca4fa5097f8d67ca6a95884673462251049838a0984fff77c985992986a2d991994990b4eb7d996b5cb6d9887c99938c4995a5ffff9979a1a92a70a7ea81b7eb6fb5eb4fb8eab49a389e77d65c53b41a2f91d80b7fff46969b8be99999b8c799a9b29a69a7b5fb80b91a2bba0b9ffff4666a28c08d79a99a59b5a2ea51a2fa3eb8fb7fb6eb5db4cba1a409b68c87d96b75994773572361157cc8c5a31a30fffa32a5d8d8a5e99ca5cb71b81bb3b92bb1ba47dafff9a28d99b38aba52a3ca60a42a82ba2b93b83b72b60b50bb0a7f9b78dd7c66aa58d46a34b22a109fff9aa68e58b9a49ab9b89c5a61a41a62a63a83ac5a91a90a8f587fff9bb690989a549c89bca43aa1a85a84a65a67a53a45a34ba5a939c38c97c86ab58e46c34c22b10afff98a7cb8cb98b9989a89ac9879c49c99b49c79b99ca9d59c6fff7d08db9d49dd9cc9bd9b199f98f97e96d95c94b93a929918b82aa39d68e77d76b6595474353232111fff8daa94aa29cea95aa57cdaa0aa4b61bd7b70ba3bb6bd3bd2fff7cfa6e8dc9e5a87aa7ab2a96aa6bb2ba6b95b84b73b62b51bd8ac39f78de7db6bb59a4783582371168affff8c18e99baa719c2a6fa64ab3ab1a86ad7ad6ad5ad4ad38adfff8e09d28c2ae49d9ac2ab5aa9a98a89a6da68a57a46a35bd4ada9f68e67ce6ad58c46b34a2291086ba9da9cdfffa79a569cfa76a72a74a73a78a97ae7a9bb07b06fff6ac9d39e89cbae5ad9ac6ab6aaba9aa8ba7aa69a58a47a36bd5b099d78cc7dd6bc59b47a359238117479fff8e38cd98e9beaada75a8abb4bd9bb5be7be6b90be4be3fff46d8b18e89dbacbaed9e6bdbadcbb9ba8b97b86b75b64b53be9b0f9f98e27df6be59d47c35b23a119fff9e7ac7ac89ebacdac4bcaab7bb7bc7bc6bc5bc4bc3bc2bc19f8aacab8fff9d8ac9adfbe5bdaae6bb8ba7b96b85b74b63b52bc8b089e98ce7b369257145032f20e0ed9a09b08eafff9ad9e39de9ff9fe9fd9fc9fb9faa0aa09a08a078d1fffa019ee9e19d09bf9ae99d98c97b96a959948937926915becabaa108ef7d26ae59046f34e22d10cfff6b18ae9c19ecacaacfbfdbebbeabfabe8bf8bf7bf6bf5bf4fff6af8ec9dfa0bb0aaeabedbd6bcbbbaba9b94b87b76b65b54bfcace9ed8b07dc6c15a047f35e23d11cfff8cfad8ae8abcadebdcc0ebf9c0cc0bc0ac09c08c07c06c05fffa9cabe8caae0b0cbfbbeebddbccbbbbaab98b88b77b66b55c10aeba0d8ed7e36c25a148035f23e11dfff55f7a2af1af0aef9dcafeaa8afcafbafaaf9af8af7af6af5fff9ea7c2b0d560aecadbaccab9aaaa99a88a77a66a55a44a33bc9afda0e8eb7de6bd59c47b35a239118fff8e48d29048df8ee8f09008ff8fe8fd8fc8fb8fa8f98f88f7fff8f18e18d48c38b28a189087f86e85d84c83b82a8198087f7b99b009ef9017e06bf59e47d35c23b11afff7c3a00b24abdb22abbb20b1fb1eb1db1cb1bb1ab19b18b177e2a0cfffb0bb02ae9ae1ad0abfaaea9da8ca7ba6aa59a48a37bfeb23a068e57c46a358246134021f0fe9f19f0fffa03a02a05a11a21a20a1fa1ea1da1ca1ba1aa19a18fffa0fa049f39e29d19c09af99e98d97c96b95a949938927916c0db0ea239027e16c059f47e35d23c11bfffb03b11b13b12bffc42c41c40c3fc3ec3dc3cc3bc3ac39c38fffaeeb21addaffc0fc02bf1be0bcfbbebadb9cb8bb7ab69b58c46b10a229057e46c35a248136023f11e9f5fffc359f28d0c32c31c30c2fc2ec2dc2cc2bc2ac29c28c27a25fffc458d39f4c12c01bf0bdfbcebbdbacb9bb8ab79b68b57c34b14a148f37d46b359247135022f10e903fffc68c67a24c43c64c63c62c61c60c5fc5ec5dc5cc5bc5afff8f5c47c36a12c14c03bf2be1bd0bbfbaeb9db8cb7bb6ab59c65b25a269067e56c45a348236124011ffffa16af2b35b01b33b32b31b30b2fb2eb2db2cb2bb2ab29b28a27fffb26b15b04af3ae2ad1ac0aafa9ea8da7ca6ba5aa49a38c13b36a158f47d36b259147034f22e10dfffb48b47b46b45b44b43b42b41b40b3fb3eb3db3cb3bb3ab39fffb37b27b16b05af4ae3ad2ac1ab0a9fa8ea7da6ca5ba4aa39c69b49a289077e66c55a44833622411209e4c25c24c23fffc21c20c1fc1ec1dc1cc1bc1ac19c18c17c16c66fffc44c339e0c11c00befbdebcdbbcbabb9ab89b78b67b56c22b34a138f27d16b058f46e34d22c10bfffc58c57c56c55c54c53c52c51c50c4fc4ec4dc4cc4bc4ac49c6afffc48c37c26c15c04bf3be2bd1bc0bafb9eb8db7cb6bb5ac59b38a178f67d56b459347235123010f
open Friedland.Binary.PivotSteps
def mask := geometric 3179 3330
def z0 : State := (groupRows 3179 45 (row 11 17 17 P) 74 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3179 mask 179 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3179 mask 179 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3179 mask 189 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3179 mask 189 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3179 mask 202 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3179 mask 202 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3179 mask 216 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3179 mask 216 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3179 mask 235 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3179 mask 235 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3179 mask 259 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3179 mask 259 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3179 mask 292 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3179 mask 292 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3179 mask 340 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3179 mask 340 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3179 mask 422 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3179 mask 422 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3179 mask 602 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3179 mask 602 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3179 mask 389 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3179 mask 389 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3179 mask 1 z11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 17 17 74 P 3326 ops=true :=
  PivotSteps.verify_of_pass 11 17 17 74 P 3326 ops (by decide) (by decide)
    (PivotSteps.append 3179 mask 179 3147 z0 z1 step0 (PivotSteps.append 3179 mask 189 2958 z1 z2 step1 (PivotSteps.append 3179 mask 202 2756 z2 z3 step2 (PivotSteps.append 3179 mask 216 2540 z3 z4 step3 (PivotSteps.append 3179 mask 235 2305 z4 z5 step4 (PivotSteps.append 3179 mask 259 2046 z5 z6 step5 (PivotSteps.append 3179 mask 292 1754 z6 z7 step6 (PivotSteps.append 3179 mask 340 1414 z7 z8 step7 (PivotSteps.append 3179 mask 422 992 z8 z9 step8 (PivotSteps.append 3179 mask 602 390 z9 z10 step9 (PivotSteps.append 3179 mask 389 1 z10 z11 step10 lastStep)))))))))))
end Friedland.Binary.Ex3179





namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary


theorem witness3179 : BoundedSquare 11 17 :=
  LiftTwo.bounded 11 17 Ex3179.P 3326 Ex3179.ops (by decide) (by decide) Ex3179.check





end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3179
