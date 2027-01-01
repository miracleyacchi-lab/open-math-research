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
namespace Friedland.Binary.Ex2816
def P : Array Point := #[(1730,25248,49674),(1824,27563,2654),(531,63273,33507),(996,26538,60178),(1606,54386,19878),(1983,31235,23466),(1195,58436,59515),(448,33076,9128),(578,9159,49533),(195,40526,52390),(514,64702,59622),(1091,64408,46215),(1660,39447,59125),(301,20326,6473),(1495,4833,58907),(1742,44826,21640),(967,36688,6600),(725,28454,20723),(1252,41971,59836),(419,63348,36211),(977,29013,56709),(1068,17072,4082),(1649,60193,35960),(1876,921,6113),(1474,55057,26138),(1455,54058,51449),(1369,40978,75),(1254,32348,54268),(1777,21833,15985),(1496,21313,46114),(1783,4128,12522),(1879,37193,14530),(489,52649,63409),(292,52638,35586),(918,5978,5273),(2035,20976,57350),(1041,65404,61135),(1003,7148,19756),(1129,19077,46306),(256,35878,21808),(1669,60441,35409),(417,63167,52392),(1236,35864,38511),(590,29163,6006),(1222,52294,25225),(650,37726,15867),(595,12051,12412),(1683,12238,2161),(1255,64311,43035),(533,31230,4528),(184,44481,49651),(267,57461,9801),(1892,2533,55212),(165,58863,45831),(1891,54353,35429),(1400,25644,54911),(1445,34379,18064),(1069,53191,15434),(1740,14104,58658),(1392,38654,54085),(1946,27488,37991),(564,29529,32287),(1353,42022,65291),(1435,60093,64387),(1625,23421,5399),(665,40160,7560),(997,38475,41298),(687,55384,12477),(498,1063,47939)]
def ops : ℕ := 0xfffffffff001002003008004005fff00600900a00e00700b00c00f01000d01201401501101601301901a01801c01e01701bfff02002502201d01f02102302602702402802a02dfff02b02e02f02902c03203803003103503303603403703a03903c03b03e03d03f040041044043048fff04204504b04704604904a04d05004c04e051052053054fff05704f05505605805905a05b05c06105e05d06005f06306206606406706a06506b06c06906806d06e06f070fff07107407907207607707807507307a07b07dfff07c07e08007f08208308108408608508808908a08708b08e08c09008f09309108d09209409509609809909efff09709a09b0a109d09f0a20a00a50a40a60a70a3fff0a80aa0ac0ab0a90af0ad0ae0b20b10b00b50b40b30b60b90b80ba0b70bb1001041021030bdfff10610110710810910a10c10b10510d11010e11211110ffff11511311411611711911a11811b11e11f11c11d12012312112212412512612712812912a12b0c0fff12d12c13012f12e13713413813113613213513313a13dfff13913b13c13f14114213e14014414314514714614814914c14e14a14b15114d15714f1521540bc153fff15015a15515615815915b15e15c15f161160162163164fff16915d16816516a16616b16e16c16d17116716f17317417017217717517a17617817917d0c1fff18018317b17c17e17f18218118518418718618919018818afff18c18b19419118d19519819319219619a19919e19719b1a219f1a11a01a31a41a81a51a70befff1ac1a61ab1a91aa1ae1ad1af1b21b11b31b61b41b51bafff1bc2021b71b01b81b91c52031bd20020120620420520720920820b20a20f20c20e20d2101be0c3fff1c121121221521321421621721821921f21e22021c2231c221afff21b22122221d22522422622722822a22922b22c22e22f23022d2352312322332341bb0c2236237fff23b0c523823923a23d23f23e24224023c241245fff0c424324624424824724924a24c24d24b24f25225525025624e25325125725425825a2591c70c625bfff25d25f26125e25c26026226426626526326b26826cfff26e26726927126d26f26a27227027327427627827527a27927727c27b27e27d27f2802841c00c7fff28228328128528628728b28c28928d28829228a28e29028ffff29129329829629529429729b29e29929d29f2a02a32a12a62a52a22a42a82a72a92aa1c40c8fff2ab2ac2af2ad2ae2b12b22b32b62b72b02b82b42b52bafff2b92bb2c12bc2bd2be3002c02c22c42c72c830330130730530230430630930830a30b2c51c30c9fff30d30e31030c31531431131230f31331731631831a31efff31931b31f31c32032131d32232332532632432732832932a32b32c32d32e32f3313302c31c80d0fff33333733433233533833633b34133933a33c33d34333e34533f340346fff34234434a34834934b34f34734c34d34e3503513523533543563573582bf1bf0bf35a359fff35b35d35e35535c36136036535f362363364366fff36736836b36a36c36936d36e36f37137437237037537637337a37737837b37c37e3792d01c60d7fff37d37f38038238338638138438a38538d38738838938bfff38e38c38f39539439139339039239639839939739a39b39d39e39f3a03a13a23a33a42c61c90d12d13a63a7fff3a53aa3a93b03ad3a83ab3af3ac3ae3b53b12d2fff2d63b23b33b429a3b63b83b73ba3bb3bd3c23bc3b93c13be4014003bf4024033c02c91cb0cbfff0d21d24043c840640740b40940840a40540e40c40d410fff0d61d041140f41441641241341741841941b41541a41f41c41d42341e4214224253c42d41d10d4427420424426fff42842942a42b42d42c42e43042f432431433434fff43543643743a43843b43943f43c44144343e44544c43d4404424444464483c32d71d40d844b447fff44a44d44f44945044e45345145245445545645745845afff45945b45c45f46145d46045e46346246446b46746546a46646846947346c3d12d51d50d546e46dfff47047446f47247147547747647847a47c479480fff47b47d47e48148247f48448348548648748a48948c48849048b48e49249348d4913c62dc1dc0dc496fff49449d49948f4954984974a54a049f49a49b4a24a1fff49e4a74a44a34a84a64ab4ac4ad4aa4af4b24ae4b04a94b44b64b14b74b34b84ba3c52d31d30d33d04b54bcfff4b94bb4bd4c04c14c34c44c64c54c24c74c84d0fff3c94d14c94d55005044d34d250150250350750850d50650950c50a50e50b4d43d22db1d80dbfff50550f51151251051351651451551b51951751d51851afff51f51c51e52152252052552352652452852952c52f52a52753152b52e53052d4d63d42d81d60dafff18e53353453253553653753853953a53b53c53f53d53efff54154054354554254418f54654854d54754b54954c55154a54e54f5525535544d73d32dd1d70ddfff55855655055555755b55a55c55955f55d56155e560562fff56656356556956756456856a56c56b57256d57057156e57356f57a5745755764ca3c72ca1ca0ca578fff57757b57958057d57c57e58258158457f586583587fff58858958558c58a58b58e58d59059458f59159559259359859759959659b59e4d83d62da1db0e1fff59a59f59d5a05a45a25a35a15a55a85a75a65ab5a95ac5aefff5ad5aa5af5b15b25b35b55b45b05b65b75b85bb5b95bc5c46015bd5c05c24d93d52d91d90d93cafff5ba5c35be5c75bf60060460260360560a6086076065c13d860efff5c860960c60f60b60d61061161461661961261361561b61761a5c54cb3cb2ce1ce0cefff61861c61f5d161e61d620622623621624626628627625fff5c962962a62d62b62f62c62e63263463163663063363563863963763b63d5d24dc3d72e11dd0e2fff63a63e63f63c64864364064164264764464564664964a64bfff64c64d64e65065364f65265465165565965665765865d65a65b65e65c5d44db3d92e01e00e066065f666fff66266466166566766866a66966366e66d66b66c67166ffff67267067367467567867767a67667b67967c67d67e68267f6815c64cc3cc2cc1cc0ccfff6846803da68668368568a68768868969068d68c68b68efff3db68f69169269369469669569d69869969f69a69e6976a66a06a46a36a15d04da3dc2e41e10e4fff6a55d66a26a96a76a86ab6aa6ac6b26b06bc6ad6b36b4fff5da6b16b56bb6b76b66be6b96b86ba6bd6c36c46c16c06c26c56c66c76cb5d84dd3dd2de1da0de6c86cafff1de6d36ce6c96d070570270770070170b7036d1fff6d970470670870a19d71070970c70e70d7127117157137167147187176d25d34de3de2e31e30e35cc5cefff7192cb71a71b71e71c72171d7207257237227245db2e25d5fff72672972772872b73173373272d72c72e73472a7397307356cc5ca4cd3cd2cd1cd0cdfff3e04e06d473673a74073773873b73c74374174273d7444e1fff73e3ce7476d674674874574974a74b74c75174e75074d7528117556d55e14e43e12e51e20e55d95dcfff75375475675775975875e75d75a76175b75c7645e0fff5dd76376076276576676876976a76c76776b76e76d7717707757736d85e24e23e22e61e40e6fff7721e677477c77b7766d77778107787798138148128201e5fff6da77d77e78077a78178378278478878778578978678b81781578a6db5e34e33e42e71e70e778c78d79078e795792791794793fff7988227967997a1816fff7a079779a79b79d7a27a37a97a47b18407a57a68187b07b39018237b26e05f04e53e52f01f00f0fff6ae6dc7a77b67b87bb8078007b580380180b802805808fff7c08046cd8096af80e82181980682981b83080a91190281a81e82a7b76f25f24f03f02f21f20f24f2fff82482582682782b831828833834832839836a11835fff83783a4ce83883b84485083e8428419428438479109048458558517d06f15e44e63f12f11f10f184679e848fff69b84984e84b85385291285485685aa018598586e38577bc86185bfff86586086291484a880a20a10a03a3194087079c69c59c49c39c29c19c09cfff3e65d77b48638647ba87286685e868a04a21905a41a00fff3e35de7b97d1875874871873890913903a32a22a12a02a429008a07c16e45f14f43f22f41f40f46e67c2915876fff9189207d3917878922a14a13a52a51a306f0fff8797c387a7a887b916883906941a43a34a23a15a05a539238817d76e15e54e93e72e91e90e9fff82e5cb4e78858848828919078889249219269439519444f1fff8895cd86988789589392595090894592792a91a90aa459528a27c46e25e64ea3e92ea1ea0eafff86a6e57d286b89288688a8678988a58998a38a48a18a6fff6ea7d68a98b08a889488f87e86f85f84f83f82f81f80fa249538b27c66f35f34f33f32f31f30f3fff7d49548778969569606e7955962a25a74961a72a55a40fff6e99287e28c2932964972946982a54a46a33a26a16a06a759a28d27d86f45f54f53f42f51f50f57acfff7bd7e389793389a9309319669709659639929919907aafff7d58ae7be9a18b498197396895894893492b91b90ba719938b87da6e85e84e83e82e81e80e85f48b58aafff93b93a8b193893793693594794a9c29c194bfff5e78c38d18a797199598397496a95a94c93c92c91c90ca739c38b37c76f65f64f63f62f61f60f63f5fff7dd7c886e89b96c95795ba36a76a44a83a82a81a50fff3ea7ae7e18b69889a88c1a78998a58a48a38a28a18a08a859c88d37dc6f85f84f83f82f81f80f8fff8c09849858c598a980a68975a56a65a64a63a62a61a608ab96b976fff8af986996a80a779a0a57a47a37a27a17a07a6699b89f7c96cf5cf4cf3cf2cf1cf0cf87f88e7e0fff88b8be8b98d88d78d68d58d48e38e28e18d07ccfff8da8c88bc8ac89c88c87c86c85c84c83c82c81c80ca889788e87e86ec5e94ec3ec2ec1ec0ecfff5ec7ab89e8c698798ca98a87a86a95a84a93a92a91a90fff5ea7e58ba8e09c09a5a89a70a69a59a49a35a29a19a09a9798b8c77ad6f55fb4fb3fb2fb1fb0fbfff7ca9949a397a99aa79aa8a94aa6aa5aa4aa3aa2aa1aa0fff95c97c7c599c9c5a96a8aa7aa6aa5aa4aa39a2aa1aa0aaaa9a68e57e66fc5fc4fc3fc2fc1fc0fcfff4be6bf9ac9ab9aa8b79b89679b69b59b49b39b29b19b0fff8c46dd9c64bf9a7997989977969959949939929919909a679b78e67e46f75f74f73f72f71f70f7fff7de7cd7fc7d97e77e97f87f77f67f57f47f37f27f17f0fff7ea7db7cf7bf7af79f78f77f76f75f74f73f72f71f70fa3a9ba8c97f96f95f94f93f92f91f90f9fff6de8d99dc97b9da9799d89d79d69d59d49d39d29d19d06fb8e4fff9c49bc9a499d98d97d96d95d94d93d92d91d90da999db8df7df6df5df4df3df2df1df0df8cb8cafff8dc8db8de8e98f88f78f68f58f48f38f28f18f0fff8e78dd8cd8bd8ad89d88d87d86d85d84d83d82d81d80daa79c78fa7fa6fa5fa4fa3fa2fa1fa0fafff9bd9ca9cc9cba9aad9ad8ad7ad6ad5ad4ad3ad2ad1ad0fff9a99d99999b9aa9a9da8da7da6da5da4da3da2da1da0dadd9c98f97fd6fd5fd4fd3fd2fd1fd0fd8cffffacd8cc7cbacaac9ac8ac7ac6ac5ac4ac3ac2ac1ac08fcfffadc7ce8ceaaca9ca8ca7ca6ca5ca4ca3ca2ca1ca0cacc9cd8ec7ec6ee5ee4ee3ee2ee1ee0ee7fbfffafdafc8fbadaaf9af8af7af6af5af4af3af2af1af0fff7eeadeace8eaaaea9ea8ea7ea6ea5ea4ea3ea2ea1ea0eafa9dd8fd7fe6fe5fe4fe3fe2fe1fe0fefff8ee9ad9ec9bb9ea9e99e89e79e69e59e49e39e29e19e08fefff9de9ce9be9ae99e98e97e96e95e94e93e92e91e90eaad9ed8ed7ed6ed5ed4ed3ed2ed1ed0edfff9fe9fd9fc9fb9fa9f99f89f79f69f59f49f39f29f19f0fff9ee9df9cf9bf9af99f98f97f96f95f94f93f92f91f90fafe9ff8ff7ff6ff5ff4ff3ff2ff1ff0ff8bfabeabdabcfffabaab9ab8ab7ab6ab5ab4ab3ab2ab1ab0afbfffadbacb8bbaaba9ba8ba7ba6ba5ba4ba3ba2ba1ba0babb9eb8eb7eb6eb5eb4eb3eb2eb1eb0ebfffaeeaedaecaebaeaae9ae8ae7ae6ae5ae4ae3ae2ae1ae0afffffadfacfabfaafa9fa8fa7fa6fa5fa4fa3fa2fa1fa0faef9ef8ef7ef6ef5ef4ef3ef2ef1ef0ef
open Friedland.Binary.PivotSteps
def mask := geometric 2816 2967
def z0 : State := (groupRows 2816 43 (row 11 16 16 P) 69 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 2816 mask 227 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 2816 mask 227 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 2816 mask 246 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 2816 mask 246 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 2816 mask 271 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 2816 mask 271 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 2816 mask 304 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 2816 mask 304 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 2816 mask 352 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 2816 mask 352 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 2816 mask 432 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 2816 mask 432 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 2816 mask 598 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 2816 mask 598 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 2816 mask 525 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 2816 mask 525 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 2816 mask 1 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 16 16 69 P 2956 ops=true :=
  PivotSteps.verify_of_pass 11 16 16 69 P 2956 ops (by decide) (by decide)
    (PivotSteps.append 2816 mask 227 2729 z0 z1 step0 (PivotSteps.append 2816 mask 246 2483 z1 z2 step1 (PivotSteps.append 2816 mask 271 2212 z2 z3 step2 (PivotSteps.append 2816 mask 304 1908 z3 z4 step3 (PivotSteps.append 2816 mask 352 1556 z4 z5 step4 (PivotSteps.append 2816 mask 432 1124 z5 z6 step5 (PivotSteps.append 2816 mask 598 526 z6 z7 step6 (PivotSteps.append 2816 mask 525 1 z7 z8 step7 lastStep))))))))
end Friedland.Binary.Ex2816

namespace Friedland.Binary.Ex2548
def P : Array Point := #[(6918,6312,12419),(7293,6891,664),(2122,15819,8377),(3981,6635,15045),(6421,13597,4970),(7929,7809,5867),(4780,14609,14879),(1790,8269,2282),(2309,2290,12384),(777,10132,13098),(2053,16176,14906),(4363,16102,11554),(6638,9862,14782),(1204,5082,1619),(5979,1209,14727),(6968,11207,5410),(3868,9172,1650),(2899,7114,5181),(5005,10493,14959),(1676,15837,9053),(3908,7254,14178),(4271,4268,1021),(6595,15049,8990),(7504,231,1529),(5896,13765,6535),(5819,13515,12863),(5474,10245,19),(5013,8087,13567),(7108,5459,3997),(5983,5329,11529),(7131,1032,3131),(7513,9299,3633),(1955,13163,15853),(1168,13160,8897),(3670,1495,1319),(8137,5244,14338),(4162,16351,15284),(4009,1787,4939),(4516,4770,11577),(1023,8970,5452),(6673,15111,8853),(1665,15792,13098),(4942,8966,9628),(2357,7291,1502),(4885,13074,6307),(2598,9432,3967),(2379,3013,3103),(6730,3060,541),(5020,16078,10759),(2131,7808,1132),(736,11121,12413),(1067,14366,2451),(7565,634,13803),(658,14716,11458),(7562,13589,8858),(5600,6411,13728),(5778,8595,4516),(4275,13298,3859),(6959,3526,14665),(5567,9664,13522),(7781,6872,9498),(2255,7383,8072),(5409,10506,16323),(5737,15024,16097),(6499,5856,1350),(2657,10040,1890)]
def ops : ℕ := 0x3fffffffffffffff00100000200400500600800700900b00a01000d00e01100f00cfff01201301601501701401901a01801d01bfff01f01e01c02002102602302502202402802702902c02a02d02b02f03002e031032033035036fff03703803403903a03c03d03b03e03f042040043fff04404104704504604804b04c04904a05004f05104e05505204d05305405705b05605905806005afff05d05c05e06206106305f064067065066068069fff06d06a06b06f06e07107007407207307507607b07907707c07a07807d07e08007f081085082087084fff0c40c608a0c80c50cb0c70c90ca0cc0ce0cf0d0fff0d10d20cd0d30d40d50d60d90d70db0d80da0dc0dd0df0e00e20e30de0e40e10e50e60e7086fff0ed0e90e80eb0ea0ec0f00ef0f40ee0f10f20f50f3fff0fa0f60f70f80f90fb0fd0fc1000fe1010ff10310510610410210b10810710c10e10f11408efff10910a10d11311011611111211511711a11b119fff11811e11d11f12011c12112212512312412912612712812a12e13312b12d12c13112f132135083fff13913613b13413713813a13d13c13e13f140143141142fff14714514414614a14814914b18818b14e18d18918c15218e19018a18f19119a19215008c193198fff19419519b19619719e19919d19c1a01a4fff1a319f1a11a21ac1a71a51a61a81a91ae1aa1ab1b11af1ad1b01b21b31b41b51b61b71b81540901bafff1b91bd1be1bc1bb1c01bf1c11c21c41c31c8fff1c51ca1c61c71c91cf1cb1cc1cd1ce1d01d11d31d21d41d51d71d91db1dc1d61dd1df1d815108dfff1de1da1e11e21e31e41e61e51e01e71e81e91ea1ebfff1ec1ee1ed1f01f11ef1f21f31f71f51f61fa1f81fd1ff1f91fb1fc2001fe202203205155091fff20120720420820620920b20a20c20d20e21520ffff21921424f21224c24d24e25425025125225525625725325925825b25c25e25a25d25f21014c088fff26026326526626126226426826726926a26b26ffff26d26c27027126e27227327427627527727827e27927a27b27c28227d281280283284216158094fff27f28528629028728828928a28b28c28d28e29228f293291294fff29529c29629829929a29729b29d29e2a02a129f2a32a22a42a52a72a621114d0892aa2a8fff2b62a92b02ab2ae2b42b52b32af2b12b7fff2b22bb2bc2ba2be2bd2c02c12bf2c22c52c32c82c42c72c62c92cb2cd2ca2ce2cc2d021715308ffff2cf2d22d82d32d42d52d12d62d93102dc3122dafff31131531331631731431b31831a31c31932031d32131f31e32332432632532a3272de218156092328322329fff32e33332c32b33232d33132f33a330334fff33633b33533833733c33e33933d33f34034134234434634534334734934b34a2db21a157093fff2dd34834c34e34f34d353350351354352356358fff2df35735935b35535e35a35c35d36036135f36336236436536636936736d36b3682e621b15e09a36a36c36e36ffff37137037237537337437637737837937afff37b37e38038338137d37f38a38238438538738638c38b38d39038939138e2e121c159095388392fff38f39539439839a39639339739939c39d39e39ffff3a03a13d43d63d73d53a43d83da3db3d93dc3dd3df3e23de3e33e03e43a22e822416009c3e13e6fff3e83e53e73ea3e93ef3ed3eb3ec3f03eefff3f13f33f23f63f43f73f83f93fa3f53fc3fb3fd3ff4004034023fe4064084043a32e922216109d407fff40140940d40a40540b40e41041140c40f412fff41341541441641841741c41a41b41d41941e41f42442042142342242742842639b2d721314f08b42f42542bfff42942e43742a42d43043143242c433434fff43843543643a43b43c43943e43d43f44344144244444544944744a44644c3aa2ea22616209efff44844b45144d44f44e452450453454455456459fff45b45745c45a45f45d45e45846046146546846646249849b49949c4a149a4673ab2e022315f09bfff2ac49e49d4a349f4a44a24a54a04a74a84aa4a6ffffff4ab4a94ae4ac4ad2ad4af4b04b74b24b34b64b14b44b5fff4b94b84bb4643ac2e72251650a1fff4bc4ba4bd4be4bf4c44c24c04c74c14c64c84c5fff4c34c94ca4cb4cc4cd4ce4d04d14cf4d34d24d54d94d74d44d84d64dc4da46e3b12ee2291660a24dbfff4dd4de4e34df4e24e54e14e04e44e84e94e6fff4e74ea4eb4ec4ed4f24ef4f14f44f04f34f94ee4f54f64f74fb4f84fa4fd46f3ae2ed22b1670a3fff4fc4fe4ff50050150350250550750a50650850950bfff50d50f51051150e50c51251351551651451851a51751b51951c51e51f4733af2eb22716309f469fff51d52052152452852652b52555f52752a532529463533fff55d55c52c56155e56056256356456a56556656756856d56b52d46c3a82e421d15c098fff56957056c57556e56f572571573574576579578fff57b57757c57e57a57f57d58258058158358562258858458658e58a5895364723b02ec2281640a0fff58f58b58758c59058d591594593595599592596598fff59a59b59c59759d59f5a05a159e5a25a55a45a35a65a75a85a95aa5344703b32f122a1690a55ab5ad5aefff5af5b35b15b25ac5b65b05b75b95b85b55b45bbfff5ba5bf5bc5bd5c25c35c05be5c45c65c95c55c15c75cb5ca52e46a3a62e221e15a096fff5cc5ce4745cd5d05cf5d35d15d75d65d45d55d2fff4715da5e05d95d85db5dc5de5dd5df5e45e25e15e55e35ec5ed5e85e953747a3ad2f222d16a0a6fff5e65e75ee5ea5f76246236205f662162762662cfff62562962a63062e62862f63162d62b63663363463263763863563a5ef5384763b42f022c1680a463c63efff2ef63963b63f64363d640642641644645fff64664a6486476492b964b64e64f65064c64d6516526556546536565fe5354753b22f523116d0a95eb5f4fff6573a565965865a65e65b66165f65d65c5fc3b55f9fff66566066266866466766666a66366966c66b66d67366f5f052f46b3a72e321f15b097fff22e53967467267167566e67767667867067967e53afff67b22067a67c67f68067d68268668168368468568868d6876895f853c47c3b82f423016c0a85fb5fffff68f68e68a6936946916956976906996925f2fff60169669869a6a069e69f6a26a469b6a16a56a36a86a66a76ad5fd53d4773b92f623216e0aafff6aa3b66ac6a96ae6b06af6b16b26b46b36b66b53bafff6b86ba6bb6bc6c06be6e56e76e47006c16ea6e86bf6e66ec6bd60053e47e3bd2f92351710ad6e96eb6f26ee6f36ef6ed6f46f5fff6f66f96f76f0fff6fa6f86fb6fc6fd7036fe70170570270470670770870970a70e6c861354048b3c730323f17b0b7fff69c6c370b70c70f71271a71171471071571c7a8fff7137166b771869d71971d71771e72072271f72372472172572c6c460553b4783bb2f723316f0ab54ffff72672a72872772b72d73173072e72f73486cfff73373553073273873673a73973d73b73c7b67aa73e73f7a97446c96045424793bc2f82341700ac740741742fff68b74374874774a74674b7b874c7b974d6c274f75574e751fff7497547527d37c57b77af75686e7c475068c5c850444037c2b81f413006cfff4805fa7577587627597657667ba7637ab93f7adfff47d60275b7647ac7697b17677ae7b07bd7bb7687b47c67d27706ca60655047f3c830424017c0b86cc76a7be7bcfff7bf7c277e7c77c87cd7c97ca9306d8fff7d47717cb75a7cc7d67d07ee88893e94193295a7e07d577f6cb6075474813bf2fb2371730affff7d85f15447da7de7d97d77ef7e27f188a86d889543fff7e35f37e17e67db7e47f28707f088b7f37f494d89a7f77726d06085414833c02fc2381740b0fff7e754576c7e97e87fc7ff7e581c7f57f6800810fff54878080b7fd81880a7fe7fa7ed7df7d17c37b59338a480476b6d661254e48a3c630223e17a0b6fff78180380d80186f80e6cd81189697994089894cfff6cf87277481e87c88c8a58a78a695c9509429319788c28267846d761555148c3c930524117d0b975efff76d78380980c8178aa8028a88b28d08978b375cfff78681276e80f81a81b8998ac89c88e87187495b8cf8197826ce60a5464823be2fa2361720ae61481f821fff88388282488087f87e87d8fa87b87afff60982582881d8ce8d18c08b48ae89e8908848769778dc8277756d961655248e3ca30624217e0ba48dfff7897767ec81389288d89193494e97a985984fff48476078d82a8c68e282c97c8d49609529449369868fe8447886dc6185544903cc3082441800bcfff8348a98c18358c88c396e8b696c96b96a9699688208758b5fff82989f8d795d97b8ad95e95194393596d8c48377776b95f553146d3a92e522115d0997fb80878cfff80583282d84884784684585284384277afff84a83a8308228148067f87ea7dc7ce7c07b298a8b88567926d260b54a4863c22fe23a1760b2fff60e75d8168388c58ca998989988987994993992fff60c78f82e8508f88df98b97696f96194f9459379958c983975f6da61b5574933cf30b2471830bffff7788d28dd8ba8d697d9a69979a49a39a29a19a0fff8a08bc7738d88f999698c97e9709629539469389a88de8517906e061c5584943d030c2481840c0fff5226ab8e68e58e482b8f089b8ee8ed8ec8eb8eafff8366c58fc5238e08d38c78b78ab89d88f88187395f8ef85478e6db61755348f3cb30724317f0bbfff78a77b7a47857917937a079f79e79d79c79b79afff79478777d76f76175374573772971b70d6ff6f19548f283b7a16dd6195554913cd3092451810bdfff6c68499108bb90e8b990c90b90a9099089079066df853fff8fb8f48e18d98cb8bd8af8a189388587799990f84f78b6c760353f47b3b72f322f16b0a783d83cfff84c84b84e85786486386286186085f85efff85584d83f8318238158077f97eb7dd7cf7c17b39a58fd8667a26de61a5564923ce30a2461820befff8f590090290199a9d19d09cf9ce9cd9cc9cb9cafff8e390d8d58f19a799d98f98197396595794993b9d58ff8657a56e161d5594953d130d2491850c1841fff9c783e7799c49c39c29c19c09bf9be9bd9bc868fff9d477c8409aa99c98e98097296495694893a9c690385a7966d461054c4883c430023c1780b47a3fff9f19f08679d29ed9ec9eb9ea9e99e89e79e6fff7989d69c88589ac99e99098297496695894a93c9ee9118697a66e261e55a4963d230e24a1860c2fff85c8e791e8f391c91b91a91991891791691591486afff9129048f68e88da8cc8be8b08a28948868789ab91f85b7976d360f54b4873c32ff23b1770b3fff92e92d92c92b92a929928927926925924923922fff9209139058f78e98db8cd8bf8b18a38958878799f292f86b7a76e361f55b4973d330f24b1870c38339ba9b99b8fff9b69b59b49b39b29b19b09af9ae9effff9d39c582f9a999b98d97f9719639559479399b791d8597956d160d5494853c12fd2391750b1fff9e49e39e29e19e09df9de9dd9dc9db9da9d99d89f3fff9d79c99bb9ad99f99198397596795994b93d9e592185d7996d561154d4893c530123d1790b5
open Friedland.Binary.PivotSteps
def mask := geometric 2548 2706
def z0 : State := (groupRows 2548 41 (row 13 14 14 P) 66 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 2548 mask 277 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 2548 mask 277 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 2548 mask 308 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 2548 mask 308 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 2548 mask 354 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 2548 mask 354 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 2548 mask 426 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 2548 mask 426 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 2548 mask 563 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 2548 mask 563 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 2548 mask 756 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 2548 mask 756 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 2548 mask 1 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 14 14 66 P 2685 ops=true :=
  PivotSteps.verify_of_pass 13 14 14 66 P 2685 ops (by decide) (by decide)
    (PivotSteps.append 2548 mask 277 2408 z0 z1 step0 (PivotSteps.append 2548 mask 308 2100 z1 z2 step1 (PivotSteps.append 2548 mask 354 1746 z2 z3 step2 (PivotSteps.append 2548 mask 426 1320 z3 z4 step3 (PivotSteps.append 2548 mask 563 757 z4 z5 step4 (PivotSteps.append 2548 mask 756 1 z5 z6 step5 lastStep))))))
end Friedland.Binary.Ex2548

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness2816 : BoundedSquare 11 16 :=
  LiftTwo.bounded 11 16 Ex2816.P 2956 Ex2816.ops (by decide) (by decide) Ex2816.check

theorem witness2548 : BoundedSquare 13 14 :=
  LiftTwo.bounded 13 14 Ex2548.P 2685 Ex2548.ops (by decide) (by decide) Ex2548.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2816
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2548
