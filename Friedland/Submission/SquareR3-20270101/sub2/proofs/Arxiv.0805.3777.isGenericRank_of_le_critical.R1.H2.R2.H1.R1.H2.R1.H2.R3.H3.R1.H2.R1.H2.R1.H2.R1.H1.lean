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

theorem witness2028 : BoundedSquare 12 13 :=
  LiftTwo.bounded 12 13 Ex2028.P 2145 Ex2028.ops (by decide) (by decide) Ex2028.check

theorem witness1690 : BoundedSquare 10 13 :=
  LiftTwo.bounded 10 13 Ex1690.P 1793 Ex1690.ops (by decide) (by decide) Ex1690.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2028
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1690
