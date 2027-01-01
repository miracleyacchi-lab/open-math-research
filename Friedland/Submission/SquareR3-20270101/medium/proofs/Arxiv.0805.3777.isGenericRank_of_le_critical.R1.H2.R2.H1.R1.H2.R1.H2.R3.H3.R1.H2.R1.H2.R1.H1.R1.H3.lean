import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1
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
namespace Friedland.Binary.Ex3888
def P : Array Point := #[(3459,100990,198694),(3647,110251,10613),(1061,253091,134028),(1991,106152,240710),(3211,217541,79512),(3965,124938,93861),(2390,233744,238057),(895,132301,36510),(1155,36634,198130),(389,162102,209559),(1027,258805,238485),(2182,257632,184857),(3319,157786,236498),(602,81304,25891),(2990,19332,235626),(3484,179303,86560),(1934,146752,26399),(1450,113816,82890),(2503,167884,239341),(838,253391,144841),(1954,116050,226836),(2136,68287,16327),(3298,240771,143839),(3752,3681,24451),(2948,220225,104550),(2910,216229,205796),(2737,163910,300),(2507,129389,217072),(3554,87330,63940),(2992,85251,184456),(3566,16511,50088),(3757,148770,58119),(978,210593,253635),(584,210549,142342),(1835,23912,21089),(4069,83901,229399),(2081,261613,244537),(2005,28589,79023),(2258,76308,185221),(512,143509,87229),(3337,241763,141633),(833,252665,209566),(2471,143454,154041),(1179,116652,24021),(2443,209174,100900),(1299,150904,63467),(1190,48201,49648),(3365,48951,8644),(2510,257242,172140),(1066,124920,18111),(368,177924,198602),(534,229841,39204),(3783,10130,220846),(329,235451,183324),(3781,217412,141716),(2800,102576,219642),(2889,137514,72256),(2138,212764,61736),(3480,56414,234630),(2784,154613,216338),(3891,109950,151964),(1128,118113,129147),(2705,168086,261164),(2869,240371,257547),(3250,93682,21594),(1329,160638,30239),(1993,153899,165190),(1374,221533,49907),(996,4250,191756),(1111,30707,184899),(904,97534,208296),(699,87173,111708),(3342,16304,26374),(3208,38367,224218),(2858,57351,11858),(3347,150436,166254),(3728,245504,140037),(2467,178413,19398),(110,32623,166462),(773,158948,217603),(2360,31378,102554),(375,97030,218588),(4017,30421,9540),(2481,5672,51011),(3937,254462,48490)]
def ops : ℕ := 0x1006fff00200400500900a00300700000b00c00800f01200e01001101300d01401501601701801bfff01a01901c01d01e01f02002502902102202702302402602802a02c02d02efff02b03002f03203103603703303403503803a03c03b03903d03f03e04004104204504304704d04404604afff04804b05004904c04f04e05105305205405505605805705afff05905b06005f05d05c06205e06306106606406706506806906a06d06e06b06c07007106f074072fff07607307807507707907b07a07d07c07e08007f081086082083084fff08708a08508808908c08e08f08d08b09009309109209509409909809a09c09e09709609b09d09f0a00a40a1fff0a20a50a30a60aa0a90ab0a70ac0af0ad0a80b10b70b00b20ae0b30b8fff0b40b90bd0b50ba0bb0b60be0c00bc0c20c40bf0c30c70cd0c10c50c60c80ca0cc0cb0c90ce0cffff0d10d00d20d30d50d60d70d80d90dd0db0da0dc0e00de0e10dffff0e30e40e80e60e20e50ea0e70ef0eb0f00ee0f10ed0f20ec0f30f50f714614714814414514a14c14914e0f6fff14d14b15014f15215115415615315715515a15815915b15c15e15d15f164fff16016116216316a16516816616916b16c16716d16f16e17017117417517217317617717b1790f917817a17cfff18017e17d17f18118318418218618718818518918dfff18c18a18b18e19018f19119219419519819719619c19a19d19b19919f1931a31a01a11a419e1a21a81a50fdfff1a91aa1a71a61ab1b01ac1ad1ae1b21b11af1b61b51b31b71b4fff1b81b91bc1ba1bd1bb1be1c21bf1c01c31c11c51c81c61c41c71c91ca1cb1cc1d31cd1ce1d01cf1d51d20fcfff1d61d11d41d81da1d91db1dc1de1dd1e11e01d71df1e61e31e2fff1e71e41e81ea1e51e91ec1ed1ee1eb1ef1f41f01f11f21f51f31f61f71fb1f81fa1f91ff1fc1fe1fd2030f4200202204201fff20520720820b20920620a20d20c20e20f210211213212fff21921421521621721c22021a21f22121b21d21e22222322422622522722822922b22e22f23122a0fefff22c23223023323423923623523723828828d23a28928b29028a23b28cfff28f28e29229329429129629929729829529a29b2a129d29c29e29f2a02a32a62a42a52a22aa2471032a82a72acfff2af2ae2ab2a92b02b12ad2b32b22b62b52b72b42b82bd2ba2b92befff2bb2c42bf2c02bc2c12c22c32c52c72c82c92c62cd2cf2cc2d02cb2ca2ce2d12d52d223c0f82d4fff2d72d32d62da2d92d82df2dc2db2dd2de2e12e02e42e22e32e7fff2e52e62ea2e82e92ec2ed2eb2ee2f42f02f12f22f92ef2f32f62f52f72f82fa2fb2fc3002fd2fe2410fffff2ff30130330530230430730630c30830930b30e30f30a31531430dfff31031131631231b31331931831731f31a31e31c31d32132032232332532432632b32832732932a240101fff32c32e32d33133032f33433333633233533833733933d33b33a33c33f33efff34434034234634334134934534734834a34f34e34b350351353352358354359356355357242104fff35a35b36135e36035f36336436236b36636836936a36f36736c36536d36e375370fff37437637237337937737a37b37837e37d37f37c3813803873cc3ce3843cf3d137122d0e93d03cdfff3d23d33d43d53d73d63d83d93dc3da3db3e03dd3e13dffff3de3e53e23e63e33e73e83e43e93f23ea3eb3ed3f13ec3f03ee3f53f63f33fa3ef3f43f83fc3fb38223d0fafff4003f93fd3fe4013ff3f740340240440540740840640a40b409fff40d40c40e41040f41341141641541b41241941441742241c41a41841f42041d42141e424427423385243107425428426fff42942b42d42a42c42e42f43043243343143443543afff43743843643b43943c43d43e44144244444344643f44544744944844a44044e44b44f44d44c451386244100452450454fff45345545645845745945a45c45d45e45f46045b461463fff46446546246646846a46d46946b46746e46c47047246f47147347447547747947847b47a47c388245109fff47647d48147e48047f48248448348548648748948848b48a48ffff48c48e49149049348d49449249a49749549d49649949b49849e4a249f4a149c4a34a44a64a74a9389249105fff4ac4a54ab4ae4a84b04ad4af4b14aa4b24b94b44b34be4b54b8fff4ba4b74bc4bb4b64c04bd4c14c24c64c94c34bf5104c44c54c84ca5125135145155165195174cc38c24810e511fff51a51c51e51b51d51852251f52052652152352452552752852cfff52952b52a53152e52d52f53053353653253553453753853953b53a53e54053c54153f53d4ce38a246102fff54254354854454654754554d54c54b54954a54f55154e555552556fff55355055a55855755455955c55b56155d55f55e56356056256456756856656956a56b5654cb38b24a106fff56c56d56f56e57557157057357257457657757957857a57c57ffff57b57d57e58358058158458558758258658858958a58b58c58d58f58e5905915945925935984cf39725310ffff38d59559659759b59959c59a5a159d59f5a059e5a35a25a45a538e5a7fff5a85ab5a65aa5a95ac5af5ae5ad5b15b25b35b55b05b85b45b65b75bb5b95bc5ba5be4cd38f24b1105c05bffff5bd2525c35c15c95c45c25c65c55cb5c85ca5c75d15d0fff24d5ce5cf5cd5cc5d35d65d55d45d25d95d75da5db5d85dd5dc5de5df5e35e15e05e25e55e64d13912541115e7fff5e85e95eb5ea5ee5ec5ef5ed5f05f85f15f45f25f35f55f6fff5f75fa5f95fd5fb5fc5fe5ff60060160260660360560760960a60460c60d65465760e6566084d039024c108fff65560f65865b65965c66165f65a66365d66066565e662664668666fff66a66766b66966c66e66d66f67067467167667767367567267967b67a67867d67c67e6114d2396256112fff25567f68068168368568268868468768968668c68a68b68d690fff69168e69223e68f69469769569669869369969b69a69d69f69e69c6a16a06a36a26a46a56104d3399259115fff6a66a86a96a76ac6aa6ab6ae6b06b16ad6b26af6b36b66b46bcfff6b86b56be6b76b96c06bb6ba6bf6c16bd6c26c46c66c76c56c36c86cc6c96ce6cb6d26cf6124d439a25b117fff6ca6d36d06d16cd6d66d46d76d56d86d96e56da6dc6dd6db6df6e66de6e06e1fff6e26e76e36e46ea6eb6e86ec6ed6e96f16ee6ef6f06f26f46f66f86f56fa60b4c738323f0fb6f3613fff6fb6f76fd6fc6f96fe6ff700701702703704705707706fff61470970870a70d70c70b70e71170f71071871371271471671a71571971b71d71c71e7206154db39b257113fff71f72572372172272472672772b72973572c72e72a72f730732fff73372d73473173673773973c73b73873a73d74073f73e74274174374474574674874974a6164dc39825d1194da74b747fff75175075279d75375479875579979a79b75679e79c4e1fff79f7a17577a07a47a27a37a57a67ad7a87a77a97aa7ab7b37ac7ae7af7b07b47b17596174e039c258114fff39d4de7b57b27b67b77b87bc7ba7b97bf7bb7be7c27bd7c07c1fff3a14dd7c67c37c77c57c47c87cb7cc7cd7d17ca7c97ce7cf7d57d37d77d47d27d07d675a6204df39e25a11675c7d87d97dafff7dd7e67db7dc7de7df7e17e27e07e57e37e87ea7587e4fff7e77e97ed7eb7ef7ec7f07f17ee7f27f37f57f77f67f87f47f97fb7fa8017fc75b61e4e439f25c11874c7fdfff7647fe7ff80680080280380480580980780a80881080b80d762fff80c74d80e81180f81381781281581681a81481881b81f81981c82081d81e8217656224e33a225e11a822823fff82682782482582882a82982b82c82d82f82e830831832fff83483583383683883983a83784283b83c83f84084384584684183e84483d84984a84876361f4e23a026011c766fff84784c84b85084d85185284e84f85385485585a85685d857fff76b85885985f85b85e86185c86286386086486686586b86886787086f86a86d8698727676234e53a626211e62486e871fff87387487887587987687787a87c87d87e87f88287b880fff62188188488388588788688a88988888b88c88d88e88f8de8dd8e18908df8e089176a6274ed3a9265121fff8948958e28e38dc8e48e58e68e78e88e98ea8ec8eb8ed8f08effff8978a68ee8f18f38f28f48f58f88f68fa8f78f98fe8fb8fc8fd9009029019038ff8967686264e63a4264120fff34c71790490890690f90790b90590990a90c91291191a90d90efff76c91091391891591434d91991691b91791d91c92091e91f92292392192592892789f76f62b4e73a325f11bfff92692492c92b92a92d92993293192e93093693592f937933934fff93994193e93893a93d93b93f93c94094494394294594694894994a94794d95094b89976e6254e83ac26812489afff94c89d95194f94e95395295495595895695a95795995c95dfff8a795f95b89296196296396095e96596496696896996796a96d96b96c96e9709718a977162c4e93a526111dfff96f97397597497797297897689e97b97a97997c97d97e9859808abfff97f98198398298498698898998c98b98798e98a98d99098f9919929959969948a876d6284ea3a8267123618fff89389899399b99899799a99d9a199c99f9999a09a29a49a88ae6299abfff8ac9a39a69a59a99aa9ac9ad9a79b49ae9b19b29b39b99b69bd9b89b589b75d6194d839425010cfff9bb9bc9b78b09ba9bf9c19c29c99c09be9c79ca9c69cb9cd9cffff8b29c89cc9ce9c39d09d29d19d39d59d49d69d99d89da9dc9db9dd9df9dea209e18aa7706304f13ab269125fff9eba22a21a259eca23a26a27a28a2aa24a2ca2ea2da29a2ba32a2ffff9f0a30a34a33a35a37a39a38a36a3da3aa3ba40a3ca3fa41a44a3ea47a429ea8b477462a4ec3ad26a1269e0a459e2fff9e4a48a46a4aa4ba4da49a4ea4ca51a4fa50a56a539e39e8a57fffa58a54a5299ea59a5ca5aa5ba5da5ea5fa61a60a66a63a62a68a659e589c75e61a4d639224e10afffa69a6c62ea64a6aa6fa6da6ea6ba73a72a74a70a71a78a7aa75fff62da77a76a7fa7ba7ca7da7ea82a84a80a81a83a86a87a88a85a89a8aa8ca8f9ed8ad7696324ee3aa266122fff9ef9eea8da90a92a93a8ea94a91a96a97a9ba95a98a99a9aaa0fff9f29f1aa1a9caa2aa3aa6a9ea9fab3aa7aa4aa8aa5aa9aaeaaaaabaacaadab09f48b87756445003ae278134ab1ab4fff3bc9f5ab7ab2ab5ab9abaab6abcab8abbac2abdac0ac3fff9f8abeac4ac6ac535dac7abfaceac8acaaccacbac9ad1acfb64ad5ad0ad2acd9f68b97796335023be27a1368a28a4fffad64d5ad8ad4ad9ad7adbadeaddadfadcae2ae7adaae08cc4ef8bbfffae4ae6ae8ae9ae3aeaaebaecaedaeeaf0aefaf1af3af2af8b8baf99e68a075f61b4d739324f10bfff63577a9fcafeb01afbafab66b0ab65b67b0bb0cb77b69b9ab6c777fffb0d61cb689f7b6ab6bb6db6eb6fb79b71b70b9bb89b74b76b78b7bb9db0ea038bd7726364f33af26b1278b18b3fffaf5b7db7aafcb83b7eaffb7cb82b7fb81b80b86b88b8a8bcfff8b5b10b0fb8dafdb8cb8eb8fb90b98b91b92b95ca8b9ccadb9ecbab9fb11a008be77b6314f03b026c128fffb034f2b93ae1ba0b949f3ba1ba2ba3ba4ba5ba6bacba7badccc4f4fff9fdb13baab14baebafbb0bb2bb1bb3bb4bb5bb6bbcbbfcabbb7bd3bb9b1c9fe8ba7766374f53b126d129b12b1db2fbbebc0bc2bb8bc3bc1fffbe3bc5bc4bcbcbdd14cbbdecfffb15bc6b17bc9b00bcebc7bc8caabd5bd0ccfbd1dede11dfeccedeed15be4b1ea108ce7886465033bf27b137fff9c4a02bd2bd7bd4bdabd6bd8bdbcaecd1cd0e02cdee00dffe34fffbcabe29e7bdd9c5be6be9bdcbe5be8cacbe7beabf5bebcbcca9bedce1beeb30a0e8ca7866424fe3ba27613278afffbf2cafbf6cb0cdfc3ccb2befce0ce2cb1e10cf0e12e35e22fffbf4bfa760bf7bfbbecc06bf9cbecd2ce4ce5e36e23df0e01defe37cf4c07b2ea0f8cb7876434ff3bb277133c0baf6bf8fff9afc09c08c0dce7c2ac0cc2bcf2e38e5be24e46e47bfea01c18b1fc1ac3dfffc1cc0ec2cce8cd3e48e3ae25e13e04df2e58cf3c31af49b086c7285e44a035c2180d4fff6388afb16bd9be0b18bfcc0fc0ac19c11c12c1dc23cc1cbfcc4fff6348b6b20b31ce3c1bc2dc1eccdcf1e5ae4ae39e14e15e03df1cc2cd4c4eb21a128cf78c6475043c027c138a04b24cc0d17fffd18d1ab32cf5c10d16e27e4be6ee5ee6ce59e6aa13fffce6b37c2fb02cc3cf6d07d3dcf8e5ce4ce3be28e17e05df3e6bd19c21b429ff8bf77f6394f73b326f12bfffc228a177cc30c1fc35cd6cfad1ccf7d2bd61d1dd29d28d27d2678bfffc138a3bffd80c34c2ed2cd38d2ad1bd02cfcceacd5cc6cb4e5fd5cc32b22a088c077863b4f83b427012cfffc0077db35c01c3fc20c24bfdc3ec43c42c44c40c41c49c50c4ffff780b33c47c58c46c36c29c16c05bf3be1bcfbbdbabb99b87b75e16d3ac62b36a118cd7896455013bd279135fffb34d39d3bc48d2dd3ea05d3fd3ce29e94e5de26e71e90e8fe8efffa07d04b43c60d1ed40d4ad2ed4ce6de60e4ee3ce2ae18e06df4e95d5ec72b38a148d178d6485053c127d139b06fffb19b44c33d06c3bd05cf9d4dd4bd4ed73d72d71d70d6fd6eb04fffb3ac4cb1ad81c54d5dd4fd42d30d20d03cfdcebcd9cc7cb5e91d76c73b40a068c277e63a4f63b226e12a8d0c55c4dfffd0fcd8c51d0cd08d0ad09d0ed82d2fd33da6da5da4fff8c1c64c74c45d84d75d60d50d44d32d22d10cfececcdacc8cb6e92da8c52b25a168d278e64a5063c227e13a649fffb3db26c04c37d46d0bd21e6fe96e70ea5ea4e49ea2ea1ea0fff63cb08b41c56d66d8ac61e98d78e74e62e50e3ee2ce1ae08df6ea7daec76b3ca188d479064c5083c428013cfffc63d62d63c67d68d5fe86d51e72e83e82e81e80e7fe7ee7de7cc75d45d52fffc53d64d7bea3e97d83e73e61e4fe3de2be19e07df5e84da7c65b279e98a576161d4d939525110dc17c28b45fffc25c5ec59c7cc7bc7ac79c78c77c88c87c86c85c84b2afffc7ec6ac5cc4ac38c26c14c02bf0bdebccbbaba8b96b84b72eaad54c8eb4aa0a8c378263e4fa3b627212efff8c6b05c3ac68d65d6aebcea9ea8eb9ea6eb7eb6eb5eb4eb3eb2fff8c4b47c5ac89da9d87eabe93e87e75e63e4de3fe2de1be09df7ebbd69c69b07a158d779364f50b3c728313ffffb28d74d85d56d7ae99eceeb8eccecbecaec9ec8ec7ec6ec5ec4fffd34d58b23d7cdabebaeace9ae88e76e64e51e40e2ee1ce0adf8ed0d88c8bb48a1c8d879465050c3c8284140fff74e9d7d8ed8dd8cc57d9cd41d9ad99d98d97d96d95d94d93d92fffc669f9dac74fd89d77d67d53d43d31d1fd0dcfbce9cd7cc5cb3e85d9bc8cb46a178d378f64b5073c327f13bfffb3eb2bb60b39b49b4bb5cb5bb5ab59b58b57b56b55b54b53b52fffb4cb3bb2db1bb09af7ae5ad3ac1aafa9da8ba79a67a55a43a31e52d9ec6bb5da198d579164d5093c528113dfff9fac7ddc4d57dc2d55dc0dbfdbedbddbcdbbdbadb9db8db7db6a1bc8afffdaada0d86d7dd6bd59d47d35d23d11cffcedcdbcc9cb7ebddc3c83b3f9fb8b777362f4eb3a726311fc6dc6cfffc80c7fc82c8fca0c9fc9ec9dc9cc9bc9ac99c98c97c96fffc8dc81c6fc5dc4bc39c27c15c03bf1bdfbcdbbbba9b97b85b73ecddadca2b5ea1a8d679264e50a3c628213efffda1db0db2db1ebef05f04f03f02f01f00effefeefdefcefbefafffd8bdc1d79d9decfec1eafe9de8be79e67e55e43e31e1fe0ddfbf09dafca1b61a1d8d979565150d3c9285141c71fffef7c6eb29ef4ef3ef2ef1ef0eefeeeeedeeceebeeaee9ee8ca4ffff08b2cc70ed2ec0eaee9ce8ae78e66e54e42e30e1ee0cdfaef6db3c92b4ea0c8c87846404fc3b8274130b5fffff2df2cca3f06f29f28f27f26f25f24f23f22f21f20f1ff1efffb50f0aef8c90ed4ec2eb0e9ee8ce7ae68e56e44e32e20e0edfcf2adc5ca5b62a1e8da79665250e3ca286142fffc94d8fdd6d9fdd4dd3dd2dd1dd0dcfdcedcddccdcbdcadc9dc8ca6fffdc6db4da2d90d7ed6cd5ad48d36d24d12d00ceecdcccacb8ed3dd7c93b4fa0b8c778363f4fb3b727312ffffdeade9de8de7de6de5de4de3de2de1de0ddfddedddddcddbddafffdd8dc7db5da3d91d7fd6dd5bd49d37d25d13d01cefcddccbcb9f2edebca7b63a1f8db79765350f3cb287143c5fee6ee5ee4fffee2ee1ee0edfedeeddedcedbedaed9ed8ed7ed6f2bffff07ef5c5bed1ebfeade9be89e77e65e53e41e2fe1de0bdf9ee3dd5c91b4da098c578163d4f93b527112dffff1cf1bf1af19f18f17f16f15f14f13f12f11f10f0ff0ef0df0cf2fffff0bef9ee7ed5ec3eb1e9fe8de7be69e57e45e33e21e0fdfdf1ddd9c95b51a0d8c97856414fd3b9275131
open Friedland.Binary.PivotSteps
def mask := geometric 3888 4080
def z0 : State := (groupRows 3888 48 (row 12 18 18 P) 85 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3888 mask 119 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3888 mask 119 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3888 mask 123 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3888 mask 123 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3888 mask 127 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3888 mask 127 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3888 mask 131 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3888 mask 131 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3888 mask 136 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3888 mask 136 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3888 mask 142 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3888 mask 142 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3888 mask 148 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3888 mask 148 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3888 mask 155 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3888 mask 155 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3888 mask 163 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3888 mask 163 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3888 mask 172 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3888 mask 172 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3888 mask 184 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3888 mask 184 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 3888 mask 197 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 3888 mask 197 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 3888 mask 215 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 3888 mask 215 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 3888 mask 237 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 3888 mask 237 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 3888 mask 268 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 3888 mask 268 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 3888 mask 315 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 3888 mask 315 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 3888 mask 396 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 3888 mask 396 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 3888 mask 586 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 3888 mask 586 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3888 mask 243 z18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 18 18 85 P 4057 ops=true :=
  PivotSteps.verify_of_pass 12 18 18 85 P 4057 ops (by decide) (by decide)
    (PivotSteps.append 3888 mask 119 3938 z0 z1 step0 (PivotSteps.append 3888 mask 123 3815 z1 z2 step1 (PivotSteps.append 3888 mask 127 3688 z2 z3 step2 (PivotSteps.append 3888 mask 131 3557 z3 z4 step3 (PivotSteps.append 3888 mask 136 3421 z4 z5 step4 (PivotSteps.append 3888 mask 142 3279 z5 z6 step5 (PivotSteps.append 3888 mask 148 3131 z6 z7 step6 (PivotSteps.append 3888 mask 155 2976 z7 z8 step7 (PivotSteps.append 3888 mask 163 2813 z8 z9 step8 (PivotSteps.append 3888 mask 172 2641 z9 z10 step9 (PivotSteps.append 3888 mask 184 2457 z10 z11 step10 (PivotSteps.append 3888 mask 197 2260 z11 z12 step11 (PivotSteps.append 3888 mask 215 2045 z12 z13 step12 (PivotSteps.append 3888 mask 237 1808 z13 z14 step13 (PivotSteps.append 3888 mask 268 1540 z14 z15 step14 (PivotSteps.append 3888 mask 315 1225 z15 z16 step15 (PivotSteps.append 3888 mask 396 829 z16 z17 step16 (PivotSteps.append 3888 mask 586 243 z17 z18 step17 lastStep))))))))))))))))))
end Friedland.Binary.Ex3888







namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness3888 : BoundedSquare 12 18 :=
  LiftTwo.bounded 12 18 Ex3888.P 4057 Ex3888.ops (by decide) (by decide) Ex3888.check







end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3888
