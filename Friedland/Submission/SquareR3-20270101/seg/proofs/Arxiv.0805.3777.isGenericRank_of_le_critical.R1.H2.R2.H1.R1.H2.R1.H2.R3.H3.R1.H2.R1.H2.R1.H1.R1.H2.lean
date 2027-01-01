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
namespace Friedland.Binary.Ex2890
def P : Array Point := #[(138,74607,111075),(822,100110,8272),(262,15456,64938),(780,58916,61899),(668,49757,103380),(215,12303,63945),(30,117089,109546),(400,56724,79619),(781,100553,277),(713,58378,34909),(739,105097,29985),(606,123899,13400),(924,41607,4010),(23,3336,85138),(555,1207,123097),(903,49966,89979),(222,127015,55328),(744,3807,69158),(228,100100,57395),(962,64988,72465),(239,45312,30261),(694,28677,99739),(471,124813,37983),(949,2817,54550),(858,120098,72936),(945,84187,13108),(191,82491,130095),(742,112715,38849),(124,97406,43608),(918,94567,127567),(729,65641,122742),(991,55327,66548),(850,119300,87859),(195,39764,37246),(602,127593,115669),(512,110913,123328),(518,51558,77202),(874,4526,62945),(249,97483,104518),(414,54305,87130),(178,48120,71933),(904,92149,101691),(691,96760,49114),(89,57536,87001),(521,14147,102033),(168,68281,110095),(403,48566,64186),(751,3877,61515),(45,40440,92194),(869,128869,80585),(608,75783,51590),(663,22329,22098),(515,29746,128723),(13,100995,26152),(553,120598,112760),(562,30432,53013),(527,45066,124842),(868,75733,46305),(471,119244,35295),(676,71827,79816),(981,95604,749),(393,102716,112323),(841,125128,116154),(961,97060,67175),(829,16941,67985),(797,73579,26934),(437,124482,7357),(493,114034,47807),(584,72667,26194)]
def ops : ℕ := 0x2ffffffffffff00000300400100600500700a008fff00b00900d01000f00e00c01101201401301701501601901a01801c01b01d01e02102201f020025023fff02402602702802c02a02902b02e03102f02d032034033fff03503803003903703603d03e03a03c03f03b04004104204304404504804604704904b04d04e04a04c05005104ffff05205505305805405605905a05705d05c05efff05f06105b06206306006406606506806d06706906c06a07106b07006e06f07307407507207707607907afff07c07807b07d07f07e08008108308408608b082085fff08c08808908708f08a08d09009109409209508e09609709809909a09309c09b09d09f09e0a00a1fff0a40a50a30a60a70a20a80aa0a90ac0ad0ab0ae0b10b00b20af0b5fff0b40b80b60b70b30bb0b90bc0be0bf0bd0c00c10c20c50c60ce0c30c40cc0cd0cf0c70d1fff0d00d20d40d50d60d30d70da0d80d90dc0dd1210de0e30dffff0e01221240e112612312712812512b12912a12c13012f13212d12e13113313513613413a1370e2fff13913f13c13d13813b13e141140143142147145146144148fff14c14915014a14b14d14e14f15315115215415815615915515715a15b15c15e15f16016115d0e6fff16316216416616716516a16b16816916d16c16e16f170172fff17117317417517617817917717b17d17a17c17f17e18118018218318518418718618918a18c0e418e18818b18d19018f191fff19219419519819319619719919afff19b19c19d19e19f1a01a21a11a41a31a61ab1a81a71a51a91aa1ac1b11b21ae1ad1af1b01b30e5fff1b41b51b71b81b61b91be1bb1bd1bc1c01ba1c21bf1c11c3fff1c41c81ca1c61c51c91c71cb1cd1cc1d11d01ce1d21cf1d71d31d41d51d81dc1da1dd1e01d60e91defff1df1e5fff1e11e21ed1e31e61e71e41ee1e81f01f11effff1f21f3fff1f41f51f61f71f81fb1fd1f91fe2032002011fa2042062021ff20a2472432442050ef0f2fff20724524224624824a24925024d25124b25524c252253fff0e824e25425624f25725925c25825b25a25f25e26226326425d2602662612652672682692090eefff26d26a26b26e27326c26f27027127227427527627727827927bfff27e27c27d28128227a27f28328928528628028828728a28428e28b28c28f29029128d20b0ea292fff29329429529629c2972a029929829a29b29f2a129e2a429d2a3fff2a22a62a92a52a72ab2a82aa2ac2af2b32b02ae2b42b12b92b22b52ad2b62b72bb20c0f1fff2b820f2bd2bc2c02ba2c22be2bf2c12c72c32c82c52cb2c4fff2c62cd2ca2ce2cc1d92c92d12cf2d42d02d22d52d32d72de2d62db2d82dc2e02dd2df2e42110eb2e22e5fff2e12e32eb2e72e62ef2ec2e82ea2f12e92ee2f32edfff2f02f62f22f42f82f52f72f92fa3012fe2fb2fd2ff3033043053023083003063123073142150f3fff30e31031321031631130f31a31531731831c31932231f321212320fff32332632432532732833433032c36436333236d36536636736b36836936a36c3312130f536f373fff37236e37437137037537737637837b37937c37d37f38037afff38137e38638338238438538738838b38a38d38939038c38f38e3923913943963332190f0398fff39539339739939c39b39d39a39e39f3a43a03a13a23a6fff3a33a83a53a93a73aa3ad3ab3ae3b13af3ac3b23b33b43b03b53b63b73b93ba3bb3c03352170f6fff3b83bd3bc3be3c63c33bf3c23c13c73c43c93c53cd3cc3c8fff3cb3ca3cf3ce3d03d13d23d33d43dc3d73d53d63d93da3db3de3e03e13dd3df3e23e432a2140f7fff3e73e53d83e83e33e63e93ea3eb3ec3ee3ed3f13f23f03ef3f3fff3f83f43fc3f53f63ff3fb3f74003fd4044013fe40240b40340740840640540940a3372240f42dafff3f94103fa40d41140c40e41440f41241341541741641841e42341942141afff41f4202d942242743042542f43443143243343543643743943c4263091e90c8216fff43d43843b43f43a441442440445444443452484485489487fff21848848e44844649148648a48f48d48b49748c49049249849949549649a49b44b33621d0f8fff4a349d49c49e4a04a14ac49f4a64a24a74a84aa4a94ae4abfff4b04ad4af4b24b94b14ba4b74bb4c04b34bd4be4b44b84bc4c14c24bf4c44c34c844733821c0fbfff44944c4c94ce4c54ca4cd4cb4cf4d04cc4d34d14d44d24d64514534dafff4d54dd4db4d94dc4e04de4df4e14e24e44e34e54e74eb4ee4ea4e64ec44e32f20e0edfff4f24ed4f04ef4f14f54f34f44f64f74fb4f84fd4ff5025004fcfff5015054fe50350450750650c50850d50951050e51151d50f51351251551451a45533c21b0fa33efff51851e51f52052852352252152751652f52452552652efff52a33a53052953753253453853a55153153555092a5535735a65555545565a755945633921e0fdfff4545525a55a85175ac5af5a95ab5aa5ad5b35ae5b05b65b1fff4575195b75575b85b25b45b55b95bd5bb5ba5bc5be5c15bf5c05c25c65c35c855a4593412200fffff45b5c55c95c45c75cb5ca5cd5ce5cc5d05d15cf5d25d55d445afff5d65d35d75d85d95dd5da5dc5db5e05de5df5e35e25e45e55e15e65e95eb56145c33b21a0f9fff5ea4295e75e85ec5ed5ef5ee5f25f05f35f65fa5f15f85f75fbfff5f45fc5f542a5f95fd6015fe5ff60060260460560360860760660b60960a56246233d225103fff55d53360c60d60e61260f610614616611618615613617619fff53656361a61c61b61e62661d62162062362462261f62562862b62962762d62e57245d342221100630fff62c63162a62f63263663363963563863463763a63b63c63d63e63f642fff64564364064164764964664864a64e65064464d64f64b65164c55843e31d1fc0dbfff34565265465365a65565665865965d65b65c66066266466133ffff66366567367165e66767867267567667467967a67767b67c67d6c66c868556546b34a229108fff6806ca6cd6c76cc6c96cb67e6ce6d06cf6d16d26d36d46dbfff6d76d66d86d96da6576dd6de6df6dc6e26e06e990c6e16e36e49086e76e568257445f343222101fff6e86eb31b6ea6ed6ec6f06ef6ee6f29096f16f56f392b6f4fff6f66f86fd31e6f96fb6fa6fc6fe7007026ff70370170470970570670770b6865644583562350fc70dfff57658767f70a68370c70e71070f715713716711717712539fff68756668171871471a71b71c71e71f72072372772272172493c71d72668457845e346228104fff72841b72572c72972d72e73172f73273073373473573673afff73773873973c73e41c73d74074174374274474574673f74874796e74974a68d55b460349231110fff74f75574b56774d74e75075175475675275375b75775c759758fff76056875a75f76276376176576476676776976a76876c90b90a771770689575464347226105fff56969968a69a77477272b77577377879393f7e791b90d92cfff56a6936887766667797ec91991a91c7817e994d92d95e93b93d96f7f8777694585474352232111fff55c69568f78746777a7ea78377c7eb7e87ee90e7f198091dfff46357769279266a7827957ef7ed9217f27fa7fd92f91e90f9319507f978569658447535323311275efff78476d76b77b79479678978879878679979c7977b579dfff7a47a579a7a078e77f76e75d74c73b72a7197086f76e66d592e97282d7a76a558346a34b22a109450fff32b7fc68b77e80979b7fe7ff79f91f93094e95f9a295dfff6977b632d80b4247a681a81c82b94082e94f94193492091091194c83e7b469c57b473354236114fff79e69b7a17b87fb8027a38007a980a80380c80d82f82c83cfff7a86987ab7b980e83276f81080f81183383081b8128017f09329518347ba6a658846c3592381156b73577aefff81f6b583183d81d81e92283f91293e835a3b942fff6a869d7ac81330a82083684284097084384484693692591493397384e7bb6ba58946835c23b117fff7d68147b794585184584d7bc85e94492395496084f991961fff7c67be84185078b8618629439819749529929479639a3a2b9b39b48557d76b655e476355234113669fff78a86395566b85f91386491596297897f982a4ca5da298236a969e7c7871fff8609679839949b69a59c49f7a4fa3ca2da5e9c788278c66c53b42830c1eb0ca7d8fff8529269699249569719759649859779d89849d69d5987fff7c593586f9469668a295796898697a9659539489379279169889938667da6b856f477358237116fff7c07c285469f9388477bd95897697998aa8298b9f8a7fa3a7d96a1fff7cb87278d87387496a98c97b98995a949a3ea40a2aa4d9a18807c16a357946134021f0fe7a2466fff6ac6a48588538568578658688708758b68b587687a479fff6b96907dc86788188387986c85b84a8398248178067f5a4b97c8877c86a7586465344223102fff8787af8939597bf98d996877990a2f997a5c9a7a51a6ea6d828fff7c37aa8918a39959b79a69fa9a4a7e9fba61a50a3fa2ea719d98b37cc6ab58a4693482271067c4fff87d6a06bb8258848698228218db8da8948d88d78a58d5fff7c96a268e8b48a489288587b86a8598488378268158047f3a60a1c8d67db6bc57c47835b23a119fff66f42b8a67909c38a89c59a99c8a62a72a939c6a6fa73a8447c6ae8b77ca9f9fff8959b599aa1b9d7a81a70a5fa4ea3da2ca809c98a778f66e52b42c30b1ea0c97cdfff88e47a89d88b88a8968888ba8868978ab8e98b88b98bdfff7cf8d944d8bb8af89988987c86b85a8498388278168057f4a94a1d8ea7dd6bf56c47d36124011afff8be9a88de99c57d9ad9d48dd9dba8fab6ab5ab4a91ab2ab18dcfff57e8bc9f68ae96b9b299ea18a96a83a74a63a52a41a30ab79de8e67d16b058d46e34d22c10bfff89889a77d99d99b89b999998aa7a90aa5aa4a92aa2aa1aa07e08e18eb8bfa009ccfff9ababba22a99a85a77a66a55a44a33aaa9bc89f78065f53c41d2fc1db0bafff42d54d54c54b54a54954854754654554454354254154053f48258c58156d55ffff53d52c51b50a4f94e84d74c64b54a4493aa39ce8a979167054e42e30d1ec0cb9fc8dfa0489e9e0fffa889fd8aaab3ad9ad8ad7ad6ad5ad4ad389cfff8e09aa9dd8ada199bbabaaa6a98a87a76a65a54a43a32adc9ff8e77ce6ad58b46d34c22b10a88c8c18e3fffa02a01b21aa99feab8b1db1cb1bb1ab19b18b17fff88d8e28c0a039cfadf9beabdaaca9ba8aa79a68a57a46a35b1ea1a8e87e16be56e47e35d23c11b7df6c0fff9aeb01a1eaddafe9cbadaa95afaaf9af8af7af6af5fff6aab227d09da9caade9b8abcaaba9aa89a78a67a56a45a34afba1f8ec7e46c358048136023f11e7b0fff9ac9b9aceacdaccacb9baac9ac8ac7ac6ac5ac4ac3ac2a23fffb257b1afc9d0ae19afabfaaea9da8ca7ba6aa59a48a37ad09bf8ed7d26af58e46f34e22d10c9d111faf266daf0aefaeeaedfffaebaeaae9ae8ae7ae6ae5ae4fff107b1f9dcafd668adbacaab9aa8a97a86a75a64a53a42a31aeca208ee7de6bd57a47b35a239118fff8f09c09e1a139bda11a10a0fa0ea0da0ca0ba0aa09a08a07a26fffa068b09e29d39c29b19a098f97e96d95c94b93a929918b03a158f47d36b259147034f22e10dfff5a35a257f58f59f59e59d59c59b59a599598597596595594fff59058257156054f53e52d51c50b4fa4e94d84c74b64a5494b23a248f27e26c15a047f35e23d11c7b3fff8d28d18d08cf8ac8cd8cc8cb8ca8c98c88c78c68c58c47e58f18e4fff8c28b18a088f87e86d85c84b83a8298188077f6aff9cd8ce7ad68c56b44a3292080e7fff9dfb14a14b12b00b10b0fb0eb0db0cb0bb0ab09b08b07b06a21fffb209e4b05af4ae3ad2ac1ab0a9fa8ea7da6ca5ba4aa39b16a178ef7d56b459347235123010fb27fffb366b1b34b33b32b31b30b2fb2eb2db2cb2bb2ab29b286c4fffb26b11b04af3ae2ad1ac0aafa9ea8da7ca6ba5aa49a38b37a128f57d46b359247135022f10e9f5fff9f39f29f19f09ef9ee9ed9ec9eb9ea9e99e89e79e69e5a27a16a05fff9e39d29c19b099f98e97d96c95b94a939928917b159f48d37b269157044f32e20d0ecb38b48b47fffb45b44b43b42b41b40b3fb3eb3db3cb3bb3ab39fffb35b24b13b02af1ae0acfabeaada9ca8ba7aa69a58a47a36b46a258f37e36c25a148035f23e11dfff9069059049039029019008ff8fe8fd8fc8fb8fa8f98f88f7fff8f68e58d48c38b28a189087f86e85d84c83b82a8198087f7b49a289077e66c55a4483362241120
open Friedland.Binary.PivotSteps
def mask := geometric 2890 3036
def z0 : State := (groupRows 2890 44 (row 10 17 17 P) 69 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 2890 mask 216 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 2890 mask 216 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 2890 mask 232 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 2890 mask 232 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 2890 mask 253 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 2890 mask 253 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 2890 mask 281 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 2890 mask 281 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 2890 mask 319 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 2890 mask 319 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 2890 mask 378 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 2890 mask 378 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 2890 mask 484 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 2890 mask 484 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 2890 mask 754 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 2890 mask 754 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 2890 mask 116 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 17 17 69 P 3033 ops=true :=
  PivotSteps.verify_of_pass 10 17 17 69 P 3033 ops (by decide) (by decide)
    (PivotSteps.append 2890 mask 216 2817 z0 z1 step0 (PivotSteps.append 2890 mask 232 2585 z1 z2 step1 (PivotSteps.append 2890 mask 253 2332 z2 z3 step2 (PivotSteps.append 2890 mask 281 2051 z3 z4 step3 (PivotSteps.append 2890 mask 319 1732 z4 z5 step4 (PivotSteps.append 2890 mask 378 1354 z5 z6 step5 (PivotSteps.append 2890 mask 484 870 z6 z7 step6 (PivotSteps.append 2890 mask 754 116 z7 z8 step7 lastStep))))))))
end Friedland.Binary.Ex2890

namespace Friedland.Binary.Ex2475
def P : Array Point := #[(1730,12624,24837),(1824,13782,1327),(531,31637,16754),(996,13269,30089),(1606,27193,9939),(1983,15618,11733),(1195,29218,29758),(448,16538,4564),(578,4580,24767),(195,20263,26195),(514,32351,29811),(1091,32204,23108),(1660,19724,29563),(301,10163,3237),(1495,2417,29454),(1742,22413,10820),(967,18344,3300),(725,14227,10362),(1252,20986,29918),(419,31674,18106),(977,14507,28355),(1068,8536,2041),(1649,30097,17980),(1876,461,3057),(1474,27529,13069),(1455,27029,25725),(1369,20489,38),(1254,16174,27134),(1777,10917,7993),(1496,10657,23057),(1783,2064,6261),(1879,18597,7265),(489,26325,31705),(292,26319,17793),(918,2989,2637),(2035,10488,28675),(1041,32702,30568),(1003,3574,9878),(1129,9539,23153),(256,17939,10904),(1669,30221,17705),(417,31584,26196),(1236,17932,19256),(590,14582,3003),(1222,26147,12613),(650,18863,7934),(595,6026,6206),(1683,6119,1081),(1255,32156,21518),(533,15615,2264),(184,22241,24826),(267,28731,4901),(1892,1267,27606),(165,29432,22916),(1891,27177,17715),(1400,12822,27456),(1445,17190,9032),(1069,26596,7717),(1740,7052,29329),(1392,19327,27043),(1946,13744,18996),(564,14765,16144),(1353,21011,32646),(1435,30047,32194)]
def ops : ℕ := 0xfff004ffffff00100300500600700200900800c00b00a00d00e01100f013fff01601701201001901501401b01d01a01801c01e027fff01f02102002202302502602802402902b02a02c03002d02f03402e03203503303103603703c03afff03903803e03d03b04004104403f048042045043049fff04d04b04a04604c04f04704e05005105205305405505e05605705a05805905c05b05f05dfff06106006206306706606806406506a06906b06c06d06ffff07107006e07407307207607507707807c07907f08207a08007e07b08408107d089085086fff08808708b08a08e08f08c08d093090091095096094fff09209709a09809909d09e09c09b0e20a00a10e109f0e40e30e60e50e80e90ea0ec0ed0ee0a2fff0e70ef0f10f00eb0f20f30f80f40f50f70f60f90fc0ff0fafff0fb0fd0fe10110010210510910310410710a10610b10d10810c10f10e1101111130a3114115fff1120a811611711811a11b11911c11d11e11ffff0a712112012412212312712512812912612d12c12a12b12f12e1301321311351371331340aa138fff13613913c13b13e13f13a14014213d141143144fff14614714814914c14a14514b14d14f14e15115015515615315415915215a15d15c15b15f0a5fff16016115e16216316e16816916d16616a16716b17016ffff17217316c17517117417917717617817c17d17a17b18017e17f1821831841c41811870a6fff1c31c218a1c51c91c71c81ca1cb1cc1c61cd1ce1d0fff1cf1d21d11d41d51d31da1d61d71dc1d81d91db1dd1de1df1e01e11e21e31e41e61e718d0acfff1e51e81e91ee1ea1ec1eb1ed1f51f31f11ef1f71f2fff1f01f61f91f41f81fb1ff1fa1fc2002011fd2022031fe20520620420820920b20c20e1890a9fff20720d20a20f21021121321521221421821721621921a21d21b21ffff21c22121e22022222422322722522822622a22922e23223022f22c2341850a422d235fff22b23123323623823923a23723c23b24023dfff24123e24224724323f24424624c24d24b24824924a24e24f2502512542552532562521880abfff25725825925c25a25d25b25f26326026125e262264fff26526a2672662682772692a326c2a42a52aa2a62a72ab2a92a82ad2ae2af2b02b126b1860af26d2b22acfff2b42b32b52b72ba2bc2b62b82bd2bb2b926efff2c02bf2be2c32c12c22c42c72c92c62c82ca2c52cc2cb2ce2cd2d12cf2d22d32761960b6fff0b518c2d02d72d82d52db2d42d92d62dc2da2df2defff0b418b2e12e42dd2e02e22e32e52e62ed2e72e92eb2ea2e82ec2f12ee2f02ef2f626f18e0ad2f52f22f42f3fff2f82f72f92fc2fb2fd2fe2fa3013042ff300fff30230330530830630930730b30a30c30f31230e30d31131031431631531827018f0ae317319fff31c31331a31e31b32031d32332231f325327324329fff32132b32a32e32c32832d32f33033133233533433633733933333a33b3382791950b733d33efff33c34133f34334234034534434634734834afff34938438538638938738838b38d38c39238f38a39438e39339139d39039639534b27a1970b8397fff39939839a39e39c39b3a03a13a33a23a43a539ffff3a63a73a83aa3a93ae3ac3ab3ad3af3b03b13b23b53b93b33b73b63b43b83bb34d2781980ba34c3ba3bdfff3be3c33c03bc3bf3c13c43c23c53c83c93c6fff34e3c73ca3ce3cc3cb3d13cd3d03d63cf3d23d53d33d83d73d93dc3db3de35027c1900bbfff3d43da3df3dd3e03e23e43e13e53e33e73e63e83e9fff3ed3ea3eb3ec3f13ee3ef3f03f53f23f33fb3f43f63f93f73fa3f83fc3fd3fe34f27b1990b9fff1573ff40040240640340140540440840a40b40940cfff40d41340e41040f41615841441241741141541841a41941b41c41d41e41f42635927d19a0bcfff42142242342042442942542a42d42b42e42c431430fff42f43843243b46543a46646743c46846946a46c46e46b46f46d47047247343935828719c0c5474fff47747147547847647b47947a47c47e48147f47dfff48248648748048348448548948848b48c48d49148e48a48f49049249449843f35a27f19e0bdfff49349649c49549749a49b49949d49e49f4a04a24a14a4fff4a74a34a94a54a84a64aa4ac4af4ab4b04ad4b24b64b14b44b34ae4b543e35728019b0be351fff4b94b74b84bb4ba4bd4c24c44bc4c04be4c14bf4c335c4c8fff4c54c64c74c94ca4cd4cf4cb4ce4cc4d24d04d14d44d34d54d64333522741930b2fff4d94d74da4d84de4dd4db4dc4df4e14e34e44e74e2fff4e04e54e64e94ea4eb4ef4ec4ed4f04f24f54ee4f44f14f34f74f84f64f944035f28119d0bffff4fa4fb4fc4fd4fe4ff50250050350150850450650c505fff50750b50950a50d50e51b51054754654854954b54a54c55054e54d51944235b28219f0c055254f551fff55455555355755655855a55955d55b55c56055e565fff55f56356156756456a56256656957056c56b57256856d56e50f4343532721910b0fff57156f35d57457357757557857657957b57c57a57ffff35e58058257d57e58658158358758558858458b58a58c58d58959158e51244336027e1a00c3fff59051158f59359259459659759859959559b59a59cfff51a59d5a259e5a15a059f5a35a45a55ab5a85a75a65a95af5ac5b05aa51c4413612831a20c15ad5aefff1a65b15b85b35b65b55b25b95b75b45ba5bdfff5bb5be5bf5bc5c01655c25c15c35c45c75cb5c55c65ca5cc5ce5cf5d051d43d3622881a40c6515517fff5d12715cd5d45dd5d35d25d55d85d75d65dc52028551efff5e05d95e35df5de5e25e15e75ee5e45e65e55e85ec6395e95134353542731920b1fff3634455eb5ed5f15f35ef5f05f25f45f56285f662744afff5fa35562a5fd62c62b5fe62e62962f63063663162d63363a6385fb5224443642891a10c7521524fff63263463c63763f64263b63d64063e643641523fff52564664564964864b64764c64d64a64e65165464f6556576505ff52844736628a1a70c8fff5f81a965a6016566525fc65865b65965c66165d65f1a8fff60465e66366066466566666866766966a66d66f66e66b66c67560052a44936928b1aa0c967067367267467667b67967e677fff67867c67a67d816fff67f68268168368568668768468a68968868b68d70968e69468c69060b53944c36a2961b50d4fff5da60c69169269769869669369569970a69c69d69ffff69a69b5f76a05db6a26a16a36a76a56a66a46a870b6a96ab71b6af6055294483672861a50c444bfff6ae6b06b26b16b36b46bd6b671970c7367386c0fff6be6c14366c26bf70870d71570e70f72771171771c7107187446db60252b4563752941b30d27126ac71afff5c871d71e72071f72472a72672d72872c7296037216cc72b72ffff72e73573773973a73d7458ca8d97e97466aa5c94e8407326245164083fff36b51f6c37307336c673b73c73f73e8e97487498f7fff3685266c46c874a74274774b74c75775374d74e8cb8da7f87556cd6185374593772971b60d560e6c7763762fff7567eb6dc7547587fa7ec8e89078cc61afff7646ce7676b57667697ea7718178f88eb8dc8ce9067f97656e160952c44f36c28d1ac0cbfff75151444d75a76a76876c7727737ed7f07fc826818458fff77551675b77878477976b7ef7818197fe8017f28fb8257826cf60a52d45036e28e1ad0ccfff75c60d6d175d77477677a75978077778578379078ffff6126dd79279379478777f76f7617527437347257168cd7fb7966c56195384573762951b40d3fff6de7ee81a78882783460f8288358dd9278db8f9924fff6117fd6ea7897917ff82a81b8299098fc8ea8de8cf9288377976e261b53b45a3782981b70d66b9fff6c96e078680778e8098088398448438368628616b7fff6df79c6ca83879885384583b82c81d80a8027f390a8667996eb61052f44e36d28c1ab0ca53a7a179dfff81181079e80e80d80c80b81c82086381ffff52e7ad7bc79587086585284683d82e8218128037f492588e7a06d261d53c45b37a2991b80d7379fff6e46d376078a83f82b82f8ed9298fa908934933fff36f6bb6e77a28598777a392b86890d8fe8ef8e08d19378957a56e661f53e45d37c29b1ba0d9fff7af8558567b185b85491c84790b9199189179169157bd83e848fff79f85786b93592a87190c8fd8ee8df8d091a88f7ae6d45f95184373562751940b377077e6ecfff77b7ab7a67c37c27c17c07bf7be7cc7cb6d7fff7c57b47a979a78b77c76d75e74f74073172271393a84a7d26f16145304523712901af0cefff5336b878d7b285885d949939938946936944943942fff5316ee7a77cd89087493b92691d90e8ff8ec8e18d294885c7b36ba61c54146037f29e1bd0dcfff6d586487284c86a92c958945956955954953952951fff83084e6d086c89294793c92d91e90f9008f08e28d395a8757cf6ef62354246138029f1be0ddfff4275ea87b87a8797a488683a88488388288188087ffff7b060689342887686785a84983c82d81e80f8007f191b8857d06ed61e53d45c37b29a1b90d8fff6e86d87046e36f06f27006ff6fe6fd6fc6fb6fa6f9fff6f36e56da6cb6bc6ad69e68f6806716626536446358f18887b570162053f45e37d29c1bb0dafff6077c48a884d8a684b8a48a38a28a18a089f89e89d6227cefff89188a87386d85e84f8408318228138047f594a8a77ca6e96085274463652841a30c27b77b6fff7c77c67c97d37e17e07df7de7dd7dc7db7dafff7d17c87b97aa79b78c77d76e75f7507417327237149578947e370262154045f37e29d1bc0dbfff88b89789989894b98698598498398298198097f97efff8788a586988795994e93f9309219129038f48e58d698a8967e27056245434623812a01bf0de7bbfff97b7b86d697897797697597497397297197096f7e5fff9896d97ba95c94d93e92f9209119028f38e48d597a89a7d66f56165354543732921b10d0703fff9a89a77e49879a49a39a29a19a099f99e99d99cfff6f798b97c7d495e94f9409319229139048f58e68d79a58a97e67066255444633822a11c00dffff7d887c8b78898b58b48b38b28b18b08af8ae8ad8ac7e7fff8aa89b88c87d86e85f8508418328238148057f695d8b87d76f66155344533722911b00cffff8c88c78c68c58c48c38c28c18c08bf8be8bd8bc8bbfff8b98ab89c88d87e86f8608518428338248158067f79a98c97e87076265454643832a21c10e07ac96d96c96bfff9699689679669659649639629619609a6fff9889797a895b94c93d92e91f9109018f28e38d496a8b67d56f461353245137028f1ae0cdfff99a99999899799699599499399299199098f98e98d9aafff98c97d96e95f9509419329239149058f68e78d899b8ba7d96f86175364553742931b20d1
open Friedland.Binary.PivotSteps
def mask := geometric 2475 2624
def z0 : State := (groupRows 2475 41 (row 11 15 15 P) 64 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 2475 mask 294 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 2475 mask 294 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 2475 mask 332 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 2475 mask 332 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 2475 mask 387 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 2475 mask 387 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 2475 mask 482 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 2475 mask 482 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 2475 mask 691 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 2475 mask 691 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 2475 mask 418 z5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 15 15 64 P 2604 ops=true :=
  PivotSteps.verify_of_pass 11 15 15 64 P 2604 ops (by decide) (by decide)
    (PivotSteps.append 2475 mask 294 2310 z0 z1 step0 (PivotSteps.append 2475 mask 332 1978 z1 z2 step1 (PivotSteps.append 2475 mask 387 1591 z2 z3 step2 (PivotSteps.append 2475 mask 482 1109 z3 z4 step3 (PivotSteps.append 2475 mask 691 418 z4 z5 step4 lastStep)))))
end Friedland.Binary.Ex2475

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness2890 : BoundedSquare 10 17 :=
  LiftTwo.bounded 10 17 Ex2890.P 3033 Ex2890.ops (by decide) (by decide) Ex2890.check

theorem witness2475 : BoundedSquare 11 15 :=
  LiftTwo.bounded 11 15 Ex2475.P 2604 Ex2475.ops (by decide) (by decide) Ex2475.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2890
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2475
