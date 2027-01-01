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

namespace Friedland.Binary.Ex2197
def P : Array Point := #[(6918,3156,6210),(7293,3446,332),(2122,7910,4189),(3981,3318,7523),(6421,6799,2485),(7929,3905,2934),(4780,7305,7440),(1790,4135,1141),(2309,1145,6192),(777,5066,6549),(2053,8088,7453),(4363,8051,5777),(6638,4931,7391),(1204,2541,810),(5979,605,7364),(6968,5604,2705),(3868,4586,825),(2899,3557,2591),(5005,5247,7480),(1676,7919,4527),(3908,3627,7089),(4271,2134,511),(6595,7525,4495),(7504,116,765),(5896,6883,3268),(5819,6758,6432),(5474,5123,10),(5013,4044,6784),(7108,2730,1999),(5983,2665,5765),(7131,516,1566),(7513,4650,1817),(1955,6582,7927),(1168,6580,4449),(3670,748,660),(8137,2622,7169),(4162,8176,7642),(4009,894,2470),(4516,2385,5789),(1023,4485,2726),(6673,7556,4427),(1665,7896,6549),(4942,4483,4814),(2357,3646,751),(4885,6537,3154),(2598,4716,1984),(2379,1507,1552),(6730,1530,271),(5020,8039,5380),(2131,3904,566),(736,5561,6207),(1067,7183,1226),(7565,317,6902),(658,7358,5729),(7562,6795,4429),(5600,3206,6864),(5778,4298,2258),(4275,6649,1930),(6959,1763,7333),(5567,4832,6761)]
def ops : ℕ := 0x7ffffff000fff00200300500400600900a00d00100b00800c00f00efff01001201101601301401501801901701a01c01b01dfff01f02101e02002202402302502602702902c02b02a02d02e02f028031032030033036034035fff03803b03703903a03c03d03e03f041fff04004204304504404604704804904a04b04f05204c04d04e05505605005905105305405805b05cfff05d06005e05a05f061065062063064067fff06806606906c06a06f06b07806e0ab0a90730aa0ac0b00af0b40b30ad0ae0b10b50b60b206dfff0b70b80b90c00ba0bc0bb0c30bd0c10be0bf0c5fff0c90c20c40c60c70c80cb0cc0ca0cd0d30ce0d20d00d10d60cf0da0d70d40d50d90d8070fff0db0dc0de0dd0df0e10e00e20e30e40e60e5fff0e70ec0ea0e90ef0e80eb0ee0f10ed0f00f20f30f40f60f80f90f50fd0fc0f70fb0fa0fe071fff1021030ff10110410510a10910810610710cfff10b10e10f10d11211311011111611411811511711c12111915211a15315415c15815512307afff15715915615a15d15b15f16116315e162164167160165166fff16816a16b16916c16d17016f17116e17817317217617417517a17717911b07217b17cfff18017d18617e17f181182183184188fff18a18518918b18c18719118d19418e19218f19019319719519619819919c19a1a419b11d074fff1a119d19f19e1a01a61a71a31a51aa1a21abfff1a81ac1ad1af1ae1b11b21b01b31b41b51b61b81b91b71bb1be1bc1bd1bf1c01c11c91200771c21c31bafff1fb1c41fd1c62002021ff1ca2011fcfff1fe20320520420820620920b20a20721120c20e21620d21021420f21721821b1c5122079fff21521221e21322021921a21d21f21c226223fff22222722122822522422922a22b22c23122d23022f22e23223323523823423723d1c711e07523a23923623bfff23e23c24223f24124024324424524bfff24624924d24a24c24e24f25125025425625925525825725b25c25d25e2601cb12607d25a25ffff26126326226426b26626526826726c26f26dfff26e2692702a52732742782752a82722a72a42a62a92aa2ad2ab2af2ac26a1c811f0762ae2b1fff2b22b32b02b52b42b82b62b72b92bafff2bb2bd2c12be2c02bc2c42c22c32bf2c92c62c52c82cb2c72ca2cc2ce2d02cf2771ce12507c2d3fff2cd2d12d52d22d42d62d72da2d82d92dbfff2dd2e02de2df2e12dc2e32e42e22e52e82e92e62e72eb2f22ed2ec2ea2ef2ee27e1d512c0832f02f12f3fff2f62f52f72f42f92f82fa2fd2fe2fcfff2ff30330030130230630530730930b30c30430d30831030e31130a3153122711d412b082fff31330f31431931631731831b31e31a32631dfff34d34f34e35135235035335435635935535a35735c35b35f35836036135d31f2761cd12407bfff24736436535e36a36636236b36736336836cffffff36e36d36937136f24837037337237437737637537bfff37837937a37d31c27f1d612d084fff37e37f38037c381382383384385387388386fff38938a38b38d38c38f39038e39139239439339539839639939b39739a39c3202801d712e08539dfff39f3a039e3a13a63a33a93a73aa3a23a5fff3ab3a83ac3ad3ae3af3b13b23b03b33b53b63b43b73b83b93ba3bb3bf3be32d27d1cc132089fff3bc3bd3c03c13c23c33c43f83c73c53c63f63f7fff3f93fa3ff3fb3fd4003fe3fc40140240540340440640740b4084093cf3272811d812f0863c9fff40a40c40e40d41141040f4124134154144173d3418fff41641941a41b42141f41d41c41e4224234244264284254203c832427b1cf129080fff42742d42942e42a42c42f42b43743043543bfff43143343843243643943a43443c44244043d44143e44743f44344c44b3ca3282831da131088fff44444844644544f45244a44944e450454455451fff45945345845645745e45a45c45b45d46045f46346146446246646d3d03292821d913008746746546cfff46846e47046b46f4714734724794a04a249ffff4a34a14a44a64a74a54ac4a84a94aa4ab4ad4ae4b34af4743cb3222791d012707efff4b04b13cd4b64b24b54b74b84b44b94bc4bafff3d64bd4bb4c04be4bf4c14c64c44c24c34c54c74c94c84cb4ca4cd4783d432a2841dc13308afff4d14cc4cf4ce4d04d34d24d44d54d64d74d9fff4db4d84da4dd4df4e04dc4e44de4e14e24e34e64e54e84e74ea4eb47b3d132c2851df13608d4e94edfff2884ef4ec4f44f54ee4f04f14f24f3fff4f84f74f94fa4fb2534fc4fe4ff5005014fd50350250450550650a4813d232b2861db13408b508507fff50b32150d50950f50e50c51451051351132e512fff51551851751651951f52154951a52254855054b54d51b4753cc32327a1d112807ffff1dd47d54a54e54c55155255354f55455555747afff5561d255b55855955a55c55e55d55f56156456056256556652647e3d53302871de13508c523525fff56756356856b56c56956a57056d56f51dfff52b57256e57157557457357957657757a57857b58457c57e52947c3d732f28a1e113808ffff57f33158058158258357d58558858758b589333fff58658a58c58f58d58e5945915905975ff5925935955965985284863d833428b1e213909059a59d59959b5a359c5a25a05a4fff5a55b15f3fff5a15a65a75a95b05ab5aa5a85ac5f15ad5f25b25b35b45f45b652747f3d933728e1e513c093fff5ae5b55ba5b75bb5bd5b95b85c05be5c45bffff5c15c25c35c65af5c75c85cc5cf5ca5cd5ce5f55d85d260c5cb52e4823da33628d1e413b092480fff5d05f85f65f75fb6035fa5f95fc6025fefff60160047660760660460960860560e60d60f60b7526106185e452a4923e93402971ee14509c611614613fff59e6156126256196aa61a61b6a761d5d161c61e61f620fff61662262169a62369b6266a969c62759f4f644d3a42fb2521a9100057fff3df52462c62962e62862b62a62d62f630635fff3dd52c63263363963764163463663864063c63a64e6a864c5d752f4833de33528c1e313a0915d363f63b648fff64363d6446426467ee64d7ec5c5fff65964564a64f69f6ac65a69e7ef6ad74365c6ab6a56745d953048b3dc3392901e713e095fff64751c4886526736a06ae6b46b76b66b56c2487fff6a151e6b86c16b96ba6cf6c675e7517447fc7856c365b5db5314853e033a2911e813f096fff69d4896496a26c86c76ce6c56b26d06d26d3fff48c6506dc6c46dd6bb6db6d16cd6c06b36a680676a6f565d5e553b4933e23412981ef14609dfff6756607506bc6de6d55da6e86e07457ed7f9fff5dd65165e65f6616666bf6e16e975f7547476d97616d46785de53d4943ea3422991f014709e655fff6636806df6ed6e26f876c6f676e79275d653fff6776676646af6626e777876f76275574882076b6ec6695dc53348a3e133828f1e613d09453c6ee6d6fff6ea6f76fa7006eb6f46ef7936fbfff53270770f6f974679577177977376475774a82174c70466a5e653f4963eb34429b1f21490a03edfff67a66b6c96cc7597537588077fb823808fff3e36576766f07897a36fc82579680b7fe7f182e7bd6fd67c5e95404973ee34529c1f314a0a1fff71176d78470278b78681877b81681581481370174b777fff70376579983082277280a7fa7f081778870566c5c95204773ce32527c1d312a0816da6e667dfff6e370d70872172071f71e71d71c66ffff72371470b6fe6f16e46d76ca6bd6b06a383277c72e6855e053448e3e533c2931ea141098fff5376546f371278778d83f83183d82f83b82dfff53568270972a7b97a083382481980c7fd7f283c78c7136565e854349a3f134829f1f614d0a4fff66d79179f77e79882684c83a84a849848847fff76678066879a7ba83e83482781a80d7ff7f384e7a272b6845ed54449b3f23492a01f714e0a5fff4695bc7a77a67a57067b07af7607ad7ac7abfff7105d47bb46a7a179478a77a7707637567498097ae72c6815e753e4953ec34329a1f114809ffff67e67069667968368669269169068f68e68dfff68767b67266565864b63e63162461760a5fd8007b27156935ea5414983ef34629d1f414b0a2fff5d57227ce77f7cc77d7ca7c97c87c77c67c55ec729fff7b87b479e79b78e78177476775a74d8407cd72867f5d652d4843db3322891e013708e717716fff72572472772f73b73a739738737736fff72d72671970c6ff6f26e56d86cb6be6b16a484b7bc73d6945eb5424993f034729e1f514c0a3fff7b57bf7c17c084187487387287187086f86efff7a47cb7977b184d84483782a81d8108037f68787be73c6975ee54549c3f334a2a11f814f0a671bfff86b71866e86886786686586486386286173ffff87767171a85084383682981c80f8027f586a7c27326895e25394903e733e2951ec14309a695fff89289173e87588e88d88c88b88a889888fff68b87986c73085284583882b81e8118047f788f7cf7406985ef54649d3f434b2a21f91500a7fff7347a87db7b37d97d87d77d67d57d47d37d2741fff7d07c37b67a979c78f78277576875b74e8517dc73368a5e153848f3e633d2941eb142099fff7ea7e97e87e77e67e57e47e37e27e17e07dffff7dd7d17c47b77aa79d79078377676975c74f8937eb7426995f054749e3f534c2a31fa1510a870e85f85e85dfff85b85a859858857856855854890fff87686970a84f84283582881b80e8017f485c7da7316885df53648d3e433b2921e9140097fff88688588488388288188087f87e87d87c87b894fff87a86d86085384683982c81f8128057f88877de73568c5e353a4913e833f2961ed14409b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 13 13 60 P 2320 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2197

namespace Friedland.Binary.Ex1440
def P : Array Point := #[(638,1047,3039),(368,3258,2829),(966,3447,3031),(668,3778,2172),(30,3443,1908),(795,3864,1021),(665,213,3691),(161,464,1523),(481,3558,1010),(390,2228,418),(588,1022,54),(749,888,1672),(287,746,3754),(889,3137,1596),(164,3121,3266),(74,569,2532),(633,1823,519),(136,8,3983),(893,22,858),(793,883,3933),(1006,680,3574),(171,1185,1285),(985,815,2209),(898,2777,2563),(210,745,3855),(992,2829,807),(990,3954,3661),(393,1224,89),(370,1700,680),(959,597,1081),(67,1360,1235),(838,2471,2401),(4,2442,2777),(725,1385,271),(318,1456,3353),(314,1970,2853),(324,757,1972),(484,2887,722),(59,1050,3995),(962,94,3889),(768,1465,3461),(414,75,2249),(807,1716,1500),(386,2370,3446),(10,1855,192)]
def ops : ℕ := 0x1000002003fff00400500700800600900b00efff00a00c00f01001200d01501301601701101401801a01901b01c01e01d020fff01f02102402202302602502702802e02afff02902c02d02b03003103203303503703403603803a03d03c03e04203f04303b040fff04404104504704804904b05604604c04afff05005404e04d05505704f05105805905b05a05c06006106405d06505e062fff06306706606906c06d09109509009809209409309609709afff09909d09b09e09c09f0a00a30a20a50aa0a10a40a60ad052fff0a80a90af0ab0a70ac0b00b10b50ae0b30b6fff0b70b20b90b40b80bb0bc0bd0ba0c10c30c00c50c40be0c70c80c20c6078fff0ca0cb0cd0ce0d00d10cf0cc0d20d30d50d40d70d80d60dcfff0da0de0d90dd0df0db0e00e40e50e10e20e70e80e90e3053fff0eb0ea0e60ee0ed0ec0f00f10f20f30f40f7fff0f60f512012112612312212412512c12a12812712d12912e1301310fb06b12f132fff13313913513413813613b14213afff13c13d13f14413e14014114514614814714915014b14a14c14d1511530f907a15dfff15415515715215c15615816216015e15f163fff16116a16416b16616e16816d16c1741691b61b41711761b31750f8068fff1771b01b11b51b21b71bb1ba1b91b81c1170fff16f1bc1bf1bd1be1cd1c31c01c41c21c51c71c61c81ca1c91cc1780fd07bfff1cb1cf1d01d11ce1d21d61d51d31d91d41d7fff1d81da1de1dd1db1dc1e01e21e11e61e31e51e71e81ec1eb1e417210a07c1ed1ee1eafff1f11f01f31ef1f21f41f61f51fafff1f71f81f91fd1fb1fc1fe2012022002031ff204207205208209180108079fff18116517a17917b18217c18319a199184fff19b18718517d17316715b14e14313712b20d20a20620c20e21020b19810907dfff21121221321621b214242240218241243fff24524724622a24b24424824924c24e24f25225324d25125025522919c10c08422bfff25725425925c25b25825a25e26425d25ffff21926526826626726926b26d27026c26a27227427327627521c1860fc06f277fff27127b27d27827c28028227e281283284287fff28927f28528828a28b28d28e28f28c29329030c30d2912151880ff07010d295fff29829429629a29729929b2a12a010bfff29c2a42a52ac2b82ba2d12d22bc2d32d42d02d72d62d52b921d19d10f07f2d92dc2d822d2dafff2dd2de2df2db2e22e021ffff2e42e32e12e530f2e72e82e62eb2e92ea2ec2ee2ef2f22bd22e19e10e07efff18c2a22f12f02f32ed2f52f62f72f42f8fff2fc1892602fa2f930030230130730430331130530639d3082a322819f114085235310fff30a30e31430b31631231331531afff31722031831931b31c31d32131e32231f3203233263253282bf2301a0110080fff32732d32a33132e33332b324332348334330335fff33633834a34b34934f34c36c36036136234e36333c2a622218d102072fff36436536636936836736e3703a236d39cfff36a36f3713733723a037438437537637937837a37c3d93542bb2341a4118088fff3372ad37b38037e37d38637f385382381261389fff33938739138838b38a38c39239438d39039339f3402b022319010007322cfff35039822f39539e3963a43a33d83a5238fff3a12173a83af3a93ad2fb3aa3ab3ac3ae3dc42c3da3522be2321a2112082fff33d3b23b13b03b43df3b63db3c03f03e23583b5fff3f23f43b73f13f33fc4983fd3f53f63f73f83b93422b3225192103075fff3a61053ff3c34003fe48048149942e4bc11548dfff40249a4083b839a49b49c49d4a44bd4b14033ba33e2ae21e18e0fe06e40c15afff40939740a48540b48248c51151019340d3e840442042d43cfff4a849e42248442f4904243993092791e91590c9039fff2fe2fd41c41b41a3e441841741641541435546834333b32c401431421fff40f4053f95284a541d38e2ff26f1df14f0bf02f18f423fff43243043532946943343851d51c426fff19543433f42543948651252948e51851e4be46a3dd3512c12311a1111081fff3bb3bd3c83c13c23c53c43c63ce3cd3cc3e53defff3c73bc3b33a739b38f38337736b52a4c945d3d43442af224194104074fff1a541141042740e41947843a43e43b444fff46d45c18b42844043742941f4134073fb5244a944c3c93562a72361a6116086445fff3cf5544bf4c04c14c84c354e54d54cfff4913d04464aa4b04c24ce53452c5205145504d44743e93592a82391a9119089fff3d543f4644934924b54b445e4a64ed4ec3cb46cfff4434834ca4c642b4ae49f49648a48f4ba4473d23452b22271971070773d7fff4415483d345f43d5354875425415403e646bfff4cc3be4485534a253b52f5235175444f04633d63462b422619610607634746046256055f4a7fff55c4ab53655955847934dfff4cd4494d955154553952d52151555d4f14613d13412b122119110107146f5023e1fff4b64fe4fd4fc4b34b24f94f8fff3e04f44704d54d04c44b84ac4a049448853c5004753ec35c2c023c1a811c08c44b4d2fff4dc4cf4da4e54d84cb4d64e14e0fff4fa4ee44d4d74d14c54b74ad4a149548955a4e24763e735729d2371a711708745bfff45945845745645545445345245145047c46e466fff44a44243642a41e4124063fa5384e445a3ca33a2a921a18a0fa06afff17e44e56c56b4dd5695684db5665655641ac4724e84f6fff56255654a53e53052651a56e4de44f3bf32f29f20f17f0ef05f46757afff5785474b95755744ef572571570fff5014654e656a55e55254653a52e5225165764f247a3ea35a2b523a1aa11a08a263fff2b72cc2ab2ca2c92c82c72c62c52c4fff2c22b62aa29e29228627a26e26225624a5324ea47e3ee35e2ce23e1ae11e08efff5864775845835825815804f357e57d57cfff4714e957956d56155554953d5315255195854f547d3ed35d2cd23d1ad11d08dfff59e59d59c57759a5995984e3596595594fff4fb57f57356755b54f54353752b51f5135974e747b3eb35b2cb23b1ab11b08bfff50e50d50c50b50a509508507506505504fff4ff4f74eb4df4d34c74bb4af4a349748b59b50f47f3ef35f2cf23f1af11f08ffff59259159058f58e58d58c58b58a58958859ffff58757b56f56355754b53f53352751b5935034733e33532c32331a3113083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 12 12 45 P 1530 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1440

namespace Friedland.Binary.Ex512
def P : Array Point := #[(61,152,140),(34,95,235),(155,122,161),(149,17,156),(4,233,215),(121,67,142),(60,50,255),(184,121,139),(215,141,122),(102,164,221),(39,60,163),(39,223,238),(134,100,190),(4,172,199),(17,41,195),(246,152,11),(78,200,8),(211,222,69),(122,153,185),(236,225,100),(183,202,236),(110,102,187),(206,148,114),(247,240,35)]
def ops : ℕ := 0x5fff001fff00000200600800900300700400c00b00a00dfff01200e00f010019014fff0110150130170160180c001c01b02001a01e02201d01ffff0400240230250210330c1026fff04204104604404504704804904c04304e04a04d029fff04f04b050093052051053fff0560600540570550c905a0c405805905b0c605c05d02805ffff06506305e064061066fff062fff0680730690810c208008208308508808906a02afff08606b08a08d0c50c30cafff06c0c80cb0d80cc1000c70d21010ce1020cf090071031092fff0991090d10cd0d3182fff09508b0d01801840d61c00d41880d510a0d708e07a03a0d90db0da0defff0dc0dd190fff0df0e00e218c0e10e31810e918910810b0ea098070030fff0e40eb194fff0e80f0191fff1030ec0f110c18a18b183192193fff10d0f80a307802bfff1101141041131111121160fa105fff0e611b11510e1061c11191171180ed0a006d02cfff09609efff09b09a0a90a1ffffff0a809109c09408c0841d11991401200f90ab079038fff1981221211231a01d01c2128fff19c12511c1d31431c31da19a1531300f30a4074034ffffff10711d14b09d141148fff0a2fff12411a12610f12a1d819d1421380fc0a507c03cfff0ac12911e12b12d15015813a0aafff15911f1551491451e819515a12e0ee0ae06e02dfff1391851ac19b1a21a11a8fff1331a91a519e19618d1861d91b815b13b0fb0b007b0391bafff1bb1bc1db1d21f91f8fff1ab1eb1a31de1d618e1c61fb1bd16313c0fd0b307d03bfff1ce14d1511cb1ca1c91c81fafff1e91521dc1d414a1c41cc1aa15d1320f20b2072032fff02e16512c16b16016916803d134fff16215c15414c1441ea1ae16a12f0ef0ad06f02ffff1a61ad1b41b31b21b11b01b9fff1af1a419f19718f1871ec1b51611310f40b1075035fff0b40bd0bc0bb0ba0b90b8fff0b50af0a609f09708f0871fe1be16c13d0fe0be07e03efff1e60e51e41e31e21e11e01fc0f51edfff1dd1d51cd1c51e51a71641270e70a7067027fff1ee1f51f41f31f21f11f01fdfff1ef1e71df1d71cf1c71f61b616d1350f60b6076036fff13617517417317217117013efff16e16615e15614e1461f71b71761370f70b7077037fff17e17d17c17b17a179178fff17716f16715f15714f1471ff1bf17f13f0ff0bf07f03f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 8 8 24 P 567 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex512

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness2197 : BoundedSquare 13 13 :=
  LiftTwo.bounded 13 13 Ex2197.P 2320 Ex2197.ops (by decide) (by decide) Ex2197.check

theorem witness1440 : BoundedSquare 10 12 :=
  LiftTwo.bounded 10 12 Ex1440.P 1530 Ex1440.ops (by decide) (by decide) Ex1440.check

theorem witness512 : BoundedSquare 8 8 :=
  LiftTwo.bounded 8 8 Ex512.P 567 Ex512.ops (by decide) (by decide) Ex512.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2197
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1440
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness512
