import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H3_R1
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
namespace Friedland.Binary.Ex3468
def P : Array Point := #[(3459,50495,99347),(3647,55126,5307),(1061,126546,67014),(1991,53076,120355),(3211,108771,39756),(3965,62469,46931),(2390,116872,119029),(895,66151,18255),(1155,18317,99065),(389,81051,104780),(1027,129403,119243),(2182,128816,92429),(3319,78893,118249),(602,40652,12946),(2990,9666,117813),(3484,89652,43280),(1934,73376,13200),(1450,56908,41445),(2503,83942,119671),(838,126696,72421),(1954,58025,113418),(2136,34144,8164),(3298,120386,71920),(3752,1841,12226),(2948,110113,52275),(2910,108115,102898),(2737,81955,150),(2507,64695,108536),(3554,43665,31970),(2992,42626,92228),(3566,8256,25044),(3757,74385,29060),(978,105297,126818),(584,105275,71171),(1835,11956,10545),(4069,41951,114700),(2081,130807,122269),(2005,14295,39512),(2258,38154,92611),(512,71755,43615),(3337,120882,70817),(833,126333,104783),(2471,71727,77021),(1179,58326,12011),(2443,104587,50450),(1299,75452,31734),(1190,24101,24824),(3365,24476,4322),(2510,128621,86070),(1066,62460,9056),(368,88962,99301),(534,114921,19602),(3783,5065,110423),(329,117726,91662),(3781,108706,70858),(2800,51288,109821),(2889,68757,36128),(2138,106382,30868),(3480,28207,117315),(2784,77307,108169),(3891,54975,75982),(1128,59057,64574),(2705,84043,130582),(2869,120186,128774),(3250,46841,10797),(1329,80319,15120),(1993,76950,82595),(1374,110767,24954),(996,2125,95878),(1111,15354,92450),(904,48767,104148),(699,43587,55854),(3342,8152,13187),(3208,19184,112109),(2858,28676,5929),(3347,75218,83127),(3728,122752,70019),(2467,89207,9699),(110,16312,83231)]
def ops : ℕ := 0x1000002005fff00300800400600700900afff00c00b00d00f01000e01301701201101401801901601c01501b02101a01f01d02202301e026020025024fff02a02702802902b02c02e03102d02f033030032fff03403503703803b03603903c03d03a03f04004103e04304204404504704804604b04d04904c04e04a04ffff05505105305405005605205905706005805a05b05c06105dfff05e06406306205f06706806506606b06a06906e06d06c06f07107307207407507007607707b07a07807cfff07907e07d07f08008208408108308608a08c08508808908bfff08708e08d09008f09209109509309409609909a09709b09809c09d0a209e09f0a30a00a10a60a90a40a50a80ab0b00a7fff0aa0ac0ae0ad0b20b10b30af0bb0b50b40bd0b60b8fff0b90ba0be0bc0c00c10c20c40c30bf0c50c80c70cd0c90c60ca0ce0cf0d00cc0d20d40d10d50d3fff0d81230d61240d712112612512712212812912a12b12c12d13012ffff13113413513213312e13613913713813a13b13e13c13d14013f14114214514414314614a14b0da147148152fff14914c15014d14e14f15115415315515615915715815a15b15cfff15d15e16016116315f16516216716a16416616816916e16b16d16c17117217416f1700d9173fff17517617717817a17917b17c17e18018218118617d17f18afff18418518718d18318818918c18e19118b18f19019419219619319519719819a19919b19c19d19f0dffff19e1a01a61a21a11a31a71a81a41a51a91aa1ab1ac1ae1ad1b1fff1b01b31af1b41b21b61b81b51b91b71bc1ba1bb1c31bd1c21c01bf1c11c41be1cc1c91c51c71c60ddfff1ca1c81cb1cd1cf1ce1d21d41d01d11d51d71d31d61d91db1de1da1dcfff1dd1df1e21e11e01e61e51e41e31ea1ee1e91ed1e71e81eb1ef1f01f11f41f51f21f31f60dbfff1fa2481f71fe2421f824324424524724924624c24a24b24f24d25124e250252fff25425325825525725925c25625e25d26025a26126225b25f2632662672642651ec0cb269268fff26d26a26b26c26e27127027626f273275272274277fff27827927a27c27d27b27e28028127f28328228428528628828c28928a29228728b28d29028f2911fb0e0fff28e29329729429629529929829c29b29d2a02a12a22a429afff29e29f2a82a32a92a52a62a72aa2ae2ab2b22ad2ac2af2b12b32b02b42b52b72b92b62b82bc2bd1f90e22ba2bb2befff2c32c02bf2c12c22c52c42c82c62c72c92cb2ccfff2ca2cd2ce2cf2d02d12d22d62d42d92dd2d32d72d52d82db2da2dc2de2df2e02e52e12e22e72e62000e12e42e82e3fff2ec2e92ee2ef2ed2f02f12f32f22f42f62f72fb2f5fff2f82fc3002ff2fd2fe30130230330430a30630930530730830b30c31130d30e30f3123153141ff0defff31031331631931a31731b31831f31d31c365366363368364fff36736a36b36d36c36e36f36937337037137237537437637737837938037a37c37b37d3853823202040e3fff37e37f38138338438938638738838a38b38c38e38f38d390fff39139339239639839439a39539c39739b39939d39f3a139e3a23a33a43a03a83a63a93a53a73212010e63aafff3ad3ab3af3ac3b03ae3b13b23b33b43b53b83b63b73b93bbfff3ba3bc3bd3be3c03bf3c33c53c23c13c43c73c63c83c93ce3ca3cc3cb3cd3cf3d23d03d33242030e7fff3d13d43d53d63d73d83d93dc3da3dd3db3e03df3de3e13e33e6fff3e23e43e73e53e93ea3e83ec3eb3ef3ed3ee3f03f13f23f33f53f43f63f73f93f83fb3fa3222020e4fff3ff3fc3fe4014034084023fd40040440d40540640740b40afff40940e40c41241340f41441041541141941641741841c42241b41d41e41f4234214244254203232070effff32542742642c42942a42b42842f43042e42d432433431435326434fff43843743643b43943d43c43a43e44044248444148548848648948748a48b49048d4443272060e548c48efff49621049149448f49249549349849949c49749a49efff20849d49b49f4a04a24a44a14a34a54a64a84a94aa4a74ab4ac4af4ae4b14ad4b24b34b44433292090e84b7fff4b04b64ba4b54b94b84bb4be4c14bd4c24bf4c54bc4c3fff4c44c04c64c84cc4c94cd4c74ca4ce4cb4cf4d44d24d04d54d84d14d64d34d74d94dd4df44532a2050f0fff4da4db4dc4de4e04e14e44e34e94e54e24e64e74ea4ed4e84ecfff4ef4f34eb4ee4f04f14f44f54f24f64f84fb4f74fd4f94fe4fa4ff4fc50050150250344633020f0eefff21150550450650850b50750a50d51150950c50e50f513512fff5145165101fc51551751851b51951d51e51f51c51a52252152052352552452652952752b4513282120f1fff52852c53253152d52e52f53052a533534536538535537539fff53a53c53d53f53e54054154354454554254854c54a54654954b54d54754f54e55455355644732b20a0e9fff55055155855b55255755a55955d55e55c5555a655f5615635655a75a95a5fff5aa5a85ac5ad5ae5ab5af5b05b15b25b45b55ba5b65b35b85bf5b95b756043f31e1fd0dc5bb567fff5bc5bd5be5c15c05c35c45c55c75c65c95c25ce5cafff5625c85cc5cb5cd5d05d15cf5d35d25d55d65d95d45da5dd5dc5d75df5d85de5e25e55694483332130f2fff5e05e15db5e75e35ed5e45e65eb5ef5e95e85f25f05ea5eefff5f15f35ec5f45f85f75f55f95fa5f65fc5fb5fd5fe5ff6016046026006036056096075644493312150f444b606608fff60b60a60c60d60e61160f61061261361661a614452fff61861561761961b61d61e61f62061c62162262462762662362562a62862b62962d5684533322180f7fff33444a62c62f63063862e63163463363263763563663a63bfff33945764063964163c63d63e63f64264364664764464e64564864a64964b64f64d6505744563352140f3653651652654fff65965565765665865a65b66365d65f65e660661665fff66266a66466666766866966f66c66b66d67067266e67167467767a6736786795664553362160f567d675fff67b67667e67c68568368268468968768668d68c6886ca68afff6c667f6c76cb6c96c86ce6cc6cf6d06d16d56d86d26d36d46cd6dc6d66d968b56b45433a2190f86d76dafff6dd6db6df6e16e06e36e26de6e66e46e56e76e86ebfff6ed6ee6ea6ec6e96ef6f16f36f06f26f46f66f56f96f76f86fa6fb6fc7006fe6ff69456a45b33d21c0fb695fff7026fd70170470370770570670870970b70d70c70e70ffff69671070a71171571371471671771271971871a71b71f71d71c72272071e72372169757645f33e21d0fc57272472bfff72972772672872572a72c72d72f72e730732731735fff57373373473673773873a73973e73d73c73f73b74274174374074774474574669857545e33f21e0fdfff74874f74c74a74974b74d75174e75075475575375275775afff75975b75875c75d75675e76675f76276176776076876376576476c76d76a76b76f69d57745833b21a0f9fff2ea64c76e76977177277377077477577677977777f77877cfff69977b78077a77e7852eb78178278478378678978878a78778b78f78d78c79478e69f57c45a33c21b0fafff79079179379679579279a79879979779c79e79f7a079d7a4fff7a87a67e77e87e97ea7eb7ee7ec7f17ef7ed7f07f47f57f37f77f87f67fa7f97a369a5794593382170f67b7fff7f27a57fb7ff7fe7fc7fd80080180380880780280d805fff7ac80480679b80980c80a80e80b80f81081181281481581381a81681c81b8177b569b57845c3412200fffff81d81881f81e8198218228207a182382482682582c8298277abfff82a82b82e82f82d83383182883083283583483683b83783a83983c83883e7b469c57a45d34222110056cfff7a27a783d84183f84284084584384484884784a8498467ba57b84bfff7ad84e84f84d84c85085185285385485585685885985b85785a8617a968e56d44f32e20d0ecfff85d85c85e7b686385f86086686286486786886586a86b872fff7bb86986d86c87086e87586f87187487387887687787987a87b87e87c88187d7c569e57d460337222101fff88088b88388588688288787f88488888a88988e88f89189088cfff89389889289489789a89589689f89989b8a089c8a29088a18a58a48ac8a37b869357e4623432231028a98a78a8fff8a68ab8aa8b48ae8ad8b08af8b38b58bb8b78b98b88b68bafff8bc8bd8bf88d8be8c18c58c68c28c88c48c08c78cc8cf8cd8c98ca7aa68f56e44d32c20b0eafff8da8d557f8d68d78ce90a90990e90b91190c90d90f910912fff58591b91391791491591991a91692091c92191d91e91f9229249239289268d07d66a0584473344231110fff8cb8d992a92592792b92d92f92c92e930931932935933934fff8d88d393993c93693793893b93f93d94293e9419439409449469459489478de7b96a158146434522410394994afff3528e194c94d94e94f950951954955952956953958fff8e095795e95995a2fa96096195d96296396495f96596796896696c96b96e8db7c16b55964633542331127b07b2fff95b44c96996a96f97097297397497697197597a9787bd4657bffff97b97797f97c97997d98098198398298498798698598c98998a8d17ae69056f44e32d20c0ebfff5836a58dc98898b99098d99299398e99199499599999699a6a6fff9975709988e699c99b99e99d99f9a39a59a49a19a6a299a29a8a839aa8df7c66a45804683472261057be7c0fff9a99a79ae9ac9ab9af9b09b29b39b49b59b79b69b87c8fff7c29b99ba9bc9bd9be9bb9c09c39c49c79c59c69c89cb9c99d6a2a9d58e97c76aa586466348227106fff9cd4699d49ada2ea2b8dda2f9d7a2ca2da30a34a33a31a35475fff8f79daa389dba3aa3da32a3ba3fa3ea3ca45a40a49a41a43a46a429d88e87c96a258946a3492281079de9d99dca4da4ba44a53a4ea4cfffa52a4fa50a51a55a54a5cfff9e0a5a9e7a569caa5da57a5ea5fa62a7ea63a60a61b5ba65a64b4aa669dd8ec7d96b7597476355234113fff8b18e2a6ea67a6ba6da6fa70a72a68a78a76a71a73c6cb5efffa74a758d2a778b2a84a80a79a7fa7cb6ca82a87a89b4bc6bc7cb5ca819f68f97da6b85944773562351146b9fffa8aa88a85a91a8fa90a92a86a8da93a96b6fb6eb6dc6efffa95a94691a97a99a9aa9ba9eaa3aa1ba1aa2c8da98b60b4db70b71aa09f78eb7ca6a9588467346225104aa49c1aa5fff89daa6ab3aa7b4eab2ab5ab1c6fc9eab7c7dc8eaa98eaab49e5ab6b80fffab8ac2bb3b91b9fba2c9fc90c7fc70cafbd5ac49bf89e77d65c53b41a2f91d80b7fff58a7bc9dfabaabc9e8abbad3ac7ac8c80ca1cb2b4ccc1cc0fff5877c39e19f8acaac6ad6b4fb72b50b5fcb0ca0c8fc7ec6dcc2b61ad79e98fa7d86ba5984783572361158ed9e6b52b51fffb53b7e9f9b7fabdb7dc92ca2cd4cb3cd2cc58fbfffac39faad49ccb73b5db81b63ba3cc3cb4ca4c93c81c71cd1ba0ad89fe8e77cb6ae58b46c34b22a109fffacb7af6abac5accad9ae6b82b62b83b84ba4be6bb2bb1bb06a8fffadc7b1aaab75ae9addb64bc2ba6ba5b86b88b74b66b55cc6bb4ae49ea8f17cc6a758d46d34c22b10afffaab6ac9ecaacab9ac9acdaa8ae5aeaad5ae8adaaebaf6ae7fff6af9fcaf5afeaedadead2ac0ab0a9fa8ea7da6ca5ba4aa39ca3bc4af7a088f87d76b6595474353232111fff9fbbb5bc3aefbb6bc68eebc1bc5c82cf8c91cc4cd7cf4cf3fff8f0b8f9fdb06ba8bc8bd3bb7bc7cd3cc7cb6ca5c94c83c72cf9be4b189ff8fc7dc6bb5994793582371169d0fff9e2a0aadbb92ae3b90b85bd4bd2ba7bf8bf7bf6bf5bf49cefffa01af39e3c05afabe3bd6bcabb9baab8eb89b78b67b56cf5bfbb17a078ef7ce6ad58c46b34a2291087dbafbaeefffb9ab77af0b97b93b95b94b99bb8c08bbcc28c27fff7cdaf4b09aecc06bfabe7bd7bccbbbbacb9bb8ab79b68b57cf6c2aaf89ed8fe7dd6bc59b47a35923811759afffa049eeaafadfbceb96babcd5cfacd6d08d07cb1d05d04fff58e9d2a09afcbecc0eb07cfcbfdcdacc9cb8ca7c96c85c74d0ac30b1aa039007df6be59d47c35b23a119fffb08be8be9b0cbeebe5cebbd8cd8ce8ce7ce6ce5ce4ce3ce2b19bcdbd9fffaf9beac00d06cfbc07cd9cc8cb7ca6c95c84c73ce9c29b0a9ef8d47b369257145032f20e0edac1ad1a0bfffaceb04affb20b1fb1eb1db1cb1bb2bb2ab29b289f2fffb22b0fb02af1ae0acfabeaada9ca8ba7aa69a58a47a36d0dbdbb31a108f37cf6b159046f34e22d10cfff7d29cfae2b0dbebbf0d1ed0cd0bd1bd09d19d18d17d16d15fff7d0a0db00b2cc2bc0bd0ecf7ceccdbccacb5ca8c97c86c75d1dbefb0e9d18fd7e26c15a047f35e23d11cfff9f0bf9c09bddbffcfdd2fd1ad2dd2cd2bd2ad29d28d27d26fffbbdbdf9ebc01c2dd1cd0fcfecedcdcccbcb9ca9c98c87c76d31c0cb2ea0e9047e36c25a148035f23e11dfff6808c3c12c11c10afdc1fbc9c1dc1cc1bc1ac19c18c17c16fffb0b8e3c2e681c0dbfcbedbdabcbbbaba9b98b87b76b65b54ceac1eb2fa0c8ff7de6bd59c47b35a239118fffa059f3a25a00a0fa11a21a20a1fa1ea1da1ca1ba1aa19a18fffa12a029f59e49d39c29b19a098f97e96d95c94b93a929918cbac21b10a229017e06bf59e47d35c23b11afff8e4b21c45bdec43bdcc41c40c3fc3ec3dc3cc3bc3ac39c38903b2dfffc2cc23c0ac02bf1be0bcfbbebadb9cb8bb7ab69b58d1fc44b27a068e57c46a358246134021f0feb12b11fffb24b23b26b32b42b41b40b3fb3eb3db3cb3bb3ab39fffb30b25b14b03af2ae1ad0abfaaea9da8ca7ba6aa59a48a37d2ec2fb44a239027e16c059f47e35d23c11bfffc24c32c34c33d20d63d62d61d60d5fd5ed5dd5cd5bd5ad59fffc0fc42bfec20d30d23d12d01cf0cdfccecbdcacc9bc8ac79d67c31b43a269057e46c35a248136023f11eb16fffd56b139f1d53d52d51d50d4fd4ed4dd4cd4bd4ad49d48b46fffd669f4b15d33d22d11d00cefcdeccdcbccabc9ac89c78d55c35b35a148f57d46b359247135022f10ea24fffd89d88b45d64d85d84d83d82d81d80d7fd7ed7dd7cd7bfffa16d68d57b33d35d24d13d02cf1ce0ccfcbecadc9cc8bc7ad86c46b47a279067e56c45a348236124011ffffb37c13c56c22c54c53c52c51c50c4fc4ec4dc4cc4bc4ac49b48fffc47c36c25c14c03bf2be1bd0bbfbaeb9db8cb7bb6ab59d34c57b36a158f47d36b259147034f22e10dfffc69c68c67c66c65c64c63c62c61c60c5fc5ec5dc5cc5bc5afffc58c48c37c26c15c04bf3be2bd1bc0bafb9eb8db7cb6bb5ad8ac6ab49a289077e66c55a4483362241120b05d46d45d44fffd42d41d40d3fd3ed3dd3cd3bd3ad39d38d37d87fffd65d54b01d32d21d10cffceecddccccbbcaac99c88c77d43c55b34a138f27d16b058f46e34d22c10bfffd79d78d77d76d75d74d73d72d71d70d6fd6ed6dd6cd6bd6ad8bfffd69d58d47d36d25d14d03cf2ce1cd0cbfcaec9dc8cc7bd7ac59b38a178f67d56b459347235123010f
open Friedland.Binary.PivotSteps
def mask := geometric 3468 3634
def z0 : State := (groupRows 3468 46 (row 12 17 17 P) 79 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3468 mask 150 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3468 mask 150 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3468 mask 156 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3468 mask 156 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3468 mask 163 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3468 mask 163 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3468 mask 172 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3468 mask 172 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3468 mask 182 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3468 mask 182 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3468 mask 194 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3468 mask 194 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3468 mask 208 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3468 mask 208 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3468 mask 226 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3468 mask 226 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3468 mask 250 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3468 mask 250 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3468 mask 282 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3468 mask 282 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3468 mask 331 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3468 mask 331 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 3468 mask 414 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 3468 mask 414 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 3468 mask 606 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 3468 mask 606 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3468 mask 292 z13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 17 17 79 P 3626 ops=true :=
  PivotSteps.verify_of_pass 12 17 17 79 P 3626 ops (by decide) (by decide)
    (PivotSteps.append 3468 mask 150 3476 z0 z1 step0 (PivotSteps.append 3468 mask 156 3320 z1 z2 step1 (PivotSteps.append 3468 mask 163 3157 z2 z3 step2 (PivotSteps.append 3468 mask 172 2985 z3 z4 step3 (PivotSteps.append 3468 mask 182 2803 z4 z5 step4 (PivotSteps.append 3468 mask 194 2609 z5 z6 step5 (PivotSteps.append 3468 mask 208 2401 z6 z7 step6 (PivotSteps.append 3468 mask 226 2175 z7 z8 step7 (PivotSteps.append 3468 mask 250 1925 z8 z9 step8 (PivotSteps.append 3468 mask 282 1643 z9 z10 step9 (PivotSteps.append 3468 mask 331 1312 z10 z11 step10 (PivotSteps.append 3468 mask 414 898 z11 z12 step11 (PivotSteps.append 3468 mask 606 292 z12 z13 step12 lastStep)))))))))))))
end Friedland.Binary.Ex3468

namespace Friedland.Binary.Ex3328
def P : Array Point := #[(6918,25248,49674),(7293,27563,2654),(2122,63273,33507),(3981,26538,60178),(6421,54386,19878),(7929,31235,23466),(4780,58436,59515),(1790,33076,9128),(2309,9159,49533),(777,40526,52390),(2053,64702,59622),(4363,64408,46215),(6638,39447,59125),(1204,20326,6473),(5979,4833,58907),(6968,44826,21640),(3868,36688,6600),(2899,28454,20723),(5005,41971,59836),(1676,63348,36211),(3908,29013,56709),(4271,17072,4082),(6595,60193,35960),(7504,921,6113),(5896,55057,26138),(5819,54058,51449),(5474,40978,75),(5013,32348,54268),(7108,21833,15985),(5983,21313,46114),(7131,4128,12522),(7513,37193,14530),(1955,52649,63409),(1168,52638,35586),(3670,5978,5273),(8137,20976,57350),(4162,65404,61135),(4009,7148,19756),(4516,19077,46306),(1023,35878,21808),(6673,60441,35409),(1665,63167,52392),(4942,35864,38511),(2357,29163,6006),(4885,52294,25225),(2598,37726,15867),(2379,12051,12412),(6730,12238,2161),(5020,64311,43035),(2131,31230,4528),(736,44481,49651),(1067,57461,9801),(7565,2533,55212),(658,58863,45831),(7562,54353,35429),(5600,25644,54911),(5778,34379,18064),(4275,53191,15434),(6959,14104,58658),(5567,38654,54085),(7781,27488,37991),(2255,29529,32287),(5409,42022,65291),(5737,60093,64387),(6499,23421,5399),(2657,40160,7560),(3985,38475,41298),(2747,55384,12477),(1991,1063,47939),(2221,7677,46225),(1807,24384,52074),(1397,21794,27927),(6684,4076,6594),(6416,9592,56055),(5716,14338,2965),(6694,37609,41564),(7455,61376,35010),(4933,44604,4850)]
def ops : ℕ := 0x2fff00100400300500900600800700a00b00c00f00d00e010fff01101201c01301401501701601801d01f01902001b01efff01a02102202502302402602702802902c02a02b02d02f03102e03003503203803303703403603903a03dfff03e03b03f03c04004104404304504204804604704c049fff04d04f04a04e04b05005105405605505805305205705a05905e05b05d06205f06005c06506106306606406906806a067fff06b06c06d06f06e072070074073075071076077fff07a07907807c07d07e07b08007f08108208308408508808708608908a08f08d08b08e08c091090fff09209509809909309409609d09a09709f09b0a10a30a009e0a6fff0a50a20a40a70a90a80aa0ab0ac0ae0b00b10b20ad0b31020b50b40b61030b910110010510c0b7108104109fff10710610a10d10b10f11010e112111115114118119113116fff11a11b11711d11c11e11f12112012312212612512412712812912a12b12d13012c12f0b8131fff13212e13413713313513613813913b13c13e14213a13dfff14013f14114314414614514914a14714814b14c14f14e15014d1531561511541571521551581590bafff15a15b15c15d16115e16015f16416516616216316716a169fff16b16816c16d16e17016f17217317417617517117917717a17817d17c17b17e17f1801811831840bdfff18618518818c18718a18218918f19118b18d19218e193190195199fff19419619719e19819b19d1a019a1a519f1a11a21a61a31a71a41a81a91ac1ad1ab1aa1b10bbfff1ae1b31b01b21ba1b41b61b71bb1b81b51b92001bd206201203205204202fff20720a20820920c20b20d20e20f21321021121221621421721521921821d21b1af0af21c21afff22221e22421f22022322522122622722822a229fff22b22f22c23022d22e23323223123423523723623823b23923c23d23e24324123a24024224423f1bc0bcfff24824524624724a24b24c25024925124e24d252253254fff24f25525925a25625c25825725b25e26025d25f26126326226426926626826526a26d26726b26c1be0be26f270278fff26e27527227427627127327727b27927d27afff27c28128027e27f28228328528428b28628728928d28a28e28829128f28c2922902932962942971c00c0295298299fff29a29b29d2a129f29e2a02a22a32a62a42a52a7fff2a92ad2a82ab2aa2b32af2ac2b22b02ae2b12b42b52ba2b73013002b62b83023042b93032c01c10c1fff2bb30530630730a30b30830930c30d30e30f310311313fff31231431731531831631931a31b31c31d31e31f32032132532732232332932632432a32b3282bd1c20c2fff33032c32f33132e32d33733233333b33433633933a33dfff33833e33c33533f34034334234634434134534834734934a35034b34c35334d34f34e3543522c11c30c3357fff35535135635835935a35b35d35c35f36135e362360363fff36436636936536a36736837436b36c36d36e37037336f37137537637737837237a37b37c2bc1c50c5fff37d37e38238137937f38038338438538838738a38c389386fff39038b39239638d39339439139739539e3983993a439f39a3a23a03a539b3a33a93a13a62c21c60c6fff3a73a83ac3b23af3aa3ab3b13ae3b03ad3b53b33b43b6fff3b73ba3b83b93bb3bc3c03bd3be4003c23c540340140240440540740640840940a40b40d3c12c51c70c7fff40c40f40e41041241341b41641841141541441741941c41a41dfff41e41f42042142242542342442842a42b42642c42742942d42e43043142f4324333c42c41c40c4434435fff43943743643a43b43c43e43843d43f441440443fff44444744244844544644944b44a44c44e44d45045145245344f45845545645445745945b3c62c31c80c845ffff45a45c46245d46146045e46346446546746846a466fff46d46946c46b46f46e47747247047147447647547a47c47347947847b48547d47e47f4823c32c61c90c9fff48048348648748448a48148849048948c48e48b49148d494fff49548f4934964974924984994a049f49d4a149b49e4a34a24a44a54a64a84ab4a94aa3c72c71d10d1fff2c94ac4b04ad4ae4a74b44af4b14b24b34b64b94b54b7fff4ba4b84bb2be4bc4be5014c45024c14c750050350450750550650850b50950a50c50e4bd3c92d01d00d0fff51150f51050d51551651751351251d51451851a51c519fff51e51b51f52152252052352652452552752852c52952b52f52a52e53052d5335315324c33c82d11d20d2fff53453553653953753a53c53d53b53e54554053854353f542547541544fff54a54654954b54854c54f55054e55154d55255355455555655755855a4bf3bf2bf1bf0bf55b55ffff55956155c55d55e562563567566568564560565fff56956b56a56c57656f56e56d57257157057357557457857757957b57d57a57c57e5804c23d02d21d70d7fff58157f58258358658458558c58958858a58d58758b58efff59159059258f59559659459859759959b59a59359f59d59e5a05a15a25a35a65a75a44c03d12d61d60d64c55a55aafff5ab5a85a95ae5ac5af5ad5b05b25b65b45b14c8fff4d15b35b95b549a5bc5b75bb5b85be5bd5ba5c46005bf5c05c15c26016026035c84c93cb2c81cb0cbfff3d24c66045c760660860560760960b60a60e60c60d610fff3d64d061261560f61361861161661761461961b61a61d61c62062361e62161f6245c54d43d42d41d40d4626628629622fff62c62563062d62b62762e63162a63462f633632fff63563863663a63763b63964163c64063d63e63f64364464264a64764664c5c34d73d82d81d80d8648649fff64565165264e65064f64d65464b655653656657659658fff65c65d65e65a65b66065f66266366466166766566966866c66b66667066a5d14d23d52d51d50d566f66dfff67266e67367167667467867f67567767967b67efff67a67d67c68068268168468968368568668768868b68c68e68f68a6916906926935c64dc3dc2d71dc0dc694fff69869569669769b69969a69f69d69e6a16a26a56a0fff6a36a76a46a86a66aa6a96ab6ae6ac6af6ad6b06b16b26b36bb6b76b46b56b96b65d34d33d32d31d30d35d06bc6b8fff6bd6ba6c16c46c06c56c26c86c76c36c66c96d1fff5c97027006d070170470370670570770870970a70c70d71070b70e71170f6d25d24d53db2db1db0dbfff71271371771471871971a71571e71671c71b72271f71dfff72072172372472672872572972772b72e72a72f72c72d7327307347397367356d35d44d63d72da1da0dafff38e68d73173373773873d73a73b74173c74574074273efff6d574374773f74474d38f74674974874a74b74c74f74e7507517527537567576d45d64d83dd2dc1dd0ddfff75475575975d75875a75b75e75c761763760762766764fff75f76576776976876a76d76e76b76c77076f77277377177577477877677777a6ca5ca4ca3ca2ca1ca0ca779fff77c77d77b77f77e781780785783782784786788789fff78a79278c78779078e78b78d78f79579379679179879979779f79a79479b79d6d65d84da3e12e11e10e1fff79e7a37a67a17a07a27a47a57a97a77a87aa7ae7ab7ac7adfff7af7b17b07b27b47b37b57b67bc7b87b77bd7b97ba7bb7c07c17be7c27c46d85d54d93d92d91d90d95cbfff7bf7c37c78008017c880480b80280580680880c8077c95d9809fff7d180380d80a80e81281180f81381081581681981781b8188147c56cb5ce4ce3ce2cb1ce0cefff81a81c81d7d482081e82182281f82382682582782482afff7d082982d82c82882f82b82e83083283383483583683783983d83183a8387d26d75d74dd3e22dd1e20e2fff83b83c84284183e83f84084584784384484884684a84b84dfff84984e85084c84f85285185685585385985885785d85e85b86285485c7d66d95db4db3e02e01e00e085a861867fff86386085f86586486986686a86886c86b86d86e86f870fff87287187387487587687787c87887987a87d87e87b87f8808817c66cc5cc4cc3cc2cc1cc0ccfff8888835da88288988488588688788b88a88c89188e88dfff5e088f89489889389989289089589689789d89a89e8a089f8a18a28a38a47da6da5dc4e13e42e21e40e4fff8a58a78a68a98ac8aa8b08a88ad8b58b48b28b38b18b6fff8ab8b78bb8b88bd8b98bc8c18c08ba8c28c38be8c48c68c98c58c78c88ca7d86dd5dd4de3da2de1de0de8cb8cefff3de8d18d08d58d390590290790090190b9038d4fff8d990490690890a39d91090990c90e90d9129119159139169149189178d27d36db5de4e33e32e31e30e37cc7cefff9194cb91a91b91e91c92191d9209259239229247db4e07d5fff92692992792892b93193393292d92c92e93492a9399309358cc7ca6cd5cd4cd3cd2cd1cd0cdfff2e46e08d693693a94093793893b93c94394194293d9446dcfff93e2ce9478d894694894594994a94b94c95194e95094d952a119558da7e16e15e14e23e52e51e50e57d97dcfff95395495695795995895e95d95a96195b95c9647e0fff7dd96396096296596696896996a96c96796b96e96d9719709759738db7e26de5e24e43e62e61e60e6fff9724e697497c97b9768d7977a10978979a13a14a12a204e5fff8e597d97e98097a98198398298498898798598998698ba17a1598a8e07e36e35e44e73e72e71e70e798c98d99098e995992991994993fff998a229969999a1a16fff9a099799a99b99d9a29a39a99a49b1a409a59a6a189b09b3b01a239b28e27f06e55e54f03f02f01f00f0fff8ae8dc9a79b69b89bba07a009b5a03a01a0ba02a05a08fff9c0a048cda098afa0ea21a19a06a29a1ba30a0ab11b02a1aa1ea2a9b78f27f26f05f04f23f22f21f20f26f2fffa24a25a26a27a2ba31a28a33a34a32a39a36c11a35fffa37a3a6cea38a3ba44a50a3ea42a41b42a43a47b10b04a45a55a519d08f17e46e45f14f13f12f11f10f1a4699ea48fff89ba49a4ea4ba53a52b12a54a56a5ac01a59a588e3a579bca61a5bfffa65a60a62b14a4aa80c20c10c03c31b40a7099c89c79c69c59c49c39c29c19c09cfff5e67d79b4a63a649baa72a66a5ea68c04c21b05c41c00fff5e37de9b99d1a75a74a71a73a90b13b03c32c22c12c02c42b00aa09c18e47f16f45f24f43f42f41f40f48e69c2b15a76fffb18b209d3b17a78b22c14c13c52c51c308f0fffa799c3a7a9a8a7bb16a83b06b41c43c34c23c15c05c53b23a819d78e17e56e95e74e93e92e91e90e9fffa2e7cb6e6a85a84a82a91b07a88b24b21b26b43b51b446f1fffa897cda69a87a95a93b25b50b08b45b27b2ab1ab0ac45b52aa29c48ea7e66e25e94ea3ea2ea1ea0eafffa6a6e79d2a6ba92a86a8aa67a98aa5a99aa3aa4aa1aa6fff6ea9d6aa9ab0aa8a94a8fa7ea6fa5fa4fa3fa2fa1fa0fc24b53ab29c68f37f36f35f34f33f32f31f30f3fff9d4b54a77a96b56b608e7b55b62c25c74b61c72c55c40fff8e9b289e2ac2b32b64b72b46b82c54c46c33c26c16c06c75ba2ad29d88f47f56f55f44f53f52f51f50f59acfff9bd9e3a97b33a9ab30b31b66b70b65b63b92b91b909aafff9d5aae9beba1ab4b81b73b68b58b48b34b2bb1bb0bc71b93ab89da8e87e86e85e84e83e82e81e80e87f4ab5aaafffb3bb3aab1b38b37b36b35b47b4abc2bc1b4bfff7e7ac3ad1aa7b71b95b83b74b6ab5ab4cb3cb2cb1cb0cc73bc3ab39c78f67f66f65f64f63f62f61f60f65f5fff9dd9c8a6ea9bb6cb57b5bc36c76c44c83c82c81c50fff5ea9ae9e1ab6b88ba8ac1c78b98c58c48c38c28c18c08c85bc8ad39dc8f87f86f85f84f83f82f81f80f8fffac0b84b85ac5b8ab80c68b75c56c65c64c63c62c61c60aabb6bb76fffaafb86b96c80c77ba0c57c47c37c27c17c07c66b9ba9f9c98cf7cf6cf5cf4cf3cf2cf1cf0cfa7fa8e9e0fffa8babeab9ad8ad7ad6ad5ad4ae3ae2ae1ad09ccfffadaac8abcaaca9ca8ca7ca6ca5ca4ca3ca2ca1ca0cc88b78ae89e88ec7e96ec5ec4ec3ec2ec1ec0ecfff7ec9aba9eac6b87b8cc98c87c86c95c84c93c92c91c90fff7ea9e5abaae0bc0ba5c89c70c69c59c49c35c29c19c09c97b8bac79ad8f57fb6fb5fb4fb3fb2fb1fb0fbfff9cab94ba3b7ab9ac79ca8c94ca6ca5ca4ca3ca2ca1ca0fffb5cb7c9c5b9cbc5c96c8ac7ac6ac5ac4ac39c2ac1ac0acaaba6ae59e68fc7fc6fc5fc4fc3fc2fc1fc0fcfff6be8bfbacbabbaaab7bb8b67bb6bb5bb4bb3bb2bb1bb0fffac48ddbc66bfba7b97b89b77b69b59b49b39b29b19b09c67bb7ae69e48f77f76f75f74f73f72f71f70f7fff9de9cd9fc9d99e79e99f89f79f69f59f49f39f29f19f0fff9ea9db9cf9bf9af99f98f97f96f95f94f93f92f91f90fc3abbaac99f98f97f96f95f94f93f92f91f90f9fff8dead9bdcb7bbdab79bd8bd7bd6bd5bd4bd3bd2bd1bd08fbae4fffbc4bbcba4b9db8db7db6db5db4db3db2db1db0dc99bdbadf9df8df7df6df5df4df3df2df1df0dfacbacafffadcadbadeae9af8af7af6af5af4af3af2af1af0fffae7addacdabdaada9da8da7da6da5da4da3da2da1da0dca7bc7afa9fa8fa7fa6fa5fa4fa3fa2fa1fa0fafffbbdbcabccbcbc9acd9cd8cd7cd6cd5cd4cd3cd2cd1cd0fffba9bd9b99bb9ca9c9dc8dc7dc6dc5dc4dc3dc2dc1dc0dcddbc9af99fd8fd7fd6fd5fd4fd3fd2fd1fd0fdacffffccdacc9cbccacc9cc8cc7cc6cc5cc4cc3cc2cc1cc0afcfffcdc9ceacecacc9cc8cc7cc6cc5cc4cc3cc2cc1cc0ccccbcdaec9ec8ee7ee6ee5ee4ee3ee2ee1ee0ee9fbfffcfdcfcafbcdacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0fff9eecdecceaeacaec9ec8ec7ec6ec5ec4ec3ec2ec1ec0ecfabddafd9fe8fe7fe6fe5fe4fe3fe2fe1fe0fefffaeebadbecbbbbeabe9be8be7be6be5be4be3be2be1be0afefffbdebcebbebaeb9eb8eb7eb6eb5eb4eb3eb2eb1eb0ecadbedaed9ed8ed7ed6ed5ed4ed3ed2ed1ed0edfffbfebfdbfcbfbbfabf9bf8bf7bf6bf5bf4bf3bf2bf1bf0fffbeebdfbcfbbfbafb9fb8fb7fb6fb5fb4fb3fb2fb1fb0fcfebffaff9ff8ff7ff6ff5ff4ff3ff2ff1ff0ffabfcbecbdcbcfffcbacb9cb8cb7cb6cb5cb4cb3cb2cb1cb0cfbfffcdbccbabbcabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bcbbbebaeb9eb8eb7eb6eb5eb4eb3eb2eb1eb0ebfffceecedceccebceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0cfffffcdfccfcbfcafc9fc8fc7fc6fc5fc4fc3fc2fc1fc0fcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0ef
open Friedland.Binary.PivotSteps
def mask := geometric 3328 3510
def z0 : State := (groupRows 3328 45 (row 13 16 16 P) 78 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3328 mask 163 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3328 mask 163 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3328 mask 171 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3328 mask 171 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3328 mask 180 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3328 mask 180 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3328 mask 191 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3328 mask 191 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3328 mask 204 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3328 mask 204 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3328 mask 221 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3328 mask 221 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3328 mask 241 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3328 mask 241 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3328 mask 269 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3328 mask 269 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3328 mask 308 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3328 mask 308 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3328 mask 370 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3328 mask 370 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3328 mask 488 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3328 mask 488 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 3328 mask 676 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 3328 mask 676 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3328 mask 1 z12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 16 16 78 P 3483 ops=true :=
  PivotSteps.verify_of_pass 13 16 16 78 P 3483 ops (by decide) (by decide)
    (PivotSteps.append 3328 mask 163 3320 z0 z1 step0 (PivotSteps.append 3328 mask 171 3149 z1 z2 step1 (PivotSteps.append 3328 mask 180 2969 z2 z3 step2 (PivotSteps.append 3328 mask 191 2778 z3 z4 step3 (PivotSteps.append 3328 mask 204 2574 z4 z5 step4 (PivotSteps.append 3328 mask 221 2353 z5 z6 step5 (PivotSteps.append 3328 mask 241 2112 z6 z7 step6 (PivotSteps.append 3328 mask 269 1843 z7 z8 step7 (PivotSteps.append 3328 mask 308 1535 z8 z9 step8 (PivotSteps.append 3328 mask 370 1165 z9 z10 step9 (PivotSteps.append 3328 mask 488 677 z10 z11 step10 (PivotSteps.append 3328 mask 676 1 z11 z12 step11 lastStep))))))))))))
end Friedland.Binary.Ex3328





namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness3468 : BoundedSquare 12 17 :=
  LiftTwo.bounded 12 17 Ex3468.P 3626 Ex3468.ops (by decide) (by decide) Ex3468.check

theorem witness3328 : BoundedSquare 13 16 :=
  LiftTwo.bounded 13 16 Ex3328.P 3483 Ex3328.ops (by decide) (by decide) Ex3328.check





end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3468
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3328
