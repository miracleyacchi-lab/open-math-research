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
namespace Friedland.Binary.Ex2916
def P : Array Point := #[(69,149214,222150),(411,200219,16544),(131,30912,129876),(390,117832,123797),(334,99514,206760),(108,24605,127889),(15,234178,219091),(200,113448,159237),(391,201106,553),(357,116756,69817),(370,210194,59969),(303,247798,26799),(462,83213,8019),(12,6671,170275),(278,2414,246193),(452,99931,179958),(111,254029,110656),(372,7613,138315),(114,200200,114790),(481,129975,144929),(120,90624,60521),(347,57353,199478),(236,249626,75965),(475,5634,109100),(429,240195,145872),(473,168374,26215),(96,164982,260190),(371,225430,77697),(62,194812,87215),(459,189133,255133),(365,131282,245483),(496,110653,133096),(425,238600,175717),(98,79527,74491),(301,255185,231337),(256,221826,246655),(259,103116,154404),(437,9051,125889),(125,194965,209035),(207,108610,174259),(89,96240,143865),(452,184298,203382),(346,193519,98227),(45,115072,174001),(261,28294,204065),(84,136561,220189),(202,97131,128371),(376,7753,123030),(23,80880,184388),(435,257737,161169),(304,151566,103180),(332,44657,44196),(258,59491,257446),(7,201989,52303),(277,241196,225520),(281,60864,106026),(264,90132,249684),(434,151466,92609),(236,238487,70590),(338,143654,159632),(491,191208,1497),(197,205431,224645),(421,250255,232307),(481,194119,134349),(415,33882,135969),(399,147157,53867),(219,248964,14713),(247,228068,95614)]
def ops : ℕ := 0x2003004fff00000100600500800700900a00b00d00c00efff00f01001201401301101501601801701901a01d01e01b01f01c02002102202302602902802402702502b02a02cfff03602e02d02f030032033031037035038039034fff03b03a03d03e03c03f04004104304604704204904504a04804404b04e04c04f04d053050054051052055fff05605805705c05905b05d05f05a06005e061062067064fff06306806a06606906d06b06506e06f06c07007107307407507707207b07607807c07a07908307dfff08407e07f08608208008908108508808708a08c08e08b08f08d090092fff09109309409509909609709809a09c09d09b09f09e0a00a10a20a40a30a60a50a70a90aafff0a80ae0abfff0ac0af0ad0b00b40b30b50b20b10b60b70b80bbffffff0c10b90ba0bc0bd0be0bf0c00c30c50c20c60c80c40c70c90cd0ca0cb0cc0ce0d20d40cf0d1fff0d00d30d50d90d80d60dc0da0e00dd0db0e30de0e10df0e50e2fff0ef0ec0e40ea0eb0ed0ee0f40f00f20f50f70f10f30f80fb0f60f90fd0fe1001440ff1011470fcfff14514614c14914a14d14814e14b15015515214f154153156151fff15715815915b15c15a15f15d16316016116615e16216416516716a16916816c16b16d16f17010217317117517216e174177fff17617a17817917c17b17e17d17f180fff18118218318418518718618b18a18818918c18e18f18d19019119519219319719819619919a105fff19419e19b19c19f1a019d1a11a21a41a71a91a61a51ab1a81acfff1ad1ae1aa1b11a31b01af1b51b21b61b31b41b71ba1b91b81bc1bd1bf1be1bb1c01c21c11c31031c6fff1c41c5fff1c71c81cb1cd1c91cc1cf1d01ce1d11ca1d41d6fff1d71d3fff1de1d81d21d51d91da1dc1dd1df1db1e01e71e11e61e21ea1e31e51e81e91ee1e410410afff1eb1ec1ef1f31f11f01ed1f21f51f41f61f91fa1f71f81fcfff1061fd1fe1fb2001ff20220120320620520420720820920a20b20c21320e20d20f21021421110efff21221621521721821d22421a21c21f21e220221222226223228227fff22e22f23023223423123923523323623723a23b23d24023824424324228824628a28924111028bfff28d24728c29028e29129329228f29629429929529829c29a29d2a0fff29f29e29b2a52a12a32a22a42a82ac2a72aa2ad2a62b02ae2ab2b12b22b82af2b3245108fff2b624a2b42b52ba2c12b72be2b92bf2bd2bc2c02c22c32c42c5fff2c62c72cc2c82c92192cb2ce2d42ca2d02d12d32cf2dc2d22d62d52d82da2db2d72e12d924910f2dd2defff2e22e62e02e52e42e92e32e72ea2eb2ed2e82f02ee2effff2ec2f62f22f42fa2f32f52f72f82fb2fc2f12df2cd2bb2a92972fd2f92fe2ff300301304248113fff11130330624c30830230c30530730930b30a30d30e31231031424d112fff31631531331730f31131931a31831d31c31e31b32231f32032132732632332432525511424f328fff32b32932d32c32a32e32f331332330335333334337336339252fff33833b33d33c33e33a33f34334034134234634434534834a34935134734b34c34e25911734ffff35034d35235435535735335635935835b35a36135c360362fff36336437636536936637436a36837737537237337937b37a37c37d37f37837e385384380256115fff38a38738138938638838c38b38d39039738e3983cc3963cd399fff3cf3ce3d63833d03d53d13d23d33d43d83d93db3d73da3de3df3e03e13e33e23e43e539c253118fff3e83e73e63e93ea3eb3f03ec3ed3f13f23f33f43f53f63f83f93fbfff3fa4023f73fc3fd4043fe4033ff40540b40640740840940c40a40d40e41041540f39e25711b414fff41641741141841941a41b41c41e42141f42041d42242842342642a42742c429fff42b43142d42e42f43343243043443543943a43d43843c43b43f44036b2290e6254fff39a43e44544444644144344b44a44744c44d44e44f442450451fff25845345239b45445745545945845c45645d45f46145e46046646346246546446939d25a11dfff46746b46846a46f47247346e47547447047947747b47647147dfff47848048148248348948548648848448c48748b48a48d48e49649249549349449949839f25b116fff39239149749c49b49a4b64b74b84b94bd4c94ba5115105125193a33a4514fff51351651752051551a51851e51f52152251d52451c51b5235255265284bb39325110dfff52b52a52752e52952c52d52f53053153253353453553753853b539fff53a53653c53e53d54153f54354654054754854254454a54954b54554e54f5544ca3a025c11c122fff54c55154d55255055855355555b55655755c55a55955e55dfff56311e55f56056156556656256456756856b56a56956c56f56d56e5755735705724bc3a5261120ffffff4be57157647a57457a57957757f57b57857e58057c57d581ffffff47c5834c058258558458958658b58758d58858c59258a58e58f8dc5905935944cc3a125d119fff59759159559859659959b59a59c59e59d59f5a15a05a25a35a55a6fff5a75a85ac5a45a95aa5ad5ab5ae5af5b45b55b05b15b25b65b35b75b95b85ba4cd3a225e11afff5bb36c5bc5c05c35bf5bd5be5c15c25c45c55c75c85c65cb9005cafff5cc5c95cf36d5d15d45cd5ce5d05d25d75d55d65d85d95db5dc6795de6545e04cb3ad25f125fff49d3a65da5dd5e25ea5e35e15e85e95e55ec5ed5ee5eb5fa5fffff3a84cf5fb5fe5f05fc6015fd65860065765560260365665965b65e65c65f65a60c4db3ab260121604fff60565d66066566266166366766b66966666866d66a66c66f61e66e670672fff6745e467167367567767a67c67867b67d67f67e6816806826836064bf38223e0fafff26968468568a68668768960768d68b68c68e69068f69169d694262fff6926956966995e669c69869369769e69f6a86a06ab6a26a16a66a46a36a56084dc3b226e12afff6a76aa6a96ae6af6ad6b060d6b36b56b16b76b46ba6b28e28eefff6bd6b96b66bc6b85df6bb6bf6c06c46c26c16c36c98e18ef8dd6c76c56c66c860b4da3a9264123fff6cd6ca23c6cf6cc6ce6d26cb6d46d58f39266d86d38de902905fff6d96d66dc23f6d76dd6da6db6e06e16de6df6e46e58f48f08df6e69016e96ea60e4d03aa265126266fff4c14c46096ec60a6e86ed6e76ee6eb6f76f06ef6f26f16f326afff6104ce49e6f569b6146f66f96fa6fd6fb6fe6fc7016ff7056e39036f870060f4de3ae26b127fff70235d70370470970b70a70e70c7087117148f270d7107aa8f1fff70f71271371a71b35e71771c71d71e72072372d72e7417ac7228f89147b072461f4c23b1267132fff72172c73e61574079874479c72f7997ab8e08e48e59138f691271ffff73061172573173f79b74274379d79e79f7a079a7a18f58e38f79047ad7466124df3af26f12bfff4c86226186257477ae6d17a47a37b17b39297af9159167b5924fff4d26216137b65ef74a7b27bd7cf92a7337bc9189199078fa8e89089287bf7456204ed3ba26d133fff4c363161a7be3bb7c07ce7c27277c47c17f391b7f290690a8e6fff3b34dd61d7d05f374b7f47d27d191c7f57c37d391790b8f98e793b95c8057326234e03bc276134707fff75071671572674973574873475174c74d755752754763762fff75775a75674e73a72a7187066f46e26d06be6ac69a68867666495a95f7f67676444ee3bd279135395fff1097e26167297e07537d47c57c890991d93692794a925948fff63075910b91a3677647f791f91e9397e193892b93a94c95b990a4496c7f97656274e13c0278137fff4ec5d34ef6267d57c77197697d67d97e37fa7d77f87e4806807fff49f6244d176a7e67fe6287fd7fb8178087fc7e57d87c67b47a29a297e8047766334f23bf27713864327b75cfff80964280a80b80c80d81081a90c92092e92d949a20fff6356297688292257e780f8188e995d82893782aa5790d8fb92f93096183b7886484f33c227c13afff7867da76692c81680e81976b8ea93c93d94b94f94da34a33a32fff77476d81b82b73783a87094095095293f96096e9809ea9a4a21a2399281f78a6464c53be27a1365f2fff73682f9315f482c90e83194e96296596f970a47a22a45a567ea63662a77782dfff83c95395e9839719959c69a7a35a46a37a25a499b985e7385f54a037022a0e8789fff81c8fc94195495596494296797396d9cb9729819c89749effff7759eb83d9c79b49a399197f97696895193e93292190f8fd8eba5ba0e84d78b6454d73c127d139fff76f77181e62b82e81d76c943963966978a91979a59a58a68a8c78762dfff77b83e73983f84095697a969977945933975a4ba39a27a8f99484c77062f4e23a726311f74f4f1fff63963282282083282183083384284184f88584e8838824e4fff64761b78d8448468508458378258138017eb7dd7cb7b97a7a6a9ec8547786344f03ac268124fff85f75d87294476e97b985843982a5d993a69997a6ba7ca7ba7a7effff7727588608719849a8996a0f9b5a8d9f0a6ea5ca4aa38a26a7f9cc88477c6384f43b026c128773fff84962c6497ec8518347e97e88ad8ac8618738a98a88a78a6fff77962e6198868748628528478358238117ff7ed7db7c97b77a5a6da138aa78c64a4e53c428013cfff5f836e87573c9b78779b69869baa6fa80aa39b8a7da8ea9fa933c563b88777a9edfff8639a5989a109c9a90a7ea6ca5aa48a36a24a9e9bb87673b5f748f36f22b0e777dfff85b27e86b85885786485588a85386587a88888d8ba8b98b8fff77f8ab24e88987e8678568488368248128007ee7dc7ca7b87a6aa4a148bd78e64d4d43ca28113dfff88e9988b098b4e699d9ca88b9ceaa0ac8ac7aa1ac5ac4ac3ac28aefff4e788c9ee87d9579a698da11aa6a92a82a70a5ea4ca3aa28ac99d18bb78163d4f73b527112dfff86686872898c98a869988987ab8a81ab6ab5aa2ab3ab2ab1ab07918b38be88f9f59befff99bacda19aa9a94a85a73a61a4fa3da2babb9ad86d72b5e74a135f21b0d7fff22c4b34b24b14b04af4ae4ad4ac4ab4aa4a94a84a74a64a54a42864f64ea4d54c6fff4a249047e46c45a4484364244124003ee3dcab49c087873d5f94b437122d0e99f18b199986c9d3fffa979f2879ac6aedaecaebaeaae9ae8ae7ae686afff8af99a9d087c9f99acaccab7aa8a96a84a72a60a4ea3ca2aaf09f48b277e63a4f53b427012c8598918b5fff9f79f6b39aba9f3acab35b34b33b32b31b30b2fb2efff85a8b48909f89c1af39afacfabdaaba99a87a75a63a51a3fa2db36a128bc79264c4d63c628213e79064efff99eb17a15af1b149bdaeeaa5b10b0fb0eb0db0cb0bb0afff637b3a7809cd9bcaf29a9aceabcaaaa98a86a74a62a50a3ea2cb11a168bf7956514e93c928514175efff99c9aaae1ae0adfade9abadcadbadaad9ad8ad7ad6ad5ad4a1afffb3d75fb129c2af599fad1abfaada9ba89a77a65a53a41a2fae39b08c078263c4f83b627212e9c3142b075f6b05b04b03b02fffb00affafeafdafcafbafaaf9af8fff129b379cfb135f1aefaddacbab9aa7a95a83a71a5fa4da3ba29b01a178c178f64b4e33c327f13bfff8c39b19d4a099aea07a06a05a04a03a02a01a009ff9fe9fd9fca1dfff9fb87f9d59c59b39a198f97d96b9599479359239118ff8edb19a0b8c778363f4fb3b727312ffff50e50d4e84f950a5095085075065055045035025015004ff4fefff4fa4eb4d94c74b54a349147f46d45b4494374254134013ef3ddb3ba1b8c579364f50b3c728313f761fff8a38a28a18a087b89e89d89c89b89a8998988978968958947968c48b6fff89288086e85c84a8388268148027f07de7cc7ba7a8b159bf89f75b6174d338f24b107fff9d2b2ba0ab29b16b27b26b25b24b23b22b21b20b1fb1eb1db1ca18fffb389d7b1bb09af7ae5ad3ac1aafa9da8ba79a67a55a43a31b2da0d8c27856414fd3b9275131b3ffffb4f63eb4db4cb4bb4ab49b48b47b46b45b44b43b42b41b40652fffb3eb28b1ab08af6ae4ad2ac0aaea9ca8aa78a66a54a42a30b50a088c87846404fc3b82741309e9fff9e79e69e59e49e39e29e19e09df9de9dd9dc9db9da9d99d8a1ea0c9fafff9d69c49b29a098e97c96a9589469349229108fe8ecb2c9e88a476061c4d839425010cb51b62b61fffb5fb5eb5db5cb5bb5ab59b58b57b56b55b54b53b52fffb4eb3cb2ab18b06af4ae2ad0abeaaca9aa88a76a64a52a40a2eb60a1c8c679465050c3c8284140fff8da8d98d88d78d68d58d48d38d28d18d08cf8ce8cd8cc8cb8cafff8c98b78a589388186f85d84b8398278158037f17df7cd7bb7a9b63a1f8db79765350f3cb287143
open Friedland.Binary.PivotSteps
def mask := geometric 2916 3060
def z0 : State := (groupRows 2916 45 (row 9 18 18 P) 68 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 2916 mask 212 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 2916 mask 212 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 2916 mask 228 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 2916 mask 228 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 2916 mask 248 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 2916 mask 248 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 2916 mask 274 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 2916 mask 274 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 2916 mask 310 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 2916 mask 310 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 2916 mask 364 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 2916 mask 364 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 2916 mask 457 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 2916 mask 457 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 2916 mask 673 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 2916 mask 673 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 2916 mask 292 z8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 18 18 68 P 3058 ops=true :=
  PivotSteps.verify_of_pass 9 18 18 68 P 3058 ops (by decide) (by decide)
    (PivotSteps.append 2916 mask 212 2846 z0 z1 step0 (PivotSteps.append 2916 mask 228 2618 z1 z2 step1 (PivotSteps.append 2916 mask 248 2370 z2 z3 step2 (PivotSteps.append 2916 mask 274 2096 z3 z4 step3 (PivotSteps.append 2916 mask 310 1786 z4 z5 step4 (PivotSteps.append 2916 mask 364 1422 z5 z6 step5 (PivotSteps.append 2916 mask 457 965 z6 z7 step6 (PivotSteps.append 2916 mask 673 292 z7 z8 step7 lastStep))))))))
end Friedland.Binary.Ex2916




namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary



theorem witness2916 : BoundedSquare 9 18 :=
  LiftTwo.bounded 9 18 Ex2916.P 3058 Ex2916.ops (by decide) (by decide) Ex2916.check




end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2916
