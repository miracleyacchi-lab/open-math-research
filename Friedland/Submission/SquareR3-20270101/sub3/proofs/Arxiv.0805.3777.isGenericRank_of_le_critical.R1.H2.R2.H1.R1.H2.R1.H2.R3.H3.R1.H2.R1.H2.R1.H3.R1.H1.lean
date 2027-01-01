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

namespace Friedland.Binary.Ex2352
def P : Array Point := #[(3459,6312,12419),(3647,6891,664),(1061,15819,8377),(1991,6635,15045),(3211,13597,4970),(3965,7809,5867),(2390,14609,14879),(895,8269,2282),(1155,2290,12384),(389,10132,13098),(1027,16176,14906),(2182,16102,11554),(3319,9862,14782),(602,5082,1619),(2990,1209,14727),(3484,11207,5410),(1934,9172,1650),(1450,7114,5181),(2503,10493,14959),(838,15837,9053),(1954,7254,14178),(2136,4268,1021),(3298,15049,8990),(3752,231,1529),(2948,13765,6535),(2910,13515,12863),(2737,10245,19),(2507,8087,13567),(3554,5459,3997),(2992,5329,11529),(3566,1032,3131),(3757,9299,3633),(978,13163,15853),(584,13160,8897),(1835,1495,1319),(4069,5244,14338),(2081,16351,15284),(2005,1787,4939),(2258,4770,11577),(512,8970,5452),(3337,15111,8853),(833,15792,13098),(2471,8966,9628),(1179,7291,1502),(2443,13074,6307),(1299,9432,3967),(1190,3013,3103),(3365,3060,541),(2510,16078,10759),(1066,7808,1132),(368,11121,12413),(534,14366,2451),(3783,634,13803),(329,14716,11458),(3781,13589,8858),(2800,6411,13728),(2889,8595,4516),(2138,13298,3859),(3480,3526,14665),(2784,9664,13522),(3891,6872,9498),(1128,7383,8072)]
def ops : ℕ := 0xfff00100600300900500700200400800b00cfff00e00f00a01000d01301101201501701401801601a01901b01c01d02101f01e020023024fff02202602902502702802a02b02c02d02e02f031032fff03003303403603503803703903a03c03e04003b03d03f04204304404604504104804704cfff04a04904b04d04e04f050053051055052054057fff05805605905d05e05a05f06005b06305c06406606806106206506906706b06e06f06d06a070fff07b07107307207407507607707807907c07d07e07f07afff08008108208308408a0850860c50c40870c80c70c608e0cb0c90cc0d00cd0ca0ce08c0cf0d3fff0d20d10d40d60d70d50d80db0da0dc0d9fff0df0dd0de0e00e10e20e60e30e40e50ea0eb0e80ed0e70ee0f10ef0e90ec0f00f30f40f50900f2fff0f60f90fb0fa0ff1010f80f70fe0fd0fc102fff10310010410510610710910810b10a10e10d10f11011411311510c11111211611911a11808dfff11711b11d12112211f11c12012311e12612512b128fff12412712d12913112a12f12c12e13513313213813613413913713a13c13b13d13e13f091fff14214114014414514314714814914a14614b150fff15115218814e15415518a18c18918b18f18d19118e19019319219419919619519719a14c088fff19819d19e19c19b1a119f1a41a71a31a01a21a5fff1a91a61ab1a81ac1ad1af1ae1b11b51b21b91b01b41b31aa1b61b71ba1b81bc1bb1bf158094fff1bd1c01c11be1c31c21c41c71ca1cc1c81c51c61cf1c91ce1d0fff1d11cb1cd1d21d41d31d51d61d81da1dc1d71d91dd1de1db1df1e01e414d0891e11e2fff1eb1e31e51ed1e71e61ea1ec1ef1ee1f2fff1f11f31f91f01f61fa1f81f72011fb2041ff1fd1fc1fe20020320620920a20820720215308ffff20d20e20520c20b20f21021221821421121524cfff21624d24e24f25025225125425725525325825625a25d25925c25f25b26425e26121a156092260262268fff26526626326726a26926d26b26c26e26ffff27027327227127727427527927827627c27b27a27d27f27e280283282286281217157093fff21928428d28728528a28828b28928c28e29028ffff21b29129229629329529429729929a29829b29c2a329d2a02a229e29f2a12a62a422215e09a2a72a52a82aafff2a92ab2ac2af2ad2b02b12ae2b32b22b6fff2b42b72be2b92b52ba2bb2bc2bf2c22c32c02c42c12bd2c52c62c82c72ca21d1590952c92cbfff2cc2ce2d12cd2cf2d02d22d52d32d42d82db2d6fff2dd3102d93112da3152dc2e031331231431831b31631931c31e31731f2de22416009c31a31dfff32132332032232532432832732a329326fff32b32e32f32c33333532d33133033933433633733233833b33a33c33d33f33e2df22516109d342fff34134534334634a34c34434734834034934bfff34e34d35035135234f35535635735335435835935b35a36035d35c35e36135f2d721314f08b362366363fff36836936536436a36c36d36b36e370372fff36f36737437137337737537837b37637937a37d37f38037e3823813843862e622616209efff38738538838338938b38a38c39038d38e39238ffff39439539139339739639839939a39b39c39d3a23d43d539e3d63d73d83d93a12e721c15f09bfff1e83da3dc3e03dd3e13db3e23df3de3e33e43e5ffffff3e73e83e63e93ea1e93ec3eb3ee3ed3f03ef3f53f13f4fff3f83f23f63a02e82231650a1fff3f73f93fa3f33fb4003fe3ff4014023fc4033fdfff40440540a40740640840d40e40b40941040f40c4124134114144154164173aa2ed22a1660a2419fff41a41c41d41b41841f41e42042242142342afff42442642542842942e42742c43042b42f43542d4314324334374344364393ab2ea2291670a3fff43843a43b43c43d43f43e441443446442444445447fff44944b44c44d44a44844e44f45145245045445645345745545845a45b3af2eb22716309f3a4fff45945c45d46046446246746149b46346646e46539f46ffff49949846849d49a49c49e49f4a04a64a14a24a34a44a94a74693a32e422015c098fff4a54ac4a84b14aa4ab4ae4ad4af4b04b24b54b4fff4b74b34b84ba4b64bb4b94be4bc4bd4bf4c155e4c44c04c24ca4c64c54723ae2ec2281640a0fff4cb4c74c34c84cc4c94cd4d04cf4d14d54ce4d24d4fff4d64d74d84d34d94db4dc4dd4da4de4e14e04df4e24e34e44e54e64703a52ef22d1690a54e74e94eafff4eb4ef4ed4ee4e84f24ec4f34f54f44f14f04f7fff4f64fb4f84f94fe4ff4fc4fa5005025055014fd50350750646a3a62e221e15a096fff50850a3ac50950c50b50f50d51351251051150efff3ad51651c51551451751851a51951b52051e51d52151f5285295245254733b02e922e16a0a6fff52252352a52653356055f55c53255d563562568fff56156556656c56a56456b56d56956757256f57056e57357457157652b4743b22f022c1680a457857afff22b57557757b57f57957c57e57d580581fff5825865845835851f558758a58b58c58858958d58e59159058f59253a4713b12ee23116d0a9527530fff5932e159559459659a59759d59b5995985382f1535fff5a159c59e5a45a05a35a25a659f5a55a85a75a95af5ab52c46b3a72e321f15b097fff3b64755b05ae5ad5b15aa5b35b25b45ac5b55ba476fff5b73a85b65b85bb5bc5b95be5c25bd5bf5c05c15c45c95c35c55344783b82f423016c0a853753bfff5cb5ca5c65cf5d05cd5d15d35cc5d55ce52efff53d5d25d45d65dc5da5db5de5e05d75dd5e15df5e45e25e35e95394793b32f523216e0aafff5e62f25e85e55ea5ec5eb5ed5ee5f05ef5f25f12f6fff5f45f65f75f85fc5fa62162362063c5fd6266245fb6226285f953c47a3ba2f92351710ad62562762e62a62f62b629630631fff63263563362cfff63663463763863963f63a63d64163e64064264364464564664a60454f47c3c730323f17b0b7fff5d85ff64764864b64e65664d65064c6516586e4fff64f6525f36545d965565965365a65c65e65b65f66065d6616686005414773b42f723316f0ab48bfff66266666466366766966d66c66a66b6707a8fff66f67146c66e6746726766756796776786f26e667a67b6e568060554047e3b52f82341700ac67c67d67efff5c767f6846836866826876f46886f56895fe68b69168a68dfff68569068e70f7016f36eb6927aa70068c5c850444037c2b81f413006cfff3bc53669369469e6956a16a26f669f6e787b6e9fff3b953e6976a06e86a56ed6a36ea6ec6f96f76a46f070270e6ac60654248c3bb30424017c0b86086a66fa6f8fff6fb6fe6ba70370470970570686c614fff7106ad70769670871270c72a7c487a87d86e89671c7116bb6075434833bd2fb2371730affff71452d48071671a71571372b71e72d7c67a97c547ffff71f52f71d72271772072e7ac72c7c772f7308897d67336ae60c54447d3bf2fc2381740b0fff7234816a872572473873b72175873173273c74cfff4846bc74773975474673a73672971b70d6ff6f186f7e07406a761254e48a3c630223e17a0b6fff6bd73f74973d7ab74a60974d7d28b587c7d4888fff60b7ae6b075a7b87c87e17e37e289888c87e86d8b47fe7626c061355148d3c830524117d0b969afff6a96bf7457487537e673e7e47ee80c7d37ef698fff6c274e6aa74b7567577d57e87d87ca7ad7b089780b7556be60a5464823be2fa2361720ae55075b75dfff7bf7be7607bc7bb7ba7b98367b77b6fff54576176475980a80d7fc7f07ea7da7cc7c07b28b38187636b161555248e3ca30624217e0ba3c9fff6c56b272874f7ce7c97cd87088a8b68c18c0fff3c069c6c976680281e7688b881089c88e8808728c283a7806c46185544903cc3082441800bcfff7707e57fd7718047ff8aa7f28a88a78a68a58a475c7b17f1fff7657db8138998b77e989a88d87f8718a98007736b35f553146d3a92e522115d0997377446c8fff74176e76978478378278178e77f77e6b6fff78677676c75e75074273472671870a6fc6ee8c67f47926ce60e5474863c22fe23a1760b2fff54a6997527748018068d48c58c48c38d08cf8cefff5486cb76a78c83481b8c78b28ab89d88b8818738d180577569b6165574933cf30b2471830bffff6b480e8197f68128b98e28d38e08df8de8dd8dcfff7dc7f86af8148358d28c88ba8ac89e88f8828748e481a78d6cc61c5584943d030c2481840c0fff45e5e782282182076782c7d782a829828827826fff77260183845f81c80f8037f37e77d97cb7bd7af89b82b7906ca61755348f3cb30724317f0bbfff6c66b76e06c16cd6cf6dc6db6da6d96d86d76d6fff6d06c36b96ab69d68f68167366565764963b62d89082e7776dd6195554913cd3092451810bdfff60278584c7f784a7f584884784684584484384261b78ffff83783081d8158077f97eb7dd7cf7c17b38d584b78b6c760353f47b3b72f322f16b0a7779778fff78878778a7937a079f79e79d79c79b79afff79178977b76d75f75174373572771970b6fd6ef8e18397a26de61a5564923ce30a2461820befff83183c83e83d8d690d90c90b90a909908907906fff81f84981182d8e38d98cb8bd8af8a189388587791183b7a16e161d5594953d130d2491850c177dfff90377a6b59008ff8fe8fd8fc8fb8fa8f98f87a4fff9106b877c8e68d88ca8bc8ae8a089288487690283f7966d261054c4883c430023c1780b46dffff92d92c7a390e929928927926925924923922fff6d49129047948e88da8cc8be8b08a289488687892a84d7a56e261e55a4963d230e24a1860c2fff79882385a82f8588578568558548538528518507a6fff84e8408328248168087fa7ec7de7d07c27b48e785b7976d360f54b4873c32ff23b1770b3fff86a86986886786686586486386286186085f85efff85c84f8418338258178097fb7ed7df7d17c37b592e86b7a76e361f55b4973d330f24b1870c376f8f68f58f4fff8f28f18f08ef8ee8ed8ec8eb8ea92bfff90f90176b8e58d78c98bb8ad89f8918838758f38597956d160d5494853c12fd2391750b1fff92091f91e91d91c91b91a91991891791691591492ffff9139058f78e98db8cd8bf8b18a389588787992185d7996d561154d4893c530123d1790b5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 14 14 62 P 2478 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2352

namespace Friedland.Binary.Ex1210
def P : Array Point := #[(865,789,1553),(912,862,83),(266,1978,1048),(498,830,1881),(803,1700,622),(992,977,734),(598,1827,1860),(224,1034,286),(289,287,1548),(98,1267,1638),(257,2022,1864),(546,2013,1445),(830,1233,1848),(151,636,203),(748,152,1841),(871,1401,677),(484,1147,207),(363,890,648),(626,1312,1870),(210,1980,1132),(489,907,1773),(534,534,128),(825,1882,1124),(938,29,192),(737,1721,817),(728,1690,1608),(685,1281,3),(627,1011,1696),(889,683,500),(748,667,1442),(892,129,392),(940,1163,455),(245,1646,1982),(146,1645,1113),(459,187,165),(1018,656,1793),(521,2044,1911),(502,224,618),(565,597,1448),(128,1122,682),(835,1889,1107)]
def ops : ℕ := 0xfff001fff002fff00400300600500700900800a00c00dfff00e00f00b010012011016014015fff01301801701901a01b01c01d01f02002102302202401e02502702602802bfff02902c02e02f03002a03103203702d034fff03503c03803a03b03903603d03e03f041040042047043045044049048046fff04a04b04c04e05107905004d07b04f07d07afff07f07e07c08208108308a08508408708608b08008808908c052fff08e08f09008d095091092093094096fff09709809909a09e0a109c09b09d09f0a00a20a30a40a80a50a70a60a9058fff0aa0af0b00ad0b10b20ab0ae0b30b80b4fff0b50b90b60bb0b70bc0ba0bd0c00be0c30c10c20bf0c50c40c70c80560c90cb0cafff0d10c60d30cf0d50f30f50f60f40f2fff0f70f90f80fb0fa0fc0fd0fe0ff1011031001021051070cc053fff10410610a10910b10810d10f10c110fff11111311411511210e11611b11711811e11911a12011d11c1221210d405bfff11f12312712412f12812912a12c12bfff12e13112d13213513013413713313613913813a13b13c14a13e13d0d205914213ffff14414016c14c16e16b16f173fff16d17017a17117212617417717617817517917c17b17d18018114e0d705c17e17ffff18314318218518618418718b18a14b18efff18918818c19218d18f19019119319419919519619a1410ce055ffffff19d19719819c1a01a119f19b1a21a4fff1a3fff1a51a61a91a71ab1a81aa1ac1af1ad1ae1b01b21b314d0d905e1b81b1fff1b41ba1b51bd1bc1b91be1c31e4fff1c01c41c61ea1e51e81e61c51e91e71eb1ed1ee25e1ef1c714f0d605afff1ec05d1f01f31f21f11f41f61f81f9060fff1f71fa1f51fb1fc1fe1ff2001fd2052032022082012041bb1450cd05420b20620720920a20d20e21120cfff20ffff21021221321421621821521921a21d21c21b21e22321f2201c91500da061fff22222522122a22422f226228229227fff1c822c22d22e22b23123023323423523223623823f24023c1cb1520dc0631ccfff23d25d25f260241262261264265fff2632661bf26926826726b26a26c26d26f27027327126e2421d91530e706e277274272fff27527f27627a27b2782e227d28127e27c279282fff28328435b2872802e12892f728521719e1250ac033fff14814623a28628828a28b28d28e291fff14723e28c29328f29029429229929529629829c29729b2431ca1510d805f29a29e2e5fff29d29f2e62e42e335d35a2a0fff2a12a32a22a52a62a42a82e72aa2d635c3712ec2ac2481cf1560dd064fff2ab2371c12af2ae2b52ad2b82ba2b61cefff2b92392a72bb2c02da2d83d42cb2d92dd2de2e92b72441d31550e1068fff2b22b32d72db2b02dc3522df2e82f0fff2b12f22ed2ea2ee2ef2f12f335e2fb2f42fa34f3032c12451d11580df066fff2f82f92f53022fc3052c33062ff354fff2bc30b3042fd3083503073643d530e44130a35f30d2c52531da1600e806f310fff30f31131a37031831b3733df374312fff32f32331932e31c3e03303d33513583e93723332c22471d01570de065252360363fff320353366368309369365fff24936736b3553863f63ea3de3d837b37a3d93913252c424a1d21590e0067161fff3312fe36e36f3da3e33d644d44cfff15a31631431e31d36a30032137c37d44e3ee3753262cc2541db1620e9070fff37e37f38033638838138f3ca3c84583873eb3c9fff38938a3f440045744f4424633f53943272b423b1c21490d005735937933afff37638b3953aa3a93a83a732afff39239a39838d38237736c3613564623cd3ac3352c724b1d515c0e306afff24e31338439d3ec3f046546446e46dfff24c31f3963b24153fa46645a45044346f3ef39e3152cd2581df1660ed074fff3283e13ff3e43f945b47b459479478fff3e53cf3243fb41647046745c45144547d4013b333b2d22591e01670ee075fff1b62a940640540439339f40c40b40afff39c2bd4181b74023f73ed3e23d73cb44440d3b53392ce2551dc1630ea071fff33732b34b33233c33d347346345344fff33e33432d32231730c3012f62eb2e044640f3a03482cf2561dd1640eb072fff2be3ab4273ce4253cc4234224214202d1390fff38541138c3fc3f13e63db3d04714263b13382bf2461cd1540db0623a23a1fff3ae3ad3b03b63c03bf3be3bdfff3b43af3a439938e38337836d36235747a4173c23492d02571de1650ec073fff41241a41c41b47249d49c49b49a499fff4034243f840e47c47546a45f4544494a14193c134c2d325a1e11680ef0763a6fff4963a332949349249149048f48e3c4fff4a032c3a547f47446945e45344849541d3b93402c92501d715e0e506c34afff4b74b63c349e4b34b24b14b04affff3424a24973b748147646b46045544a4b44283c534d2d425b1e21690f0077fff3bb40743241043042f42e42d42c42b3c6fff42941e4134083fd3f23e73dc3d14804333ba3412c824f1d615d0e406bfff43f43e43d43c43b43a439438437436fff43442a41f4144093fe3f33e83dd3d24b84403c734e2d525c1e316a0f107839b48c48b48afff4884874864854844834b5fff49f49439747e47346845d4524474894313b833f2c624d1d415b0e2069fff4ad4ac4ab4aa4a94a84a74a64a54a44b9fff4a349848d48247746c46145644b4ae4353bc3432ca2511d815f0e606d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 11 11 41 P 1295 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1210

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness2352 : BoundedSquare 12 14 :=
  LiftTwo.bounded 12 14 Ex2352.P 2478 Ex2352.ops (by decide) (by decide) Ex2352.check

theorem witness1210 : BoundedSquare 10 11 :=
  LiftTwo.bounded 10 11 Ex1210.P 1295 Ex1210.ops (by decide) (by decide) Ex1210.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2352
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1210
