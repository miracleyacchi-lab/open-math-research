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

namespace Friedland.Binary.Ex2700
def P : Array Point := #[(3459,12624,24837),(3647,13782,1327),(1061,31637,16754),(1991,13269,30089),(3211,27193,9939),(3965,15618,11733),(2390,29218,29758),(895,16538,4564),(1155,4580,24767),(389,20263,26195),(1027,32351,29811),(2182,32204,23108),(3319,19724,29563),(602,10163,3237),(2990,2417,29454),(3484,22413,10820),(1934,18344,3300),(1450,14227,10362),(2503,20986,29918),(838,31674,18106),(1954,14507,28355),(2136,8536,2041),(3298,30097,17980),(3752,461,3057),(2948,27529,13069),(2910,27029,25725),(2737,20489,38),(2507,16174,27134),(3554,10917,7993),(2992,10657,23057),(3566,2064,6261),(3757,18597,7265),(978,26325,31705),(584,26319,17793),(1835,2989,2637),(4069,10488,28675),(2081,32702,30568),(2005,3574,9878),(2258,9539,23153),(512,17939,10904),(3337,30221,17705),(833,31584,26196),(2471,17932,19256),(1179,14582,3003),(2443,26147,12613),(1299,18863,7934),(1190,6026,6206),(3365,6119,1081),(2510,32156,21518),(1066,15615,2264),(368,22241,24826),(534,28731,4901),(3783,1267,27606),(329,29432,22916),(3781,27177,17715),(2800,12822,27456),(2889,17190,9032),(2138,26596,7717),(3480,7052,29329),(2784,19327,27043),(3891,13744,18996),(1128,14765,16144),(2705,21011,32646),(2869,30047,32194),(3250,11711,2700),(1329,20080,3780),(1993,19238,20649),(1374,27692,6239)]
def ops : ℕ := 0xffffff001004ffffff00700200800c00600900b00500a00d00300f01100e010012013fff01501401801701b01e01601901a01d01c01f022023fff02402102002702602902c02802a02d02502b02e02f03303003203603103403803503a03d03703b03903c03efff03f040041042046047048043044049045fff04c04b04d04a04e05104f05005305205405805905705605a05505b05c05d06005e06205f065063066061067fff06406a06906d06b06806c06e06f070071076fff07207307407507707807907b07e07a07f08408107d08708508007c08608208908808b08d08ffff08a08c08e09309109009509909209409609809a097fff09e09b09c09d09f0a60e20e40e50e10e30a10e90e80e70ea0ed0eb0ef0e60f00f10ec0ee0f20a2fff0f30f40f50fa0fb0f70f60fc0fd0f91010f80fe0fffff10210010910310510410a10b10610710c11010810e10d11410f11511111311611911b1171120a0118fff11a11d11c11f11e122124120123121125128129127fff12a12e12612d12b12f12c13013113213513813413613313913713a13d13e13b14213f13c0a8fff14014314114414514a14714614b14914815014c14e14ffff15114d15315215515415615c15d15715915815a16015e16215b15f1611631661681671690a3fff16516b16f16a16c16d16e17417017217317517117afff17717617817917d17c17b1c418018217e17f1c21c31811c61c51c71c91cd1ca1c81ce1d31830a7fff1cb1d01cf1d41d21d11cc1d61d71d51d91da1dc1d81df1dbfff1dd1e01de1e51e11e61e21e41e71e31e81e91ea1f21ec1eb1ef1f01ed1f41ee1f118a0a91f31f5fff1f61891f91f81f71fa1fb1fd1fe1ff1fc201fff18720020320420220520720920620820a20b20c20f21020d21121420e21221621521321a1880aa217fff21b21e21921d21821c21f221222224223227220fff22b22922622822a22522c22d22e23322f23123023223a23423523723d23623c23b2412401860a5fff23e23f24324424224824a24d24724924e24b25025124ffff24c25225725325425525625c25825925d25b26225a25f25e2602612672642632652681900affff18b26926c2a32a52a82a42a72ab2a62b02ae2aa2adfff2a92af2ac1842b22b12b32b42b52b62bd2b72b82ba2b92bb2be2bc2c02bf2c22c32c126a18d0acfff2c42c72c82c62c52c92d02ca2cf2cb2cc2ce2cd2d4fff2d12d32d22d52d72da2d62d82d92df2dd2db2e12e22dc2e52de2e32e42e02e62e72e926b1960b5fff2eb2ea2e82ec2ed2f02f12ee2ef2f22f32f52f42fb2f82f62f92f7fff2fd2fc3002fa2ff3022fe30130330430630530830730a30c31030b30d2661850a430e30ffff30931131231331531431631831731a31931bfff31c31d32331f32031e32232832132932432a32532b32d32c32732e32f33033133333426d18c0abfff33533633233b33733833a33933e34233d34134033cfff33f34434334534634734b38738838934938a38f38538639038c38439138b39238d34826e1950b434c39538efff39639739839339439939b39a39c39d39e34dfff39f3a03a23a13a53a43a33a63a73a83a93aa3ab3ac3ad3b03af3b13ae3b23b434a2711970b6fff27734e3b63b33b53b73b83b93ba3bb3bc3bd3be3c1fff2763583c03c23bf3c43c33c53c73c63c93ca3c83cc3cb3cf3ce3d03cd3d23d33d135026f18e0ad3d43d53d63d7fff3d83da3db3d93dd3dc3df3de3e23e93e03e3fff3e13e73e53e43e63e83ea3eb3ec3f23ee3f13ed3ef3f03f53f63f43f33f835127018f0ae3f93f7fff3fa3fd3fb3fc3fe4004034014064093ff402408404fff40c40b40540d40a40f41241040e41541641141441741841341e41a4204193572791980b741b41dfff41c41f42342142242542442642842742a429fff46546746b42b46946646d46c46846f46a47147347047247446e47747547b47642c35b2781990b8479fff48047847a47e47c47d48248347f481485487484fff48848648948c48b48d48e48a48f49149449049349249549949649749c49a49b42e35927a19b0ba42d49849dfff49e4a04a149f4a24a34a44a64a74a54aa4abfff42f4ac4a94a84ad4ae4af4b04b34b14b24b44b64b84b74ba4bb4b54bc4b943134f27d19c0bbfff4bd4be4c04bf4c24c14c54c34c44c84c74c64c94cafff4cb4cd4ce4cf4d04d24d34d14d84d74cc4d64d54dc4d44dd4db4d94de4df4e043035c27b19a0b9fff2384da4e14e24e64e74e34e44e54e94ea4eb4ed4ecfff4ee4ef4f04f24f34f12394f54f44f64f74f84fa4fc4fb4f94fd4ff5015024fe43a35e27c19d0bcfff50450050550350b50a50750650c50e50f511513510fff50d51951b54654751c54854954c54a55254b54d54e54f55055155455955c51243936827e1a60c5553fff55755555655855a55b55e56255d55f563565560fff56756156456856656956d56c56b57056e56a57257656f57157357757a57951d43b36027f19e0bdfff57457557b57f57c57857d57e58058358158258458a585fff58658758d58b58958e58858f59059258c59159559359659a59759859451f43835a28019f0be432fff59959e59b59c59f5a059d5a35a15a45a75a25a55a643d5a9fff5aa5a85ad5ab5af5ae5ac5b05b15b25b35b45b75b55b65b85bb5144333552741930b2fff5ba5b95bd5bc5be5bf5c15c25c45c05c35c75c55c6fff5c85ca5cb5cd5cc5ce5cf5d15d35d25d05d45d55d65da5d75d85d95dc5dd51a44035d2811a00bffff5db5e05e15df5e65de5e25e35e55e75e85e95ea5e45ecfff5eb5ed5ef5fa5ee5f15fc6296275f262c62a62f62862b62e6336305fb52043c3612821a10c062d631634fff63563263663a63763d63f63863b63963e64064163cfff64364564464264664764864b64964a64d64e64c64f6516505f05154343532721910b0fff65265543e65365865465765a65b65665e65f65d659fff43f65c66066366266166566866666766a66967066d66466b66f66c66e5f352144135f2851a40c3fff67167367267467667867a67767567d67968167b67efff67c67f68068268468368568668768868968b68d68a68c68f68e6906945fd5224423642831a20c1692696fff28769369a69169769869969569b69c69d69efff69f6a06a16a26a52466a46a36a66ab6ac6ad6af6ae6a76b06a86b16b35fe51e4433622881a70c65f65f8fff6b23526b46b86b56b66b76b96be6bd6c06bf6013665fffff6c16c26ba6c56c36c76c96c46c86c66ce6ca6d06cd71a6cc5f45164353542731920b1fff4445246d36cf6db6d26d16d46d66d56d77096dd70852bfff6dc43670b6de70d70c6df70f70a71071171771270e71471b7196e06035254453632891a80c7602605fff71371571d71872072371c71e72171f724722604fff60672772672a72972c72872d72e72b72f7327357307367387316e460952644736928a1a90c8fff6d936b73b6e27377336e173973c73a73d74273e74036afff6e573f74474174574674774974874a74b74e75074f74c74d7566ec60b52a44a36c28b1aa0c975175475375575775c75a75f758fff75975d75b75e8f7fff76076376276476676776876576b76a76976c76e7ea76f77576d7716ed61a52344b3772961b50d4fff6bb6ee77277377877977777477677a7eb77d77e780fff77b77c6d87816bc7837827847887867877857897ec78a78c7fc7906e660a5284483672861a50c452cfff78f79179379279479579e7977fa7ed8178197a1fff79f7a25177a37a07e97ee7f67ef7f08087f27f87fd7f17f98257bc6e360c5374563752941b30d27f378d7fbfff6a97fe7ff80180080580b80780e80980d80a6ea8027ad80c810fff80f81681881a81b81e8269ab9ba8ca82778b6aa5c94e8407326245164083fff44c6007a48118147a781c81d82081f9ca82982a9d8fff4496077a57a982b82382882c82d83883482e82f9ac9bb8d98367ae6f961853a4583782971b60d56ef7a8844843fff8378cc7bd8358398db8cd9c99e89ad6fbfff8457af84879684784a8cb8528f89d99cc9bd9af9e78da8467c26eb60d53044d36e28d1ac0cbfff8325f552d83b84b84984d8538548ce8d18dd9078f9539fff8565f783c85986585a84c8d08628fa8df8e28d39dc9068637b06f360e52944f36f28e1ad0ccfff83d52e7b283e85585785b83a861858866864871870fff5317be8738748758688608508428338248158067f79ae8dc8777a66fa6195384573762951b40d3fff7bf8cf8fb8699089156f09099169bea089bc9daa05fff6f28de7cb86a8728e090b8fc90a9ea9dd9cb9bf9b0a099188787c36fc61c53b4593792981b70d679afff7aa7c18678e886f8ea8e991a925924917943942798fff7c087d7ab91987993492691c90d8fe8eb8e38d49eb94787a7cc6f161052f44e36d28c1ab0ca61b88287efff8f28f187f8ef8ee8ed8ec8fd901944900fff60f88e89d87695194693392791e90f9028f38e48d5a0696f8817b36fe61d53c45b37a2991b80d745afff7c57b484186b92090c9109cea0a9db9e9a15a14fff45079c7c888393a958884a0c9499ee9df9d09c19b2a189768867c770061f53e45d37c29b1ba0d9fff89093693789293c9359fd9289ec9fa9f99f89f79f689e91f929fff88093894ca16a0b9529ed9de9cf9c09b19fb97088f7b56da5f95184373562751940b385185f7cdfff85c88c8878a48a38a28a18a089f8ad8ac7b8fff8a689588a87b86c85d84e83f8308218128037f4a1b92b8b37d26f56115334523712901af0cefff61479986e89393993ea2aa1aa19a27a17a25a24a23fff6127cf8888ae971955a1ca079fe9ef9e09cd9c29b3a2993d89479b6fd62254146037f29e1bd0dcfff7b694595392d94ba0da39a26a37a36a35a34a33a32fff91192f7b194d973a28a1da0e9ff9f09e19d19c39b4a3b9568b07d070462354246138029f1be0ddfff5086cb95c95b95a88596791b965964963962961960fff8916e797450995794893b92a91d90e8ff8f08e18d29fc9668b17ce6ff61e53d45c37b29a1b90d8fff7c97b97e57c47d17d37e17e07df7de7dd7dc7db7dafff7d47c67bb7ac79d78e77f7707617527437347257169d29698967e270162053f45e37d29c1bb0dafff6e88a598992e98792c98598498398298198097f97e7038affff97296b95494e93f9309219129038f48e58d6a2b9888ab7ca6e96085274463652841a30c2898897fff8a88a78aa8b48c28c18c08bf8be8bd8bc8bbfff8b28a989a88b87c86d85e84f8408318228138047f5a389758c47e370262154045f37e29d1bc0dbfff96c97897a979a2ca67a66a65a64a63a62a61a60a5ffff95998694a968a3aa2fa20a11a029f39e49d59c69b7a6b9778c37e67056245434623812a01bf0de89cfffa5c8997b7a59a58a57a56a55a54a53a52a51a508c6fffa6a7ba89ba3da2ea1fa10a019f29e39d49c59b6a5b97b8b77d66f76165354543732921b10d07e4fffa89a888c5a68a85a84a83a82a81a80a7fa7ea7dfff7d8a6ca5d8b5a3fa30a21a12a039f49e59d69c79b8a8698a8c77e77066255444633822a11c00dffff8b995d99896a99699599499399299199098f98e98d8c8fff98b97c96d95e94f9409319229139048f58e68d7a3e9998b87d76f66155344533722911b00cffff9a99a89a79a69a59a49a39a29a19a099f99e99d99cfff99a98c97d96e95f9509419329239149058f68e78d8a8a9aa8c97e87076265454643832a21c10e088da4ea4da4cfffa4aa49a48a47a46a45a44a43a42a41a87fffa69a5a889a3ca2da1ea0fa009f19e29d39c49b5a4b9978b67d56f461353245137028f1ae0cdfffa7ba7aa79a78a77a76a75a74a73a72a71a70a6fa6ea8bfffa6da5ea4fa40a31a22a13a049f59e69d79c89b9a7c99b8ba7d96f86175364553742931b20d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 15 15 68 P 2838 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2700

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness2700 : BoundedSquare 12 15 :=
  LiftTwo.bounded 12 15 Ex2700.P 2838 Ex2700.ops (by decide) (by decide) Ex2700.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2700
