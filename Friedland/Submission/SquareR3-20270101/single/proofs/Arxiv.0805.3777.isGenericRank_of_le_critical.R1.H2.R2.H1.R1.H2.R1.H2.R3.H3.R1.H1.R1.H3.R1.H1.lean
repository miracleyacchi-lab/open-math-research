import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H3_R1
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
    let j := ops % 8192
    if j < w then
      (word w x 0).testBit j &&
      sweep w mask m (clean w mask x j >>> w) (ops >>> 13) (used ||| (1 <<< j))
    else sweep w mask m (x >>> w) (ops >>> 13) used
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

def blocks (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, s => catRows w f n s
  | k+1, n, s =>
    let u := n / 2
    blocks w f k u s + (blocks w f k (n-u) (s+u) <<< (w*u))

theorem blocks_eq (w : ℕ) (f : ℕ → ℕ) (k n s : ℕ) :
    blocks w f k n s = catRows w f n s := by
  induction k generalizing n s with
  | zero => rfl
  | succ k ih =>
    simp only [blocks,ih]
    rw [← cat_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]

def fast (a b c r : ℕ) (P : Array Point) (m op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  decide (m ≤ r*d) && sweep w (line w (r*d)) m
    (blocks w (row a b c P) 10 (r*d) 0) op 0

theorem of_fast (a b c r : ℕ) (P : Array Point) (m op : ℕ) :
    fast a b c r P m op = verify a b c r P m op := by
  simp only [fast,verify,blocks_eq]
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
    (blocks w (row a b c P) 10 (r*d) 0) op 0

theorem of_short (a b c r : ℕ) (P : Array Point) (m op : ℕ) (h : 0 < a*(b*c)) :
    short a b c r P m op = verify a b c r P m op := by
  simp only [short,verify,blocks_eq,geo_eq _ _ h]
end Friedland.Binary

namespace Friedland.Binary.PivotSteps
abbrev State := ℕ × ℕ × ℕ

def advance (w mask : ℕ) : ℕ → State → Option State
  | 0, z => some z
  | n+1, (x,ops,used) =>
    let j := ops % 8192
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 13,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 13,used)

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
    by_cases hj : op % 8192 < w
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
      (blocks (a*(b*c)) (row a b c P) 10 (r*(a+(b+c))) 0,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex7488
def P : Array Point := #[(6918,6463344,12716365),(7293,7056021,679216),(2122,16197813,8577767),(3981,6793668,15405416),(6421,13922622,5088744),(7929,7995971,6007072),(4780,14959584,15235607),(1790,8467241,2336626),(2309,2344546,12680291),(777,10374511,13411750),(2053,16563461,15263010),(4363,16488405,11830828),(6638,10098242,15135834),(1204,5203413,1656974),(5979,1237193,15080005),(6968,11475347,5539791),(3868,9392116,1689486),(2899,7284195,5304901),(5005,10744522,15317784),(1676,16216964,9269810),(3908,7427163,14517492),(4271,4370336,1044879),(6595,15409284,9205647),(7504,235581,1564843),(5896,14094392,6691149),(5819,13838603,13170916),(5474,10490220,19174),(5013,8280863,13892597),(7108,5589081,4092146),(5983,5456024,11805163),(7131,1056701,3205574),(7513,9521251,3719575),(1955,13477894,16232632),(1168,13475116,9109860),(3670,1530350,1349657),(8137,5369626,14681529),(4162,16743186,15650355),(4009,1829688,5057438),(4516,4883692,11854134),(1023,9184535,5582628),(6673,15472783,9064455),(1665,16170528,13412162),(4942,9180998,9858579),(2357,7465678,1537332),(4885,13387129,6457570),(2598,9657822,4061885),(2379,3084806,3177460),(6730,3132802,553186),(5020,16463478,11016917),(2131,7994864,1159059),(736,11387099,12710485),(1067,14709766,2509039),(7565,648298,14134138),(658,15068845,11732690),(7562,13914367,9069762),(5600,6564859,14057046),(5778,8800891,4624374),(4275,13616871,3951064),(6959,3610479,15016263),(5567,9895222,13845621),(7781,7036755,9725669),(2255,7559195,8265386),(5409,10757498,16714433),(5737,15383721,16482951),(6499,5995633,1381990),(2657,10280795,1935248),(3985,9849480,10572119),(2747,14178050,3194028),(1991,271943,12272353),(2221,1965188,11833527),(1807,6242135,13330891),(1397,5579031,7149295),(6684,1043417,1687915),(6416,2455488,14349933),(5716,3670412,758902),(6694,9627875,10640218),(7455,15712194,8962355),(4933,11418391,1241462),(219,2087820,10653531),(1545,10172671,13926535),(4719,2008157,6563405),(750,6209918,13989589),(8033,1946932,610558),(4961,363001,3264695),(7873,16285508,3103315),(5883,2078616,8040207),(1726,12199641,13434299),(501,15719734,11397555),(187,9130756,7140700),(5084,1702892,14024120),(2130,1174478,3704901),(590,10853613,5050975),(2870,7316018,3025233),(501,8449619,7837162),(323,10007357,1693178),(5729,16579835,6564526),(1634,4364312,6015560),(7409,12274183,7888919),(6868,15138153,15409572),(4668,2842474,11705415),(5511,3412733,16216000),(6287,973934,13231323),(5540,2654301,14183872),(1327,5743052,8883104),(2054,1966506,10012499),(7549,7420799,11167013),(1433,221523,7912562),(5582,6877072,15101140),(4663,14676788,8532895),(7517,5225197,10887298),(2926,6520335,14053623),(5388,4209952,2573840),(4593,11590083,208647),(3752,12441554,1326639),(2752,12398634,766660),(4460,4712438,2262200),(1968,12787035,15990857),(3948,5909365,10236378),(2359,11297836,6026397),(4836,15886444,14964330),(5192,14323958,10419941),(1085,12006101,5205930),(3179,12557510,6952781),(6791,10919164,1354310),(13,9975346,3226419),(5723,5610330,2685694),(1962,3742961,10693788)]
def ops : ℕ := 0x1fff8010007fff0000014010002003001c016009005003c01800e006804802001100c0054029fff00b805802602100d006403601d011007003c02000f809c046024012809805202801500ac05a02c01800c805c03101780e406603401a80d8074038fff80dc07a03b01f010007804702200fc08c0410210114086048024812c09804f025013409dfff02801440a405302a01580ae05b02e01600aa05903101680ba05e02f818c0c206403281980c006703401a40d606d03501b00e006e03781c80ea076039fffc0e207403c01dc0f207c03d01ec0fa08203f81f8100084040821c112085043020c111fff046822811808b048823812408f04a024c12c097048026813209804a826c13a09e050827c1380a505102801460a705202981520ad05582b81540af05a02a0165fff05602cc1600b105b82d416c0be05c02e81720bc05e82ec1840c006382fc1820c3fff83141880c806303281960cc067032419a0d006903601a60cf06883501ae0d506c83581ba0db06d03701bc0e107103801be0e507183a01d20e607383abffe0e407803ac1d80ed07883b81de0f207a03cc1ea0fe07b03e81f20f707d83e02040fc0807ffc1fe0fd080840c208109085041820a108086841c21610c087044022210f089846422a11208a045823611708c047424011c08d0478244121092049423ffff093048c24e12809484a825612c09684b825e13009904c426613509b84d026c13809d04e7ffe13c09d850027a13f0a084f82841430a2051428c1480a585282921470a7053029e1500a6854c2a21550aa05482ae1560ac05642b415c0ae85782b7fff0af85842c41630b205802ca1690b5059c2cc1680b585b42d81730b705d02de1710b805e02e5fff0ba85d82f417c0bc85ec2ee17d0c005f82fe1810c286183041890c2061c31018a0c1863c31a18c0c5864831c1900c9864432a1980cb065032e19afff866433819b0cf067433e1a00d086903461a20d3869434c1a80d506ac35a1a90d806bc36a1b1fff86cc3641ba0db06e03761b70da06fc3721bc0e186f437c1c10e007104821c20e307204801c9122890c484244123891849024a124893449624e0e5094bffe24c12789404a825312889604aa25612b89644b825a12d898c4c425e13089904ca25d1307ffc4be26713709a44cc26813689b04d426b13989bc4e027413909c44ea27713b09e04f227a13e09ec50027e13e8a104fe2821408a14506287145072fffe2881448a2c50c28c1468a4851c2911478a4c52a2961480a5c52829814e0a6453629a14e8a78541fff1518a9453e2a41538a845562a81510aa85522a61560ab45602ae1578ac45682b315c0ac856e2b615a8ae85782b915d8af457c2bf1610b10399fff1640b0c5822c01638b145922c61650b2c59a2cf1680b4c5a22cc1670b485aa2d416b8b585b7fff16c0b7c5b22dc1710b785c02e61728b685ba2e41740b8c5c22e71748bac5d82ed1770bc05d42f11778bd05e42f51798be85ec2ff17b8bec5f01cf17f0be7ffe3001810c0c5fa2fc1808c1060a3061838c2061230a1860c2c61c30f1880c4862230d189fffc62831618d0c6062e31918e0c7c63631518f0c8063a3211920c986443271928c8c6543281968ca465632c1978cc066233219a0cdc66632e0e90ce067433519b7ffc67633d19f0ce468034219e0d0467e3451a18d1868e3441a50d2469834b1a77ffc6a23481a68d3c6a43561a80d506b23571aa8d4c6b035a1ad8d706ba35f1b08d806bc3621b20d946cc3631b48dbc6d43671b40dac6d836d1b887346e036e1b97ffc6e63741bc8dd46f83761bc0ddc6f637f1bd0df86fa3801c10e047163831c20e2bffe3851c68e1870e3891c40e4872038c1c70e4471e3951ca0e4c72e3961cc8e6073439c1cd8e7873e39d1d00e8474a3a41d10ea07463a61d38eb03a03a91d70ea87563b11d6fffc7603b31d78ed07643b61da8edc7703ba1dd8ee477e3bc1de8ef8783fff1e10f0078a3c31e20f1878e3c81e68f247943cb1e70f4479e3cc1e90f407aa3d61e98f5c7b43d41ec0f6c7b23dc1ee8f787c03df1f08f947c61ce1f10f93ffe3e61f38fa07d23ea1f80fac7da3ef1fa0fd47e23f21fb0fe47f43f31fc0fec7fc3f71fefffc8004011fe0ffc804404203100c810409205903081440d207903882048020a1204904484242920c91248e243922c91048a24312349184120e8fffc922493248125492449724c126891e49924d925093a49c24b12789404a1251127c9464a4252929fffe4a625412a89524ac25792ac9604b625692c495c4b325912e096a4b425b92e89724bd25e12ec97c4c226092fc9804c3262931098c4c8208874fffe4c7265932499a4ce265133c9a04cc26893489a64d826a13589b24de26a93689ae4e026e136c9c9fff26f93749c24e327293989d04e927693889ce4ea27613b89e04ef27593c49e44f527a13cc9ee4f627d13e09fa4fc27c93ec9fc4ff28010583b1fff2819410a0c5022809414a10507284942ca1450c286943ca2250e2891440a2c51328b9450a2bfff28c9460a3651c28e9478a3451f2901484a4452429194a0a4a526294949ca5452c29594b8a6052f29894c8a6a52d29994d8a7053729c94d08261d4fff94e8a7853b29e94f8a8053f2a1150ca825452a41510a8c5472a5953ca9254c2a81538a9a5512a97ffca945532aa1554aac5582ab9564ab455b2af1570abe5662b09574ac65622b21594ac05692b395a8ad056c2b695acadc56f2b815ccae44150ea95d3ffe5752bd95c4aee5762bd15e4afc5802c395e0afa57c2bf9610b065822c41618b125812c51614b1858b2c69638b1ffff2c99644b305902c91670b285952cb166cb345992cb9678b3e5a12d01674b465a22d29690b4c5a72d416a4b545ab1f706bbffe5ae2d616b4b605b22d896d0b665af2da96e0b725b62db96ecb785be2dd16fcb805bd2e1170cb89fff2e3171cb825c82e51714b925cb2e6173cb9a5d22e71754ba05d72e8974cbb05d62ea1764bb45dc2ed977cbbc5dd2f39788bc65e12f290643affff20b9780bc85e92f597a8bd05ed2f717bcbcc5f22f817b0be25f32fa17d8bea5f82fb97e4bf84182ff17ebffe5fd2fd9804bfe6003011810c066053039820c0c60a3049834c1660f3071830c226103091850c2a61730b184cc3861830c986883a1d6fff986cc3a61f30f1888c4a620310988cc4c62831398bcc4862931598b8c5a63031518c8c6263331afffcc6e63431c18d8c7263c31d18ecc7a63e31f9900c846413219918c8864c3241928c966493279938c9a65132a1940cac6c03299b0cca441e0ef7ffcd846c13621b14d8e6c83681b24d9c6c63661b28d966cf3669b44da86d53691b4cdb26da36b1b5cdb9fff36f9b6cdbc6d836e9b84dcc6e43701b94dc46e33739ba8dd06ed3779ba4ddc6f13781bacde46f337a1bd8dd86f937b9bd4df665520d8767ffe6fa37c1bf4df86fe37f9c00e087013831c08e067053839c24e1470b3841c34e187123871c40e2271338b1c67ffe71438c1c3ce2a71a38d9c70e3a71e38b9c7ce447233901c90e427253949c98e507273951cace5a7323961cc4e6073332b90683b5fff3979cb8e6a73439b1ce4e6e73839d9cf0e7473d39f9d14e8074239f1d0ce8c7483a09d10e987473a5fffce9474d3a79d24ea074e3a99d44ea47553aa1d5ceba7593ab1d6ceb47583ae1d78ec075f3b09d88eca7633b21da0ecc7673b599648421e1fff9da4ed476c3b69dccee276f3b81db8ee47743bb1dd4ef47783bb9de4efe7803be1decefa77e3c11e0fffe7813c21e14f107873c31e24f1678d3c51e40f1878e3c89e4cf1e7923ca9e50f2e7983cc9e58f3479b3ce1e74f4279e3cf9e80cb44200edfffcf447a43d39ea4f547a33d29eacf4c7ae3d79ec0f507ac3d91ed4f5a7b33dd1ec4f6c7b73dcfffcf767b43dc1ef0f7a7c23df1f00f7e7c43e29f18f8e7c13e19f20f967cd3e61f28f927ce3e81f3cfa47d13ea9f50fac7d73e99f64fb065b2110788fb7fff3ed1f78fb87dd3f01f7cfc27e23f29f98fc67e73f21fa8fd87eb3f49fb4fe27ee3f79fa3ffe7f03f91fccfe87f63fb9fd4ff07f93fd1ffcff88063fda000ffa7fe4012005008805401a02101280a406201d01a80b407204101e81232e908c3c0811fffa05102681740b206103281a40da05503a81c40f208104281f411a08904a82741320a1048829fffa0a905c82f415a0b105a830418a0cd06c83241aa0e106e83941d20f906883d41da0fd088841423a0f1084840421a11508c84842499608481e34257ffd09884d425a13909e850428a1490aa85342a21610b4859432a16d0bc86042fa1890b885dfffa1910c2863434219d0dc86943821c90d686f43321cd0e886a438a1d50ec87843ba1f10f687a43ca1fd0fa88043f2205106882444a220cc24250eea219116884fffa22911a892447223112089144a225913a88f44ba24d12a899481a40120490144dfffd20e904482a42121290a483243921890b486a44521e914489a45d220918489246922a91948b246d23891d48f247d240923490a489130662213079bffffff494249124a92649524a524e92c496a4bd25c930498a4cd26892b49924d926a93749c24e7ffffff49d24f127a93f4a0a4f92809434a1251928e93b4a2a5112909494a5252d29a94e4a7a5412989574a8a5492aa9544a9a5712b08a0331909c3ce9594ad7ffd2bc95b4aea5812c495f4b0a5592c69644b325a12ca96b4b3a5c12d89694b525bd2dc96dfffa5c52e49764b9a5dd2f49744be25d52fe97b4bea5e12f297e4c026093029834c226193129854c8261d31098a4c6a62d31898f44d19808521e44c77ffd3229964c9265d32a99b4c9a6513309994cd267533e99c4d026793469a14d126a134a9a4fffa6993529ac4d526c135c9a74d5a6b53629af4d926cd3689b54db26dd3709bc4dca6ed3749bd4dfa7053809c24e1a6f938a9c44e3a288cd04280f42719393fff0f2a7213969cd4e527393989d24e7a74d3a29d54e827613ae9d64eca7753b49d44f0a76c3d29e5fffa7713c49de4f0277d3c69e94f227993ce9e84f5a7b13e29ed4f527b93de9f74f927cd3e09f64faa7e13f29f44fd27f114266421507abffe9fd4fda7fd4009fe500a81140ca07502a829404a09506280d416a08506a845424a0e50aa83d420a17509fffd428a1850b2865434a1b50e287543ea1e5122881442a23512a88944ca2751528a1452a2b51628b9460a2d518a8bd4668a433290ac3d6a32fffa8d146ea3651c28e946aa3d51da8f9478a39520a90147ea42521a915488a46523a925491fff525292d49aa4c527293d4a0a5152aa9494a8a56529a9654aea5852da9714b4a5d52f29954c8a5f531a9814c2a66533a9894d2a6845199988581ecfffa9b14d4a6e537a9ad4e2a6d53a29c14e4a7653aa9cd4eea7853ca9e94faa7e53da9f14fea82fffaa05506a805422a1950ea88542aa29512a8c5472a2d51ea93546aa41524a9154a2a5552ca9754c2a65534a9c54faa8553aa9b5502294cce42d0f6fffd54aa9e551aa8954eaa95532aa1554aa4555aab555eab05592ac555cab355b2ad5568ab755c7ffd572aba55dab01578abe561aaf5582ac25632afd592ac45642b29596acc567ab355a0ace5692b455a6ad556cab595a8ad856bab6d15066921e07f1681fff5702b79688ada570ad05684b435a42d1568eb465a52d25696b4d5a62d3d6a0b525a72d596a6b575ac7ffd6a2b545ad2d6d6aab5d5b0ad716b2b5e5afad8d6c0b625b2ad916ccb675b42db16d2b6d5b5ada96dcb6f5b82dc95ba8a933510c03e0b715b9fffd6eeb745baade56f0b765beade96f8b815bdae01708b7e5c12dfd71cb835c3ae15715fff5c42e19712b8b5c62e4571ab8f5c82e49726b965caae51736b975cc2e79732b9a5ce2e75740ba25cfae8d748ba15d3ae95752ae445319ac85c1ee5d42e9bffebaa5d6aead758bb05dbaec9766baf5d8aeb9774bb45daaee576cbbb5de2ef5770bbe5dfaf11780bc15e17ffd78cbc35e3af15790bca5e4af2d79abcc5e7af397a0bd15e92f4d7aabd65ea2f697b0bd75eeaf797b8bd9562a214c8a4050e2af817c2bdb5effffd7c6be25f22f9d7ccbe55f52fa17d6be95f7afb17dabf55f8afc17e4bee5f9afd97e8bf7fffafe57f4bf85fdaff57fcbfc5ffb00580ec006013011806c08602b019816c096053039818c0f606b045826c126082b8914e66c21787bfffec1460b22ad82ac1860bb071834c1d60db06583ec2060f3095842c2361530a184cc24614b0ad159fff613b0b9844c2c616b0bd860c3261a30c5872c3361fb0d586ec3661c30e987ac3e61db101882c3c623b119884c4362231155c68af33710e03f0c48fffb125896c4a626313989ec5262831358a2c55629b1658acc5762a31618bec5a62f316d8b8c6062eb197ffec64630b1898c6c68634b1998d4c6c636b19d8d6c6e639b1bd8e0c7163931d18eac7663c31dd8f2c7a63db1f58f8ae645519c08641f2fffb1f98fec80640b211904c89641b21590cc876443229916c8d647b231920c8e649324d922c94fffb25592ec9664c3269932c9b64eb27d938ca064f3289946ca5653b285948cab65332a195acae65532a5962cb2657b2d9960cb4572a2b4ce44390fcfffd958cb365ab2dd970cba65cb2f1976cbd65f330197ecc1661330d988cc5663331d994cc866633399a4cc9fffb32d9a0ccf666b3559a2cd8669b3519accd966db39d9aecdd66e33699c0cde66fb3899cace4670b38d9ccce8674aba116266d21887c5160cea675fffd9dacee677b3cd9e0cf167a33d59e4cf867cb3dd9eccfa67fb3f19f6d0267f33f7ffed0045c3405a08d03684b415a16d086863435a0cd116853449a1cd1068a344da2cd0f68ab45da32d1868d3485a3ad206c0b4895ce8b233c10ec3f7fff6c03609b06d886c33615b08d876c63625b16d8e6c83629b1ad8f6c9b645b28d926ccb685b2bfff6cb3669b38d986ceb67db36d976d1b679b48da06d13695b4eda86d536a5b56daf6d336b1b60dae6d6b6c5b64db66dcb6dda46aec45719c4882201fffb6cda48d1b6dab6d1b7adc06dd36f1b70dbe6e136edb7edc16e3b711b92dc56e1b721b8cdcafffb495b96dcd68f373db9cdcc6e9b741ba2dd26ea375dbb0dda6eab759bb2ddb6eeb77dbb8de06f0b789bbcde76f1b791bcad29574a2e4cf243a0fd349dbd0dea6f37ffdbd2deb6f737b5bdedf06fab7c5be8df66f937b1beedf36fd37edbf0df96fe3499bfdfff6feb801c04dff7023805c06e057033829c20e08703b825c1ce0b7063835c1ee11709385dc26e1470ab861c32e1a697abad17867c21f07fbffe67a70b386dc38e1d70fb881c3ce21711388dc4ae24713b8a1c52e2a71338b5c5ee2b71738d0cfce2cfffb8c5c64e3371b38c1c6ae3871bb8e5c74e3b71e38f9c7ae3f7203905c88e4b721b909c8ee457233921c92e4c72534a15da8bb33e90f43fa89e727b943ffee4d7273945ca4e5372bb955ca8e5a72b3961cb2e5b72f3975cbee617303989cd08ba732b98dcdbfff72e3999cd4e64735b9cdcd8e67737b9b9ce0e7273db9a5ceae77738b9d1cf2e76740b9f1cf0e7a73eb9f9a38adc44e19708381dc7407ffdd04e7f741ba11d0ae877443a19d1ee897453a2dd1ce8c746ba45d24e977483a69d2ce9374cfffdd28e9574eba61d36e9c74f3a7dd42ea27503a8dd48ea5753ba99d56ea97543ab1d5cead7553abdd64eb47583ae5d6ed2a5772300cf64401007ffdd62eb6759bae1d74eb575f3aedd78ebf75ebb01d84ec4760bb1dd86ec57633b21d98ecb764bb2bffeece7693b41d9eecd769bb59daaed7768bb51db8ed976c3b6ddb4ee476ebb79dbeee0773bb99dc6ee8770bb89dd2eea695aba917c67f21f87ffffeee5776bbaddd8eee777bbc1de4ef1779bbd1deaef677bbbeddf0ef977e3be9dfcefd7813c05dfef047807ffde06f06783bc15e16f08786bc41e1cf0c784bc3de28f0a78d3c59e24f11789bc61e36f1978f3c71e2ef1d78fb4b15de8b333790cc3e7fff7903c91e42f22792bc99e50f29791bc9de5cf2a7993cade60f2f796bcc5e68f3879b3ce5e6af3379d3d05e76f3cfffbcf5e80f4379fbcdde84f447a43d15e94f4b7a4bd55e98f4d7a7bd39ea0f517a93d4deacf607aa3d19a0eac7443991c80e1c77ac3d5fffef617b13d91ec6f657e13f01f8af687e23f05f8efc67e5bf21f92fcd7e73f0df94fcffffbf31fa2fd07ebbf4dfa4fd57ea3f59fb0fd97ee3f69fb6fde7eebf7dfc2fe27f23f81fc6fe57f33f9dfd0fea7f5bfb1ed4d3057822fcd00445102fffd5e4fe97f6bfc5a5afee7f83fc9fdeff47f9bfd5ffaff77fb3fe9ff0ff97fe4005ff6fff7ff7ffd5fb000699400a009003804401a00b00a804c03600f00b807403202100f809c04a02301480ac05a03301780c407e036f676972bc517a681221880e03901d7acfffe035020810c08a04901e812c09e04702b81340b2051029816c0aa05d02f81a40c3fff03181ac0c9eb5037819c0da07303a81e40ee07103d81f40fe083040821410e08b044824412608d047825412e0a704c7b5b4c55f08c4342111040904d7b34147fff04f82741420a905282b415e0ab05982c41720b505e82dc1760c506182fc1820c8f69fffc18e0cb06983341a20cf06a83641ae0db06e83841be0eb072839c1c60e907983b41e20ef07c83dc1fa0f507f83ebdb5a72afb4609a08884202fffc20a1070818404216111084843c226115086845c23211b090847c23a1230938494256129098fffc26a12d09784ec26613f09b84e428614109e851429214b0a685542a61470ab853c2a21590ae857c2b61630b0859c2d1ef2d3857ca30cd0e447103fffe1650b985b42f21770b585c42dde7d0ba85f42f61830bf861430218b0c4861c31a18f0c98647ffe1950cb8664335e8f0d0867433e1a30d5869434e1b10d486bc3661ad0da86dc3721bb0df86f438a1c10e3870c39e1d4f7269dabe918c685223081a1d3fff877c3961cd0e487443ae1dd0ec87843b61e30f287a43da1f10f387bc3d61f50f987dc3f21fbfff87f43fe201101881440e20f10c882442220d10d882c426217110887c43a22310a889c44a22911588bc45a23311c7b634e95fe8c53431124413fff88fc46223511b88ec48e24112288f449e249125890c4aa25112b89344be25912989844b626312efffc4da26513389a44e226b13a89e44e626f13b89f44fe2851408a2450e28d1478a0c52229314c8a7451629514d8a7bdb9a78afc4611a3889c20efffc52e2a11548a93dbe2a31538aac55a2b51588abc5662bf15d8af45722c11618b1c56e2cf164fffbdc22c51658b4c5aa2e11668b445ae2db1728b8c5ce2e91768bbc5d62f117a8bcc5ee2fd17c8bec60a3071808c2c5fdee2d3f57f2338d124501087ffd600d4089ec60630d1848c3c6223191898c5c63e32918a8c6c80e4032009024822405205903ac05a7bfff8c7483a413206905464241720c909483641f210908c85242721690ac85e43d21890d486643721c90ec882322f786a1ac0918e68a225082a327221fffc87d60b22291248a244722691548be44b22b91848b644f22e918c8a646723291fc8d3ffeb068cb48b246b23891b48de47323b91ec8ea47d24091e490a483243923491648f244924492649b24a925c93a4991977bd35096128cc3419130418d41fffc94249f252928c95a4ab254929c95e4b925d92c49664b725f92d49824bd262931c9864c9fff69f49964cd26793449b64d326a937c9ba4d9270935c9da4e5271939c9d24eb27793c49ea4f927b93ec9fa4f327f8cabdf9a8cb034641a20890208fffca02503282941ca1250b286943c6625112899454a2e51928d9484a3a51f2919494a4e5292968c97ffe52f29594cca6a53129b94e4a7e53d2a194eca825452a3953ca925512a59534aaa5572ac954cace55b2ae957c665ef8d45583a324d204521097ffcd2519a8d04ac25632b295acad256d2ba95dcade5712bd95f4ae65792bf960cb0a5812c4961fffe3492c5963197a58f16e9644b2e59d2c99654b3259f2cd9684b4a5ab2d196a4b5e5b12d696d4b4e5b72d996ecb7a342f7b6a22c111a068c2288847ffef7f96fcb825c32dc9714b925c72e69754b965d12e9973cbae5d92ed9774bca5e32f0977cbd7ffef7d979cbda5e92f897d4bde5f32fb97ecc0660530097e4bfa5ff303982cc1a6133049844c2a61930b983cc366231a37c2b51d6148d734b915c42ffff987c6763393109874c566293139894c5e62d31898ccc6a63732298ecc7263d31f991cc9a6491a5990cc8264bfff993c5be65132b9964cbe65332a9974cc6661337996ccca66d33499c4cce67733599d4ce667b33e8cdbd6da3eadf44f997c83e1df8d34cf3fff1a29a04d1268533f9a2cd066873479a44d2a68d3499a7cd2e69d34c9a6cd466a1352fffc6a23713549ab4d4e6af35a9ac4d566b93599aecd6e6bd35f9b04d8e6c53619b34d926cf3659b44daa6d336b9b6469df00d52588a344d504681147ffe6dd3709b6cdc66df3739bacdca6f13779bb4dd26f53799bdcdf26fb37e9bfce067053809c1fffe7153849c44e1670f3869c4ce2e71938d9c74e4a72138f9c9ce4672b3989cb4e6a7373999d04e7273b39f9d24e7a352f816a42c411a6693229884d610f829d4fffe7433a29d2ce9a7473aa9d6ceba74f3a89d84ebe7633b39db4eca76f3b59dc4ee561dfff9da4ef9f073ba9decef27773bf9e44f027873cc9e7cf267953cba20510e883442a23511288b448a25511e79b1aa7c335296288d43489150429fff4652c323754498cf512e79d44ca26d13a8a144fa28d14a8a7454a2ad1668b745da2d517a8b1fff4692c4a3591b99e9d1728c3460a2fd18e8c9462a32d19a8d146aa36d1a68cf46ca38d1ae8eb470a3951ce8e93d08ddbe1dad0b2a4741aa88d422a7c4cf467a93e0fffcf5a8ed477a3d51e68f147ca3dd20e8fb484a3f51fe901488a40d20a90b4897c24f4bfff3e19ebcf8a91b48aa45d23291f491a475242925493a4a525692d497a4d5272933498a4dd2769434a39f1c6f1f10d4b585a32cd1644b105bd727abfff7c5cf6294d4a2a52d2929514a7a5052aa9534afa5652ae95b4b0a5752c69654b4a5ccf91f19fffa59bd767b54b5a5dd2f29714bda5f52ea9814bfa60d30a9874c5a62531a98f4c9a64532a9974cda694f9a37cf8a6a4ac3519a68d22688369a13e9fffd3329a94d1a69d35a9ab4d8a6bd3669b54dca6dd37a9bb4dfa70d3829c74e4a72d38bfff3e5a7553ae9d14e9a78d3ca9e74eca76d3ba9df4f0a7a53d69f14f7a7d53da9f34fba7e540a9fb501a80540e7cf1bd7c7353962c8d634a115842cf90fffc70a381505a83d412785509a83542aa1150ca87d42ea2750da88d44aa1d510a8cd47aa29fff7c946fe35f5159f5d46aa3151ba8e5476a3f520a90d48aa4d523a93d496a51529a9254aaa5752da9654c6a613e88e0be45a9ab1846c1a608b02186a8cfea7f1fffa9954cea6d535a9a54dea7953ea9c54e6a7753da9fd4eaa83540aa4550aa895439f67ffda995459ecd526a9554caa5d53aa9b54faa9d54aaa1555aa8d552aaf558aab5566ab755caad5586abb5609f7c745f28d53589a354d2a45510afffe3891c3ab1558eacb5689f5559aacf569ab55592ad956bab6d5beadd570ab955c6aeb573abc7ffe3971c59fe55e6ae957aabed5f2af7580abfd61aafd581ac1561eb07590ac8d616b09588ac5564ab13593ac5cfe638cf8d6ab2c5d1b269622c8867ffe85678ace5eb29596acbd66ab31599acdd656b3959dacf567eb455a0ad45686b495a9ad6d6abffef939fdd6b2b615aead5a15eb5f5b2ad9d6d2b6b5c0ad8d6eab715c5ae1571ab89682ae5d706b875c7ae4d7227db1d77d4b5656508e935491a4453fff9fecffa801403ad2d6e6d07688ade5a02d0b681b435a1ed17689b425a2ad1968eb46da42d1ffff9ffd0067e35ca9e0d73eba3693b48da6ed316a1b4cda6ad3969db505a7ed4769eb515a92d516a6c785ac2b9b4058e53e5daa0b1b46d9a648b621b8d8fffeb7b5ccad1d762ba55bbadbd6daba15ceaead776bb55d9aedd77abb95dfaf0d78abc15e7fffd78ebcd1b0af257cebcb5d4adf569ab19576aaf551aa5d516a7f539a99d4b6a4f521a8dd456b52daa6d4f608a0147a1f36d6b595a3acd5646b115fffe80d5e9b5a4f6ebe96abaf85aca3916b1b5bdaced6b6bab5b5ae2d738ddb5e5af6d816bbb5f4733fff5f5af94f768116cab055afed836c3b645b26d996cdb65db3ad9f6d1b685b4adab8d9b6a5b4edad6d9af8d0523a0f956aaac691b469a22d0869a67fff8cfc6ae7b96d8b705b9adcb6d7b6ddbaadc36e4b715b8edd38c1c615b9f1876e8c62e36a3a4d54b767ffe3a76f1b75cf7addd6f3b76dbc2ddf8d8b7c5beedfb6feb7ce3731bd8f2c6de3031e38dfb7e57da7ed1ad7b9b4d95ec8b633990d83edfff9e257e6df51e9afbdbfebff701b815c02e09703b82dc1ae0f70bb84dc46e118e0b8963d31ebfff8ea57f2c137109e2dc4ec17717b8c5c7ae2d714b8adc66e3971bb8edc8321190ac79e38b189909c905c6ac1f4098f53ea1ad2b294761ab08d822cfffd012c1b638b065c7ee47721b94dca2e5972ab975caee5b72fb9863dae63734c7be3871f190bb077ffe815612b99dcdabd1732b9cdcd6e6f738ba0dd1ae85743ba25d02e8f745ba6dd26e97748ba563e6e9d639a08c759f2cd5758aa370d3645c10e4fbae993f0fffcfcae9f753bad5d46eb1759bae5d6f21990ec86e43f221921c91e48b251924c92d04282b750fffdd96ebb75e9ca5d8aec775fbb9dd9b1f98e4c8a649b271939c94e4471f78e3c636c632d1760b08cfce35cf7469a2bd116867421a07d3fff58daf535aaec3613bb25dc6ee1767bb95dd2eed778bbadde6eef77bbbeddeaef977ebc1ddffffed58b0a5e26f1778db085e3ef11790ac75e2af19780bb55d4ae75722b855bcadb56c2b555a4b24f969bc758568511ec7d5b5b165a8ea35691b445bfffa05d05abd773bbb5dda2f25791bc15e52f2b796bd05e4ef317a2bd0deaef497a5bd1de9af59fffa095032f4f7a8bd4d866f5d7aabdc5f06f65797bc0ddbaead73eb935c3aded6deb635abad2d93acb65f42c2f4138f5bea9adeb2c4769abc8de22fbd6d86fffe8efa14dee6f797bbc645ef6f757e8c63e33f1938ccc65e32b19b8ced81e343603b00fffd062ed3621bdfdf010db799bf5df0ef7d7c2be95f1f2d596bd9863eb1cd92bc896cc76397d3d826542fad618a15c7b9f5ad6e59723b8d5c46e11746d236dfffaeb2bcef9361cbc35f22c477c4c89df52f9792cc9de4f327d7cada664f7289940d8cc7556331d9fffd882f8b5fbb115f1afa37d8beae3f6fb9951cb6eccf22b8e5c8b64b7669b1dd82ec6f2857e9b124fd2364f7569aabd516a67521a87d7ffe69c7ce506af5f92abed5ec2f63616bebdecf27f941bdb63fb287953dbeedf3697952da4ed21f5ffffb1299dafb342abeddfb6fd97eabf7645f0018ffca3e39f751954cb764bf695b32d8d6c0b6f5980c0c58f683b1d87cc357163a8dd34e917443b1c98edfffebdb79bbcd57e2f3d956afedf7728d945cac65572b3957cae6d37759b78dd56de77531edfffc736c4d628cb857eafbd7efcb7e00b2e39b0cc2e783331b7bcfc6dfb391b4ed9b6c7b60dbabd145fc2c754178ee3e75ab6b1c46f1a788bc21efffd80563d7f1ae9e57f1d1407bf95f3b2e57f3cc3660b303974cad6e5b66bb94dc9ee4b723b90597fffe859627bfa5902fef7f8c00e00f231948c80656f75d975dd6e60f701930da86ce3641b08dcae61300d629a0e4769f32d5d58fa37cd3e45f10fd8eec8763ec025fdb2ed960bfce5cffff989c02e62331599add866737b3bdcdec6f6b7e5bf1df87ffeca17f5b15e01ebfd80ac0466772bb999cd8e66f3f3bdbce4eecb735b82cf0ed4b675b22d856fcf42181bb20d0b63e4fae6b92cc91e46b223908cbfff3c6a176033017978c0d607b341834cd0e6cb36bbcacda6e633679b6de2ef13787bc2de0ef03fff80dc104fd70333c7cc3e0c33cf99fcdbe73f3ffbf4deee8a775fb97dbfe84769fb37d8fec1f78fa70c18d8fe8631f17d635b56628f135891c4462fb2fffe0cf33d81ccdce72b0659cdc1b67333979d0def6747791bf7de370377ebbf6e057027811fffc08e135eed81dc1ae57b3499e5cdc68573fb9d2dfcef7f793bb1dccee074ebb51d9cec87613c0ed16e196cab4308f7bec1ae0b304781ac08e0230c1157bb049fff9d5e07f047821c97662f3459a3cd3ef837c3bf8e05efeb84bc0fe11f08b843c20bf0506f01f651c1be78bfff848c25e7eb3a9a12e086ff37c5bccdda6e73709a72daa6cf3649b0ce1368ab04b5ec9d645b1e58cec55621b0c583ec0d67ffdabd1c7b0d5feb07162acc7663334b9a6db6673b6d5b69db46d9f6cdb65db26d8f6c5b61db07ffdab51ceb16590b351809c2567933f9a14e1270337f7be3de5eecf737b83d3a6d4f677b23d85edaf459862b2950be3e0fb46b8acd11e86b423a08d283d62ecde674ffff977cc6d8f33217fbd0bf04f84fc2ce14f10387fc3ee1ef0f3877c3ae1cf0e2865fffcf1d91f0c7600ceb66ef3f7a13d15f0a3825bfddf26f3776bb9ddc2edb76abb3dd92ec37883a73c26594e8331dd7d0b57d6428e13509184443fffc0846cdf3d83cc1360a738198fcdf66f7409a03cdd6807401a47cff6917489a43d216907480fb1fffe0a236b7e1d3be1270c1a30d0c680b3d19d5cdfe6ab32597acb1652b26591ac8163ab1a5c2dd2460eacaf4228ef3e69ac2b224711a888c4222fffdf89f3f645bf1e0e701d812befe0fb07b841c1de10f09d850c27e19b0fb861c3de1eb0f3878fffbe8ac8d864c2c6103055817bff5f9ef9f7b7bcfde1eedf757b9fdc9ee1f6f7b6fdb1ed5f697e0a68670f9654a19c7cdf66d73599a3ccd66473119fffec89a1ad0b610b40ba1ca0fe877437be5e3a70af855c71e22f1bf8ddc6de3671af8d5c69e347ffe8439e6b2b619f3b1a1ed17681b48dc43e17705b7fdbe6de76edb73db86db76d5b67db26d8771d74ed87eb2450d23eafb56ba2cd51ea6b523a88d6c09fffb0ed96b04f9c2c17e76b3d3a2fd18e8cb4c7a62d30e9834bfa5ed2ee9734b7a5ad2ce962c05fffb25611ac3da78c2a692b467a20d0467ab3b79c3cd5e64f2f7963ca5e4cf237903c75e34f8e1a66c3fd9668411e07d035816408e035011804411f4c2ae11ffff9ebcf961473e19efcf767b73d9a07d3d682f551aa7d536a97549aa3d516a87541fff8efe1ab10183fd38e997497a34d11682b3e99dcce266b332997ccb2653326991cc8263b31a9c72d55614ac5f4368fb3ed9aecb3647b1ad88ec2366bafffec9b630bf360af4499d7cf9f10b8edc44e45f22b823c88e43f21b90bc84e41f20b903c80fffb58ac0d658c2b6943501868e3c69a3891c30e0c70037d1bd0ddc6e83711b70dac6d03651b10e46eac310564ca1c47e1f70d7859c23e0d7047811c7fff0d3a4cd26e1b74a5a49e3068d788dc5de2e716f8b5c59e2c715f8adc55e2a714f8a5c51e286207447a36fffe14f49da6be44f1df4f3c47e17f05f7ffbe7de7eedf73fb87db7ed5f67fb27d87f17b55386bb18cfde36ef7769babdd16e67721b87defff816b2dffff02785ec2ce22310f886c42e21310789ac4ce26312f896c4ae253127892c48e242c69fffc4561c30b9844c166052ff97e4be65ed2f39784bb65d52e79724b865bd2db96c4b565a53921a38c5059828491e17d235916488e43521190449fff8f2580f05d86ed27e953951c8fe477297919ca3e517287941c9fe4f7277939c9be4d7267931fff8f159770b589bd55e9f7923c73e30f127863c15e00efa77a3bb9dd0ee276e3b59da0eca7623ca7d29e1bec0b4358fdbeedaf6b3b47d9aec8f623bfffd8cb4c9a7bd1d69ab8f3cc0e5272fb97bcbce5df2eb973cb8e5bf2db96bcb4e59f2cb963cb0fffe83347962dd366ab794dc92e3d718b895c32e0cf00b7d5bd2ddd6e8b715b72dad6d0b655b12e6169fb13b65ea1e47f1f78d7c59e23f0d7847c11e7ffdebd3dfd426a0f505857d4c687f52da95d4a6a4f525a91d486a3f51da8dd466a2f515a89d447fff0d940dd573d7f4ffa67d28e8df443a09cf8e7673839a9cc8e5e72c3949c98e4672038e9c68f17f52f89eb2e50de3eefb76bbacdd1ee6b723b88dffff64eb1ad9f2c9365fb30d9e2cef676b3ad9d2ce7672b38d9c2cdf66eb36d9b2cd766ab34d9a3fff662b25d8dec3f607af7d75eb7f5a7ac7d5deabf547a97d45e9ff4e7a67d2de93f487a37d15f835a9ac38d9e68731f97dcb5e56728f935c91e4473fffa076227599a3bd6568e7591ac7d636b17589ac3d616b07581abfd5f6af7579abbd5d6ae757143bc4e7fff559a9cd3e69b74aba3dd12e8373eb9ddce2e6b732b97dcb2e53726b91dc82e3b71abca9d65e23ec9f40f8e7be3da9eb0f4679a3c89e20fc39e1cbfff88cc45e23b1438b8c5be2db16b8b4c59e2cb1638b0c57e2bb15b8acc55e2ab1538a8fffe27f11b875c2ee11705b815bfedf96f9b7b5bcede16edb755b9edc96e1b6f5b6edb16d5b695e5feabf17567aa1d47e9f74d7a59d23e8d7447a11d7fff53bab2d5a6acf955d09e84741fa0dd05e82740fa05d01e8073ff9fdcfde7e73ef9f5cf9e7c7fff503ac9d34ea67983cade4af1f78cbc4de1af07780bbeddeaeef774bb8ddbaed7768bb2dd8af4375638b9b3ed0f63fafbd6beacf51fa6bd23e88f70effffe7ae1d2c67cf2e78f3c39dfceee76f3b39d7ceae74f3a39cfce6e72f3939c7ce2e70f383179fffe8658db0edcc4e5672538f9c64e2670d3839c04df66f53779ba4dc66dd36b9b44d966c539e9ab5c52599284d1e67d3359964c8e6353119844d67bffff4f7a798bbe8574e7a71d37e9b74d7a69d33e9974c7a61d2fe9774b7a59d2be9574a7a51fffb33743b9ed8a2e6372bb92dc7ee33713b86dc1ee036fbb7adbbedd36e3b6edb5eda36cbb62dd3ad66e2f6cfd43e8ff3ef9afcb3e47f1af88fc23efffe29b50bae4d4deb8b5c3ae0d6feb7b5bbadcd6deb6b5b3ad8d6beb5b5abad4d69eb4b5a3ad0c5f7fff59dab6d4f6a1b4dda56d1f689b41d9f6cef671b35d996cbf659b29d936c8f641b1dd8d6e62eb9714b665a12c795f4ad65592a394d4a465112ffff5fdafdd7e6bef5f5af9d7c6bdf5edaf5d7a6bcf5e5af1d786bbf5ddaedd766baf5d5ae9d747fff5cdacfd5bea7f50fa6fd2be8ff44fa0fcfbe77f38f9afccbe5ff2cf94fc9be47f20f8efc6bf4fb5ff8bfb3fd0fe3fefbf6bfacfd1fe6bf23f88ff0bfcdee6ef373fffcdae6cf3639afcd6e6af3539a7cd2e68f34399fccee66f333997ccae64f323a77fffe85f3cf0b7cc3e55f24f8f7c63e25f0cf837c03df5ef4f777ba3dc5edcf6b7b43d95ec4f9b7ae3c51d98e8471e37d1b58d6468e3351918c447fffe937497a49d23e917487a41d1fe8f7477a39d1be8d7467a31d17e8b7457a29d13e897447a21d3fffff43f9efcdfe63f2bf92fc7fe33f13f86fc1fe03efbf7afbbfdd3ee3f6efb5fda3ecbf62fd27d73e29eccf4278f3be9daceb274739a9c8ce227
open Friedland.Binary.PivotSteps
def mask := geometric 7488 7747
def z0 : State := (blocks 7488 (row 13 24 24 P) 10 7747 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7488 mask 23 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7488 mask 23 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7488 mask 23 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7488 mask 23 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7488 mask 23 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7488 mask 23 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7488 mask 23 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7488 mask 23 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7488 mask 23 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7488 mask 23 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7488 mask 23 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7488 mask 23 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7488 mask 23 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7488 mask 23 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7488 mask 23 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7488 mask 23 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7488 mask 23 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7488 mask 23 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7488 mask 23 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7488 mask 23 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7488 mask 23 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7488 mask 23 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7488 mask 23 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7488 mask 23 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7488 mask 24 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7488 mask 24 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7488 mask 24 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7488 mask 24 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7488 mask 24 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7488 mask 24 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7488 mask 24 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7488 mask 24 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7488 mask 24 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7488 mask 24 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7488 mask 24 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7488 mask 24 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7488 mask 24 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7488 mask 24 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7488 mask 24 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7488 mask 24 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7488 mask 24 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7488 mask 24 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7488 mask 24 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7488 mask 24 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7488 mask 24 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7488 mask 24 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7488 mask 24 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7488 mask 24 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7488 mask 25 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7488 mask 25 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7488 mask 25 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7488 mask 25 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7488 mask 25 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7488 mask 25 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7488 mask 25 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7488 mask 25 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7488 mask 25 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7488 mask 25 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7488 mask 25 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7488 mask 25 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7488 mask 25 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7488 mask 25 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7488 mask 25 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7488 mask 25 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7488 mask 25 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7488 mask 25 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7488 mask 25 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7488 mask 25 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7488 mask 25 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7488 mask 25 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7488 mask 26 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7488 mask 26 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7488 mask 26 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7488 mask 26 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7488 mask 26 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7488 mask 26 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7488 mask 26 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7488 mask 26 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7488 mask 26 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7488 mask 26 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7488 mask 26 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7488 mask 26 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7488 mask 26 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7488 mask 26 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7488 mask 26 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7488 mask 26 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7488 mask 26 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7488 mask 26 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7488 mask 26 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7488 mask 26 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7488 mask 27 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7488 mask 27 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7488 mask 27 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7488 mask 27 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7488 mask 27 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7488 mask 27 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7488 mask 27 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7488 mask 27 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7488 mask 27 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7488 mask 27 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7488 mask 27 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7488 mask 27 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7488 mask 27 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7488 mask 27 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7488 mask 27 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7488 mask 27 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7488 mask 27 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7488 mask 27 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7488 mask 28 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7488 mask 28 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7488 mask 28 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7488 mask 28 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7488 mask 28 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7488 mask 28 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7488 mask 28 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7488 mask 28 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7488 mask 28 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7488 mask 28 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7488 mask 28 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7488 mask 28 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7488 mask 28 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7488 mask 28 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7488 mask 28 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7488 mask 28 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7488 mask 29 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7488 mask 29 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7488 mask 29 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7488 mask 29 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7488 mask 29 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7488 mask 29 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7488 mask 29 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7488 mask 29 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7488 mask 29 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7488 mask 29 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7488 mask 29 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7488 mask 29 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7488 mask 29 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7488 mask 29 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7488 mask 30 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7488 mask 30 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7488 mask 30 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7488 mask 30 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7488 mask 30 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7488 mask 30 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7488 mask 30 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7488 mask 30 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7488 mask 30 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7488 mask 30 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7488 mask 30 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7488 mask 30 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7488 mask 31 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7488 mask 31 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7488 mask 31 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7488 mask 31 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7488 mask 31 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7488 mask 31 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7488 mask 31 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7488 mask 31 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7488 mask 31 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7488 mask 31 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7488 mask 31 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7488 mask 31 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7488 mask 32 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7488 mask 32 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7488 mask 32 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7488 mask 32 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7488 mask 32 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7488 mask 32 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7488 mask 32 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7488 mask 32 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7488 mask 32 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7488 mask 32 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7488 mask 32 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7488 mask 32 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7488 mask 33 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7488 mask 33 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7488 mask 33 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7488 mask 33 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7488 mask 33 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7488 mask 33 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7488 mask 33 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7488 mask 33 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7488 mask 33 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7488 mask 33 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7488 mask 34 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7488 mask 34 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7488 mask 34 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7488 mask 34 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7488 mask 34 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7488 mask 34 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7488 mask 34 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7488 mask 34 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7488 mask 35 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7488 mask 35 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7488 mask 35 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7488 mask 35 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7488 mask 35 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7488 mask 35 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7488 mask 35 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7488 mask 35 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7488 mask 36 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7488 mask 36 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7488 mask 36 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7488 mask 36 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7488 mask 36 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7488 mask 36 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7488 mask 36 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7488 mask 36 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7488 mask 37 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7488 mask 37 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7488 mask 37 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7488 mask 37 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7488 mask 37 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7488 mask 37 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7488 mask 38 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7488 mask 38 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7488 mask 38 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7488 mask 38 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7488 mask 38 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7488 mask 38 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7488 mask 39 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7488 mask 39 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7488 mask 39 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7488 mask 39 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7488 mask 39 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7488 mask 39 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7488 mask 40 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7488 mask 40 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7488 mask 40 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7488 mask 40 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7488 mask 40 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7488 mask 40 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7488 mask 41 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7488 mask 41 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7488 mask 41 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7488 mask 41 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7488 mask 41 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7488 mask 41 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7488 mask 42 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7488 mask 42 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7488 mask 42 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7488 mask 42 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7488 mask 43 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7488 mask 43 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7488 mask 43 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7488 mask 43 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7488 mask 44 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7488 mask 44 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7488 mask 44 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7488 mask 44 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7488 mask 45 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7488 mask 45 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7488 mask 45 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7488 mask 45 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7488 mask 46 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7488 mask 46 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7488 mask 46 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7488 mask 46 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7488 mask 47 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7488 mask 47 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7488 mask 47 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7488 mask 47 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7488 mask 48 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7488 mask 48 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7488 mask 49 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7488 mask 49 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7488 mask 49 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7488 mask 49 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7488 mask 50 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7488 mask 50 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7488 mask 51 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7488 mask 51 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7488 mask 51 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7488 mask 51 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7488 mask 52 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7488 mask 52 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7488 mask 53 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7488 mask 53 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7488 mask 54 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7488 mask 54 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7488 mask 55 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7488 mask 55 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7488 mask 56 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7488 mask 56 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7488 mask 57 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7488 mask 57 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7488 mask 58 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7488 mask 58 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7488 mask 59 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7488 mask 59 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7488 mask 60 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7488 mask 60 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7488 mask 61 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7488 mask 61 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7488 mask 63 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7488 mask 63 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7488 mask 64 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7488 mask 64 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7488 mask 65 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7488 mask 65 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7488 mask 67 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7488 mask 67 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7488 mask 69 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7488 mask 69 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7488 mask 71 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7488 mask 71 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7488 mask 73 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7488 mask 73 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7488 mask 75 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7488 mask 75 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7488 mask 78 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7488 mask 78 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7488 mask 80 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7488 mask 80 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7488 mask 83 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7488 mask 83 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7488 mask 87 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7488 mask 87 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7488 mask 90 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7488 mask 90 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7488 mask 95 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7488 mask 95 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7488 mask 100 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7488 mask 100 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7488 mask 106 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7488 mask 106 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 7488 mask 113 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 7488 mask 113 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 7488 mask 122 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 7488 mask 122 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 7488 mask 133 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 7488 mask 133 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 7488 mask 147 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 7488 mask 147 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 7488 mask 167 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 7488 mask 167 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 7488 mask 199 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 7488 mask 199 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 7488 mask 255 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 7488 mask 255 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 7488 mask 400 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 7488 mask 400 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 7488 mask 48 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 7488 mask 48 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7488 mask 1 z172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 24 24 127 P 7745 ops=true :=
  PivotSteps.verify_of_pass 13 24 24 127 P 7745 ops (by decide) (by decide)
    (PivotSteps.append 7488 mask 23 7722 z0 z1 step0 (PivotSteps.append 7488 mask 23 7699 z1 z2 step1 (PivotSteps.append 7488 mask 23 7676 z2 z3 step2 (PivotSteps.append 7488 mask 23 7653 z3 z4 step3 (PivotSteps.append 7488 mask 23 7630 z4 z5 step4 (PivotSteps.append 7488 mask 23 7607 z5 z6 step5 (PivotSteps.append 7488 mask 23 7584 z6 z7 step6 (PivotSteps.append 7488 mask 23 7561 z7 z8 step7 (PivotSteps.append 7488 mask 23 7538 z8 z9 step8 (PivotSteps.append 7488 mask 23 7515 z9 z10 step9 (PivotSteps.append 7488 mask 23 7492 z10 z11 step10 (PivotSteps.append 7488 mask 23 7469 z11 z12 step11 (PivotSteps.append 7488 mask 24 7445 z12 z13 step12 (PivotSteps.append 7488 mask 24 7421 z13 z14 step13 (PivotSteps.append 7488 mask 24 7397 z14 z15 step14 (PivotSteps.append 7488 mask 24 7373 z15 z16 step15 (PivotSteps.append 7488 mask 24 7349 z16 z17 step16 (PivotSteps.append 7488 mask 24 7325 z17 z18 step17 (PivotSteps.append 7488 mask 24 7301 z18 z19 step18 (PivotSteps.append 7488 mask 24 7277 z19 z20 step19 (PivotSteps.append 7488 mask 24 7253 z20 z21 step20 (PivotSteps.append 7488 mask 24 7229 z21 z22 step21 (PivotSteps.append 7488 mask 24 7205 z22 z23 step22 (PivotSteps.append 7488 mask 24 7181 z23 z24 step23 (PivotSteps.append 7488 mask 25 7156 z24 z25 step24 (PivotSteps.append 7488 mask 25 7131 z25 z26 step25 (PivotSteps.append 7488 mask 25 7106 z26 z27 step26 (PivotSteps.append 7488 mask 25 7081 z27 z28 step27 (PivotSteps.append 7488 mask 25 7056 z28 z29 step28 (PivotSteps.append 7488 mask 25 7031 z29 z30 step29 (PivotSteps.append 7488 mask 25 7006 z30 z31 step30 (PivotSteps.append 7488 mask 25 6981 z31 z32 step31 (PivotSteps.append 7488 mask 25 6956 z32 z33 step32 (PivotSteps.append 7488 mask 25 6931 z33 z34 step33 (PivotSteps.append 7488 mask 25 6906 z34 z35 step34 (PivotSteps.append 7488 mask 26 6880 z35 z36 step35 (PivotSteps.append 7488 mask 26 6854 z36 z37 step36 (PivotSteps.append 7488 mask 26 6828 z37 z38 step37 (PivotSteps.append 7488 mask 26 6802 z38 z39 step38 (PivotSteps.append 7488 mask 26 6776 z39 z40 step39 (PivotSteps.append 7488 mask 26 6750 z40 z41 step40 (PivotSteps.append 7488 mask 26 6724 z41 z42 step41 (PivotSteps.append 7488 mask 26 6698 z42 z43 step42 (PivotSteps.append 7488 mask 26 6672 z43 z44 step43 (PivotSteps.append 7488 mask 26 6646 z44 z45 step44 (PivotSteps.append 7488 mask 27 6619 z45 z46 step45 (PivotSteps.append 7488 mask 27 6592 z46 z47 step46 (PivotSteps.append 7488 mask 27 6565 z47 z48 step47 (PivotSteps.append 7488 mask 27 6538 z48 z49 step48 (PivotSteps.append 7488 mask 27 6511 z49 z50 step49 (PivotSteps.append 7488 mask 27 6484 z50 z51 step50 (PivotSteps.append 7488 mask 27 6457 z51 z52 step51 (PivotSteps.append 7488 mask 27 6430 z52 z53 step52 (PivotSteps.append 7488 mask 27 6403 z53 z54 step53 (PivotSteps.append 7488 mask 28 6375 z54 z55 step54 (PivotSteps.append 7488 mask 28 6347 z55 z56 step55 (PivotSteps.append 7488 mask 28 6319 z56 z57 step56 (PivotSteps.append 7488 mask 28 6291 z57 z58 step57 (PivotSteps.append 7488 mask 28 6263 z58 z59 step58 (PivotSteps.append 7488 mask 28 6235 z59 z60 step59 (PivotSteps.append 7488 mask 28 6207 z60 z61 step60 (PivotSteps.append 7488 mask 28 6179 z61 z62 step61 (PivotSteps.append 7488 mask 29 6150 z62 z63 step62 (PivotSteps.append 7488 mask 29 6121 z63 z64 step63 (PivotSteps.append 7488 mask 29 6092 z64 z65 step64 (PivotSteps.append 7488 mask 29 6063 z65 z66 step65 (PivotSteps.append 7488 mask 29 6034 z66 z67 step66 (PivotSteps.append 7488 mask 29 6005 z67 z68 step67 (PivotSteps.append 7488 mask 29 5976 z68 z69 step68 (PivotSteps.append 7488 mask 30 5946 z69 z70 step69 (PivotSteps.append 7488 mask 30 5916 z70 z71 step70 (PivotSteps.append 7488 mask 30 5886 z71 z72 step71 (PivotSteps.append 7488 mask 30 5856 z72 z73 step72 (PivotSteps.append 7488 mask 30 5826 z73 z74 step73 (PivotSteps.append 7488 mask 30 5796 z74 z75 step74 (PivotSteps.append 7488 mask 31 5765 z75 z76 step75 (PivotSteps.append 7488 mask 31 5734 z76 z77 step76 (PivotSteps.append 7488 mask 31 5703 z77 z78 step77 (PivotSteps.append 7488 mask 31 5672 z78 z79 step78 (PivotSteps.append 7488 mask 31 5641 z79 z80 step79 (PivotSteps.append 7488 mask 31 5610 z80 z81 step80 (PivotSteps.append 7488 mask 32 5578 z81 z82 step81 (PivotSteps.append 7488 mask 32 5546 z82 z83 step82 (PivotSteps.append 7488 mask 32 5514 z83 z84 step83 (PivotSteps.append 7488 mask 32 5482 z84 z85 step84 (PivotSteps.append 7488 mask 32 5450 z85 z86 step85 (PivotSteps.append 7488 mask 32 5418 z86 z87 step86 (PivotSteps.append 7488 mask 33 5385 z87 z88 step87 (PivotSteps.append 7488 mask 33 5352 z88 z89 step88 (PivotSteps.append 7488 mask 33 5319 z89 z90 step89 (PivotSteps.append 7488 mask 33 5286 z90 z91 step90 (PivotSteps.append 7488 mask 33 5253 z91 z92 step91 (PivotSteps.append 7488 mask 34 5219 z92 z93 step92 (PivotSteps.append 7488 mask 34 5185 z93 z94 step93 (PivotSteps.append 7488 mask 34 5151 z94 z95 step94 (PivotSteps.append 7488 mask 34 5117 z95 z96 step95 (PivotSteps.append 7488 mask 35 5082 z96 z97 step96 (PivotSteps.append 7488 mask 35 5047 z97 z98 step97 (PivotSteps.append 7488 mask 35 5012 z98 z99 step98 (PivotSteps.append 7488 mask 35 4977 z99 z100 step99 (PivotSteps.append 7488 mask 36 4941 z100 z101 step100 (PivotSteps.append 7488 mask 36 4905 z101 z102 step101 (PivotSteps.append 7488 mask 36 4869 z102 z103 step102 (PivotSteps.append 7488 mask 36 4833 z103 z104 step103 (PivotSteps.append 7488 mask 37 4796 z104 z105 step104 (PivotSteps.append 7488 mask 37 4759 z105 z106 step105 (PivotSteps.append 7488 mask 37 4722 z106 z107 step106 (PivotSteps.append 7488 mask 38 4684 z107 z108 step107 (PivotSteps.append 7488 mask 38 4646 z108 z109 step108 (PivotSteps.append 7488 mask 38 4608 z109 z110 step109 (PivotSteps.append 7488 mask 39 4569 z110 z111 step110 (PivotSteps.append 7488 mask 39 4530 z111 z112 step111 (PivotSteps.append 7488 mask 39 4491 z112 z113 step112 (PivotSteps.append 7488 mask 40 4451 z113 z114 step113 (PivotSteps.append 7488 mask 40 4411 z114 z115 step114 (PivotSteps.append 7488 mask 40 4371 z115 z116 step115 (PivotSteps.append 7488 mask 41 4330 z116 z117 step116 (PivotSteps.append 7488 mask 41 4289 z117 z118 step117 (PivotSteps.append 7488 mask 41 4248 z118 z119 step118 (PivotSteps.append 7488 mask 42 4206 z119 z120 step119 (PivotSteps.append 7488 mask 42 4164 z120 z121 step120 (PivotSteps.append 7488 mask 43 4121 z121 z122 step121 (PivotSteps.append 7488 mask 43 4078 z122 z123 step122 (PivotSteps.append 7488 mask 44 4034 z123 z124 step123 (PivotSteps.append 7488 mask 44 3990 z124 z125 step124 (PivotSteps.append 7488 mask 45 3945 z125 z126 step125 (PivotSteps.append 7488 mask 45 3900 z126 z127 step126 (PivotSteps.append 7488 mask 46 3854 z127 z128 step127 (PivotSteps.append 7488 mask 46 3808 z128 z129 step128 (PivotSteps.append 7488 mask 47 3761 z129 z130 step129 (PivotSteps.append 7488 mask 47 3714 z130 z131 step130 (PivotSteps.append 7488 mask 48 3666 z131 z132 step131 (PivotSteps.append 7488 mask 49 3617 z132 z133 step132 (PivotSteps.append 7488 mask 49 3568 z133 z134 step133 (PivotSteps.append 7488 mask 50 3518 z134 z135 step134 (PivotSteps.append 7488 mask 51 3467 z135 z136 step135 (PivotSteps.append 7488 mask 51 3416 z136 z137 step136 (PivotSteps.append 7488 mask 52 3364 z137 z138 step137 (PivotSteps.append 7488 mask 53 3311 z138 z139 step138 (PivotSteps.append 7488 mask 54 3257 z139 z140 step139 (PivotSteps.append 7488 mask 55 3202 z140 z141 step140 (PivotSteps.append 7488 mask 56 3146 z141 z142 step141 (PivotSteps.append 7488 mask 57 3089 z142 z143 step142 (PivotSteps.append 7488 mask 58 3031 z143 z144 step143 (PivotSteps.append 7488 mask 59 2972 z144 z145 step144 (PivotSteps.append 7488 mask 60 2912 z145 z146 step145 (PivotSteps.append 7488 mask 61 2851 z146 z147 step146 (PivotSteps.append 7488 mask 63 2788 z147 z148 step147 (PivotSteps.append 7488 mask 64 2724 z148 z149 step148 (PivotSteps.append 7488 mask 65 2659 z149 z150 step149 (PivotSteps.append 7488 mask 67 2592 z150 z151 step150 (PivotSteps.append 7488 mask 69 2523 z151 z152 step151 (PivotSteps.append 7488 mask 71 2452 z152 z153 step152 (PivotSteps.append 7488 mask 73 2379 z153 z154 step153 (PivotSteps.append 7488 mask 75 2304 z154 z155 step154 (PivotSteps.append 7488 mask 78 2226 z155 z156 step155 (PivotSteps.append 7488 mask 80 2146 z156 z157 step156 (PivotSteps.append 7488 mask 83 2063 z157 z158 step157 (PivotSteps.append 7488 mask 87 1976 z158 z159 step158 (PivotSteps.append 7488 mask 90 1886 z159 z160 step159 (PivotSteps.append 7488 mask 95 1791 z160 z161 step160 (PivotSteps.append 7488 mask 100 1691 z161 z162 step161 (PivotSteps.append 7488 mask 106 1585 z162 z163 step162 (PivotSteps.append 7488 mask 113 1472 z163 z164 step163 (PivotSteps.append 7488 mask 122 1350 z164 z165 step164 (PivotSteps.append 7488 mask 133 1217 z165 z166 step165 (PivotSteps.append 7488 mask 147 1070 z166 z167 step166 (PivotSteps.append 7488 mask 167 903 z167 z168 step167 (PivotSteps.append 7488 mask 199 704 z168 z169 step168 (PivotSteps.append 7488 mask 255 449 z169 z170 step169 (PivotSteps.append 7488 mask 400 49 z170 z171 step170 (PivotSteps.append 7488 mask 48 1 z171 z172 step171 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7488

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness7488 : BoundedSquare 13 24 :=
  LiftTwo.bounded 13 24 Ex7488.P 7745 Ex7488.ops (by decide) (by decide) Ex7488.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H3_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness7488
