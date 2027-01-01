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
namespace Friedland.Binary.Ex7436
def P : Array Point := #[(276,38198626,56870316),(1644,51256048,4235028),(523,7913391,33248086),(1559,30164835,31691842),(1335,25475547,52930329),(430,6298811,32739507),(59,59949492,56087247),(799,29042507,40764474),(1562,51483078,141335),(1426,29889429,17873142),(1478,53809657,15351973),(1211,63436043,6860349),(1847,21302343,2052860),(46,1707643,43590304),(1109,617733,63025234),(1805,25582184,46069152),(444,65031218,28327764),(1487,1948895,35408611),(455,51251107,29386139),(1924,33273397,37101779),(478,23199563,15493192),(1387,14682147,51066339),(942,63904044,19446915),(1898,1442150,27929363),(1716,61489828,37343018),(1889,43103646,6710905),(381,42235159,66608461),(1483,57710035,19890423),(248,49871729,22326796),(1835,48417999,65313854),(1457,33608099,62843464),(1981,28327122,34072328),(1700,61081486,44983446),(389,20358717,19069613),(1204,65327218,59222164),(1023,56787348,63143635),(1035,26397515,39527273),(1748,2316990,32227487),(498,49910920,53512894),(828,27804142,44610183),(355,24637264,36829262),(1808,47180267,52065584),(1382,49540802,25145895),(178,29458217,44544033),(1042,7243145,52240400),(336,34959586,56368194),(806,24865356,32862776),(1501,1984743,31495542),(90,20705060,47203173),(1738,65980611,41259249),(1215,38800729,26414028),(1326,11431942,11314172),(1029,15229508,65906048),(26,51708933,13389317),(1106,61745956,57733070),(1123,15581077,27142507),(1053,23073765,63919005),(1736,38775154,23707828),(941,61052626,18071040),(1351,36775410,40865596),(1961,48949218,383134),(786,52590213,57508883),(1681,64065229,59470505),(1922,49694343,34393289),(1658,8673783,34807911),(1593,37672089,13789883),(873,63734582,3766371),(986,58385394,24477022),(1168,37205235,13410997),(1928,33871218,27742808),(994,54583096,23943770),(849,23224897,106351),(1103,36246139,41841669),(1611,41100990,22222259),(939,40255601,1877370),(1648,15408533,42639033),(363,36960628,39222506),(371,57781327,6147267),(1636,36978940,53492312),(1744,54790185,62474999),(523,2178296,56488540),(1933,45171885,4728053),(171,58255735,1120090),(928,977104,50609834),(1548,18870790,16747637),(551,7347658,53505073),(1280,12388980,23113828),(595,4665099,11238743),(327,17127264,35391900),(1950,11284017,44067473),(559,43500154,47753992),(604,30514510,47152403),(660,33319126,31794235),(234,1586090,20938297),(792,23041324,28247375),(1631,12619105,17342329),(223,17009289,60385798),(1496,34233304,65547797),(429,64797871,40644393),(885,54830604,65468283),(43,15124595,1198868),(814,9828882,2370691),(1473,64417351,10752692),(913,47285284,33977843),(1389,28633006,36554344),(1705,14804199,65563760),(1999,42330382,53540181),(1424,34668407,30255698),(458,35158028,43520530),(63,26501157,45291946),(1180,53914290,21558442),(1352,42342195,28608468),(121,49489516,20039107),(258,64954892,14235917),(1794,3183657,20561259),(145,57613927,5130215),(636,61550661,63034580),(611,49918400,10617119),(853,37912531,16935466),(268,569101,37629103),(1800,57077879,2544536),(1210,54989951,14602241)]
def ops : ℕ := 0x80080060040028018014007004002c01200c007003401e0100088054024013fff805002c01700c006403401b00e007404001e00f8088042023012009c04a02901300a005c02c01500ac05e03001880cc06402d01b80d006a03601d80e007203c01ffffc07c03d01d0100082042022010c08a047023012409004a026012c0a004d027814c09dfff02881480a805502b01640b005a02e015c0b605f03001740bc06203281840cc06303201a00d806703501ac0d206d03a01c40dc06f03801c80e607bfff81d40ec07703c01e40fa07c03f01fc10a08203d020c100081043022c1100840450230112087046823811e0930480248122094fff826012e09504d026413609604f827013a09e05002881460a505382a41420a405302a015a0ac05502ac15c0af05902c01620b4fff82cc16a0b805b02e416e0ba05e82f01760be05f830c1820c006283181840c706203281960cc0647ffc1920d0066833c1a80ce06983481aa0d106b83581b00da06c83741b80db07103781be0e107183801ca0e707403981d40e407683ac1d20ee07603c81de0f1fff83cc1e00f407a83d81ee0f908003ec1f00fa07e03fc1fc10308083f4204105083041c208108fff843021410b084843821a10f08b8444226110089045422811608c046c23211c08d048024211f08e8478244123092049824a12909404a826612b093fffc25812d09784c026212e09904d426e13409c04f827413909f84ec26c13c09e85002821420a20514287fff0a3052028e14a0a9053029a1490a7053c2a01540a5854c2a21550ac85582ae1580ad056c2ba15e0ae059c2be1600b185842c41640b305a82ca1690b405ac2d9fff0b885b82e816f0b985c02da1760b905d42ee17a0bc05e42f617c0bf85f430017e0c0860bffe1830c2061430e1880c4861831618a0c6063c32218d0c706583241930ca86503201980cb866c33819a0cc867833e1a20d0868033a1a40d3868c34c1a5fff86a03521aa0d606ac35c1ad0d786c43601b30d906d036a1b60dc06dc3721ba0de06ec37c1bd0df87003841c10e1fffc38c1c50e2072038e1cb0e887243941cc0ea073839a1cf0e807483a61d60ed87603aa1d90ee075c3b41dd0f007783c21df0f107903c61e6fff87943ce1e80f487ac3d41ec0f887b43de1f00f707d03e41f50fb07e03ee1fa0fe07e43e61fdfff87ec3fe200100880c40c20910207f840420a104083041a20b107084042420f109884442821510d086043221610b886c44422510e889844622411388a3ffe22a11488ac45822e11688c045e23611888c846623411b8a9046a23c11c0a985522a71540aac555fff1528ab455c2ac1590ac05622af1598ad85682bc15c0ae456a2b715d0af45862bb15f8b045802be1610b145882ca1630b1c5902cb1660b345a023e1677ffc59e2d51648b445a42d41698b585b02d716c8b6c5b42dc16e8b785be2e01708b885c62e51738bafffe2e41730ba05d22f21768ba85e02ee1778bcc5d82f417a8be05ec2f117b8bf45f230017d0bfc5fc2fc17d8c046043041828c0c60e3061840c2447e30bfff8c3062e30a1868c386223121878c4c62031518a0c6463831818b0c6c63c31a18e8c8463e3231917ffc6403241928c986543281948cac65c32d1938cb066232f1990cd46683301998ce866c33719c0ce467833b19f8cf86823431a10cf46883471a288e7ffe3401a48d206963461a50d3069c3521a80d3c69a3531aa0d446b03571ad0d546ac3591ad8d806ba3661ae7ffc6be35e1b18d946c83691b08d9c6d43681b10dac6da36c1b70dc06de3711b90dec6f23731ba0df86ea37c1bb0ddc6fa3781c00dfc6f4381120fffc7163831c20e1c70438a1c40e1470c3901c78e3871238d1cb0e4472438c1c98e5472e3981ca0e74733fff1cd0e6c74439c1d00e7873e3a11d18e9c7483a51d48eb87503a61d60eac7543b11d68ebc7663b01d90ed076a3b71db0ee07723ba1de0eec77a23d1df7ffc7803c11e18efc78c3c21e58f147883c91e38f287903cc1e70f3479e3d01ea0f447a43d51eb0f5fffe3d81e98f647b43dc1ee8f787b63e01f28f7c7c23e31f30f907d23e71f10fa07d63ea1f60fb47de3f31f90fb87ea3f11f80fd07ec3f71fc0fe8481fff1fc8ff07fa3fb1ff0ffc8004022019010802406204101480e409205103081640e208903c820415206fffc826414209105882e41820d906883e41c20f1094840419211108483a428212108c852427216109885643021710a886243221690d085e435219890fffe43721b10e087243b21e90e887c43c22010fc886441222110888c445223912489444c225913489c448228914fffe45022791508ae45522911588b045b22c91688b845e23011748c246223391948cc463232117c8d046923611ac8d446e23691bc8e8475123fffc8ec47323c11c08ee47923891f48e447a23d91f090247e23f9200906486242121c904485244122491448bfff923891a48c247924092249224a125892649724a926893049924d927093a49f24f12849444a0252928c94c4a825512b495c4a425392c0968244fff92cc96c4ac25a92bc9624b725c12c89724bb25d12f097c4bd26092fc98e4c626413309944c92659337ffe4ce268133c9a44d426c134c9a24d626a93689c24d726d93649b84e426e9380a9054a2a49530a9654d2a7153caa05522a99550aa25572ab13884845552ac7ffcab45592ad9570ac055d2af1584ac65622af959cacc5652b41590ad856e2b495b4ae056f2b57ffcad65712b915d0ae65752bb95d8af25782bd15ecafc5802c095f0afa57f2c41610b045832c2961cb0c5892c5162cb185902c71644b1a5932728934b2e5942c9163fffe5952cc1658b3259a2cd9678b3a59f2d19680b4a5a12ce1698b485a72d41688b525ab2d516b3ffe5ad2d896bcb5c5b52d916ccb685b72dc16c0b7a5b92dd96e8b805b62df16fcb785c32e09714b8c5c22e21720b925c72e61728b964e8123173cb9a5d02e7174bffe5d32ea9760bb25d42eb9744bac5da2ee176cbba5e12ef1780bc45e42f3977cbc65ed2f37ffcbca5eb2f717a0be45f12f617a4be05ea2fa17bcbe65f52fb17dcbf45f82fc97ecbf86022ff17fcc0a6013001810c065fd303181c9c6245fff9820c1260a306182cc1a60e3079844c2061330a9848c2c61730a1860c3261a30e1874c3e61e311988bffe62030d9884c4a6243149898c5062d31398a8c5863131598b8c5e63031a18c8c6a63331c18d8c6e63931d98e8c8063f31e1908c8864831e939c491fff27518f8c86641322991cc9264a3231934c9864b32b1938c9e6503289948cb065532b994ccb265432dfffccb465c2731978cc065d331198ccc865f3331984cca66a334199ccd866d33799b8cd267033599c4ce667433b19dcce467533d19e4cf867d2758927ffe67b33f99e0d0667e3401a08d026843461a14d0c6883439a24d1468b3499a34d1c68f3489a54d20692fff9a58d2869834b9a68d3869b34c9a80d3e69d34f1a84d486a33511a94d4c6a83549a9cd546ab3561abcd606ad3589ab8d666b435a9ac8d6c4fc12c7ffcd706b735d9ae4d746bc35e9af8d7e6c23619b00d826c53641b18d886c73649b2cd986ca3669b3cda06cefff9b48da86d13699b60dae6d936a9b6cdac6da36e1b74dc26de36f9b80dc46e73721b8cdca6e83731bb8dd26ec3769ba8de26ef3791bcc9da24c375fffcde06f437d1bd4dec6f937e9becdee6ff3801be0e046fe3819c10df87073809c18e0a7083861c24e1a70ffff9c28e1c7123859c40e2271338a1c54e2c71b38b9c68e3a71838c9c70e3e71e3911c80e427233921c98e4e7283949c94e5472b39913a449672cfff9cb4e5c7303989cbce6673439a9cd8e6e73839d1cf8e7273c39d9cf4e8074439f9d04e847433a29d1fffe74a3a31d24ea07523a71d44e907533a59d50eaa7573ac1d64eac75a3ad9d84ebc7623b19d70ec075d3b29daced876a3b69dbcedc7702760940ee3fff3ba9dccee87773be9de4ef077a3b91dd8ef677c3bf9e00efc7893c21e18fdc7853f69e28f0e7ec3f79fc0fe27f53f97ffcfe87f63f99fe4fee7f83fe9fe8ff67fc4009ffcffc8034002011004805403a025014808406201901e80b4072034ec84c010e2043ffe811409206102681440aa05902e81a40ca07103a82140da079044823410207d04c824412a0a504e828fffa0ad05a82c41720c105482f419a0d106283541ba0c906c83a41da0e107a83941f20f108484141fa101088845423211d09084b4271e309e024efffa129086850426213d09284d428a1510a485642aa15d0b285342da1690b885842fa1750bc86243021990c3fff432218d0ca869435a19d0d086a43621c50dc86f43821b50e887243aa1dd0f087343b21ed0fe87d43f21e50f487c440a2011048833c413bc4a5fff442221510e888443222911288c445a23511c88f4482251126892448a26112a89644ba26513489b44e7ffd13a8a344fa2791428a5453228114e8aa45122911528ad45622a115c8b0457a2ad1628b245a22cd16a8b645ba2e11728bc45f230117a78b277092bffe8ba46122fd1768c1461a31118c8c5464231d1948cb468232519c8d4468a3311aa8cd467a34d1a48d746b2363ffe8d946d23751c08dc46f23851b68e246fa38d1c88e547323a11d68e7474a3a91da8f047623b91e48ef47a23cd1e28f547ba3d8f1a4fd12cfffd1f48f847ea3ed1f88f947f240120290247fa40d208905483241d21090b486a42521490c487243d222910fffa449228916489a45523091a48ba46523691e491a47124491d490248523e926492a4a1252924495a49d25a92a497a4c526092c4971e389e225649924d3ffe936499a4d527493b49ba4e527093d4a1a4f128293f4a124f928a9404a2251d2909464a525352929504a7fffd29694c4a725452a49544ab25552a69574aca5612b495b4ae25752bc9644afa5812c69614b3a5892ca9664b425a52d496b3c813d84a696dfffa5b92e296f4b925b12e69744bba5c12f09764bfa5e92ea9804bca5f12f697d4bf26113029864c2a61d307fff4c4262d3149894c1263531c98c4c7a6413249914cba64d3289954cca65933099a4cda67133e99d4cf26813429a34d1269134a792279095fffe9a84d326a534e9ab4d726b13549ad4d8a6c13649b34da26d936a9b84dda6bd3729b74e0a6e93809bd4df26f1387fff4dfa7093889c84e3a71538c9cb4e6272939a9c94e7274139e9d34e8a7493aa9d44eba7593b09da4eca7753bc9dc4eda780f1e4f4128a7853bffff4f2278d3c49e64f427953ce9eb4f4a7a93e09f84f6a7b13ea9f44fba7d93f89fe4ffa7e93f29fbfffa7f5400a02501a815410a065022805426a11507283d420a1450aa84942ca185482875432a9150f285d526a9254a2a5552ca9750d1e509f425afffa7c9530a994f7a7b953aa9c54daa81534a9f54f2a8d542aae5522a89552aa6552aaa1556aac556aac5444a1c558286d554aaffffaad156cab2559aadd56aab955daae9570abc55eaaf957eac0563ab09586ac55632b11590acc5652b2559c9f13a612a440aacb566ab455a0ad3fffab495a8acf56b2b555aead856fab695b2ade56e2b755c8ae25702b8d5caae6570fffd5d2ae8573aba95daaee577abad5e0aec578abc95e6af957a2bd95f0af757d2bf1600b0157eabf95feb0257dac1160ab03584ac1d45079127f896d4427935837ffd446b085852c3161ab11585ac39620b135892c61628b1558cac69636b1758e2c8d63cb16fffa87cf2aa2958eac81644b2458fac95642b265942c9d656b2c5952cb565cb30597acc9666b3459bace5662b3b59b2ce166ab3c59d28a8f3250212f7fffffeb4659eacfd680b3e5a0ad0968ab445a4ad21698b475a52d2d69ab4e5a7ad416a4b515a9ad516aab565abad63ffffff5ad2d656b6b5c5af2d7d6c2b605b22d896ccb675b1ad956d0b695b62da96dab6f5b72dc96d6b705b8ade16e6b745129e049be23bfff9e596f4b755bb2e016f6b7d5bcadf9702b825c1ae1170ab7c5c32dfd714b885c3ae2571ab8c5c72e2fffeb8f5c82e4cf06b925caae61728b975cb2e65734b9b5cf2e71742b9d5cfae89740ba45d1ae95750ba75d32ea575abae5d52eb175ea2b3cd93ec4bbfff5d82ec5440bb35d92ed976ebb45dc2ed5772bba5ddaef5778bc05e12ef9786bbf5e22f19792bc15e5fffd464bca5e3af2179cbd25e62f3d79abd05e9af457acbd45eaaf5d7b0bda5ee2f657b6be35eeaf797cebe05f0af957c8be25f42f9945c79e27f097145abea5f5fffd7d2bec5f6afc57debf05f92fb97e6bf55fa2fd97eebfa5fc2fed7fcbfd5ffb0057f8c02fffa8c180ac036033025814c006023035816c076093021818c0e607b055820c1160b305d828c1960e3069836c1860f307d83ac2161128b0f345001307ffd84ac20517b08d84ec26614b091850c2a615b0b185cc30617b0d1866c3161ab0e1864c3761b30e5875fff51a30f5878c3e62230fd876c41622b101884c43624312588cc4a627312d8a4c4d627b1318a0c5162b31518a6c5762c31658aac5b5189e7ca0625ffffb169466c5c62eb1918bcc5f633b1818ccc68632b1a98d6c6963631b58dcc6f63831c98e2c7463bb1cd8f0c7cfffa8d58f4c7663cb1f58fcc7f640b201908c82641b21990ec85644b221918c8d645322d91ec8e649b241934c9164c326593aa373d194044c6c9c3d0b2799367a4fffb28593eca069a3289946d3569d34dda6cd386a034f5a7cd3b69cb509a7ed436a0fffcf40d3c3cc3511a8ed486a2b525a96d4a6a7b541a8cd516a7354daacd526aa3555aaed596ac3569abcd5f6adb571abad626b1b2994727a52820989ac1fff6b0b591ad0d656b4b5c1ad6d6c6b7b5a9adcd6d6b8b5d5ae8d726b9b5d9af0d7a6bbb5e5af6d7efffb5f1afad836bfb609b08d856c3361db14d886c4b635b18d8e6c8b651b1ed8b6c8364db2ed926cab659b32da06ce3661b3ad9e6592908f445081327ffd968cb56cfb68db42da26d23695b4cda76d436a5b56daa6d7b6c1b62db36d6b6d9b58db26dbb6e1b73fff65cb6edb74dbe6dfb249b5cdbd6de3701b86dc46e2b705b84dcb6e3371db92dc86e63729ba0dd46ebb735ba2dd26e9b755baccb351b1e9ca0a2616ed3761bb8ddd6ecb779bb6ddf6f07ffdbc4de36f2b79dbc2de46f53799bdedeb6f637b9be0ded6f937cdbe3fff6fc37d1becdf56fbb7e5bfcdfa6fdb7f1bfedfd7003805c0ae04703b819c10e0b7083825c14e0d706383dc22e13707385196ca3e3d314184cacb8fffb849c2ce1870cb855c34e1770fb885c36e1e712b889c40e2371238a1c54e26713b8adc52e2c71a7ffdc62e2f71832ddc5ae3371738d5c64e3a71c38e5c7ae3b71f3901c82e3f721b8f1c88e42722b91dc90e49725b919c98e4a72732e948e7a82838999471fff729b951478e4d72ab93dca4e5672cb969caee5872db979cbee5c72eb981cc4e61731b991ccae66fffa915486e6773439b9cd2e6c737b9c9ce2e6d73839d1ce6e7773cb9d9cf6e7a73c39d5cfce7d73e3a09cfee80741ba1dd02e8665da920f525091383a21d13fff745ba31d1ce8d7453a45d1ee907493a59d26e9474aba65d46e9774d3a61d3ae9b74e3a85d49fff753ba81d50ea2752baa5d4ceae755baa9d58eb1757bac1d64ead759bad1d6eeb575b3ae9d78ebb75ebafdd7cec37603b09d88cbc5251eaca14268760fffdd8aec6765bb1dd90ec97653b35d98ece768bb3dda8ed57683b59db8ed776d3b61db2edb7703b87ffeedf76f3b89dbaee7771bb91dcaee67753ba5dd6eef7783ba1ddcef17793bd1decef577c3bcddf6ef977d3bdddfaf0377e3bfd97ca443d5142c4cef00782bc21dfdfff7853c05e1af0b784bc41e24f0c7873c45e2cf0f789bc5de36f1578f3c51e30f28791fffde44f2478cbc95e4cfdd7edbf61e4efda7ee3f79fb2fe27efbf85fc8fe07f1bf95fccfec7f4bf9dfd0feb7f53fb5fdefee794b2fd4967ad28609a9fe4f2efffbfe1fe0ff57fa3fcde54ff67febfe5feeffa7ff4001ff70017fe400e008fff801402600f005fffbcb1ead006804403601900a807404602700f808404a02901780ac06603101680dc07604701a80e408204901e810c07e04cf2b6612930f6050e13a7ffe04f02265ec0a205302a816c0b205702e818c0c206702f81940da07303481ac0de07503881ec10a078ca581f7ffe08304382040ee08f044824412a08b049825c13208d04e826c13e0a905082ac1460a505382ec15e0ad05b82c4169e5ecc05231eb0a1a269fffc17e0b90603d7c189e62f1a82f41860c7065832419a0cf06883541a60d706e83641b60df07283a41c3ffe7ae838bd5e0eaf1c83b41de0f107a83cc1f20f707d83f42020ff0828424206107085843422211308a845c23210f08f8473cd5986a4f3d8943c4d7fff7ad3d62121091849425612909384bc26e13109684f427613509c84cc27e1410a2851c29a1490a1852fffe1510aa7acc2a6156f3285642b615d0b1857c2c21650b385ac2de1690b685e42ea1730bf85dc2e217d0bd861430e1810c57adb3054927b328a89c7ffea4d7ae4319ebb0c4863c3221950c9866c33e1970cc86743461a10d3869435e1ab0d886a435a1b30dcfffa939ec70dd86d3d821bd0df871c3821c30e2873c3921cb0e8875439a1d30eb87643b61dd0f287843ce1df0f187b43e21f2f5e6632944f6451413933321fb0f487d3d8a1f90f7fffc4161f70fe88243fe201101881441a207108884c42a20f10b887443221bfff667c441ec9112889c44623111988a445623511688bc47a23711c88fc476243122890448e251124893449624f12c895c4b5ebecc45299ee4a2c276fffbdc625512e897bdc226513689844c626713789a44d627113989e44ea27713d8a044fe28313e8a2450bfff1457ba4519ec31478a4452629514b8a6453629d1528a8454e29f1548abc5462ad1558ad45622b91598adc57e2c51608af3dc999aa553dd945c4e7168fffc58e2c24f58b345922cb16a8b4c5ae2db1678b745be2d91708b9c5ca2e31788bcc5d22f71758bd7ffe2f917f27bc6022fd1838bb46063051848c2c61a30f17d8c7462231318a8c9c63e31918b8c846363291928cac65a4f91977b433394ac7ba28c09d4a35fff669c66633719a8ce467633d1988cfc6823451a38d2c6923431b18d346a635f1ae8d3c6b63671b2fff946636f1ac66446e23611b58dd46e63692808db46fa4fd27d93fca22503282941ca1e51328a9424a1650d28c9474a3e376f736682940f7c51d13cfffd9a4a528de334651b1bf8e0ca465272909494a2e52d29894cca5e53929a94eca7a5412a394dca7e5431bdfffb3594752a5656470238f2a29534a9254f2aa954caa25572ac956cac25632b39594ad256b2bc95b4ade5732b895d4709eeacd552f1ee0a382787bbfffdef31c68e1cafe57b1c895dcafa5832c59604b0a5892c6963cb2e5992c39654b3659d2d19694b3ded31cafffc7365a12d3796c7125ab2d496b4b625b52d796ecb725b32db96f4b7e5c12e4970cb9a5cb2e9976cb9e5d52f08e5bdd99a8a543db14484ddfff8e61ef63931cf9764bba5d12f1977cbd65d72f297b4bce5e92f797c4be65fd2fb97fcbea601301982fffe39d1d08ea4c0a60674d9834c1e609308985cc3261330a986cc3e61d3109894c4662731498c4c5663531998dcc766431e27b2b3994b87c02970a299aeca4fffb2a1954cd966d331d8eacd8662b3719b6ce866eb3a99cece9676b3b19e0cf167733ad9ded02fffb3cd9e4ce1664b2a5928c7b630b11d85ac135fcaf7d78abab5c8addd6bab43594ac3d5eaadb560aa9e64131c98f4c7e3c8f8a67b297cfa4531146fffd4aecf89914782647324993cca264b3299934cb665932a9974cae66732f99bccca66933699acce667133a5307ffd9bd33d99fc7466773409a24d0668533c99f4d0e68f3459a34d3a69134f9a4cd4a6993519a6cd566a13539ab4785ef0cf552c1ed0a2026c67cc79bfff3578f44d526b135b9accd766b535c9afcd7a6c33609b14d8e6cd3689b4cd9e6d536c9b74db63c6cf4fffc7966e736b9b7cdc26e93719b94dd66ed3789bccdde6f737a9c04df270338a9bece0a7093859c34e227073878fdbe319f4a593da94444daa61fffce24f7938d9c7ce5271738c9c74e4a7213939cbce6a72b3a09c8ce5a73739f9cf4e8673b3a4be27ffcf8339c9d1297674d3a39d2ceaa7513a99d5ce9e7593ad9d74ebe7713b09db5f227697c59d8df7af937c6befced67751e97c5b3dd4c47c228f09ebffed058f3c7ae76f3bd9dccef27773c19e04efa77f3c29e24f0e78b3c79e34f2a7913ce9e5cf467937cafffcf4a7ab1fd665cf423a53cf9ea4f5a7bb3d39ebcf627b73d99ef4f7e7b53e19ee5f32fad3e5bf05f3af8f7f89f04f8a3fef7b67da990fa652f145fffe3ab1d68ed474e3d91d98ec475e4011fa90347f23d52019014812411207901c7fa40b20990b4852417215fffc82a43520c8f6c76e38b1a88c8c5de2bb143894c43e1eb0db860c29e11b07382cc0fe04b00b7f8df36fc33e39f248b9f1acfd5329f14a4227d631fffd94f1ab655c6aa7d13e99f54fca7d73ec9f7cfc27db3ee9f8cfce7e93f8bf1df92fc57e5c09dfe5a03217917b3827ebfffa02cfd98c53fa9fbcfe67f73fc9ff500af97403a03d012ffb40abfe5feefd17cfbf3e0b68114068f73c7595aa093b3130843ccfcfffbe4281940ba04d03efcd40da08503a823418a095fa6fe17fabff6003003812c0ae0bafff814c17d05bffecfea09d071f1d41da12507a853425bf5df4700541fc01e05b02f819c0c60b306181bc02dfb2fa581ac1950828452187c8b4114cc7c328f89efffef8f7ca508e433426a10d0aa851436a15d09ea41439a1bd486875523a915492a4d527a92d4a2a5752afffbde9f3321ba16d0c282f43ba20d0f2a5352ca9d54b6a7752ea9f54fea6153caa15502a7b541aa1d4c7067846aa5d0e243af92684299cfb05341487ffd9c721ca1ed0faa8b556aa35512a91547aa55552aaf55baacd56b03b555c1ae0c708f848c24e12b0f54436805573fff440aaf4776ab155faaed58aac3560ab75596adf87cc4a5592ae1851c1a607b0097eabe8601b0fb571a1fc879eface55209e749f2255fffc8827fb419a21511282b414a22d0b288d449a25d11e895451a2451428a5453a2a51328ab457a2c515a443fffa2dd1728b345da2fd16a89b42fa0dcffe7cf3cd9d9ce666ff3659a5ccc662f2fd971cb2655f295c126202ae545e918be95a12a6a3e314884fca76fffd1ba8c921fa3651ae8db573aba55daaeb579abc60deaf557bc2755df0cd84bc32618f0c5861c307ffe460a5aa3055f290b462a37d622aff58aa38562eafd58cac4e1ef12d881ad2e13706d81cc045fbafa981fc32d6468c32347d234294ee7d929a8a47ffed1a7b3483a862f02907d63ab1f46aac6d642b25596accd64eb2b594c11602b09f852c2661434d3869fffb419e092227b647c28e35a2a39d662b4f5a3ad4569ab497d3ad556a70737edc2ae0eb043807c33e1af077868ad651d2466f93685a9e0fa85301467ffda07236a3ad1ca90d477a4256aeb5b489ad856bab655afad9d6f2b7d5c0ae156feb875c1ae256f6b8ad1bfffc8d685d479a43d1e2915488ae3571eb955c8ae65726bb15cdaee575ab975b1acbd5f6ac7549a97e14f15d5d7a5048f1f4cd075319efca36277fffd239e6948baedd766bb583eaeee0f30e1854c3660e30db86ac37e1bb0fd87fc4be2571378b0c57e2c693ffffa4f577abc6f37aefdfc6faf5e0c05e08307f856c39620b165898c4461cf0b1840c12e032fe57d8c41e2cebc34a59193ea1a1ca693e3948c4fffff7d4bcc2451238a1948de8675e5af2579abcf5f0af157cabe35f3afa57d6bed5f8afbd7e6bf560bb067ffde66f96912c83647560aa53528ac2160eb06d83ec23613b14d856bf75eaae856dab39582ab4553aa69899c5ad84a86b2497cab4714f27d52990a3a427fff9085232c2f616a50d7f2949624b146166c4b62ac425f5710b88ac43623313589cc51628313f8b691ed18e947614fffd2363b95fdb0c589ac4f62cb15d8cac5f62ec5a596311d874c2de10704f80dbf9df6713d89db1f529e424f676652898f044de11d7ffe49561ba54d2aac63642b39590ec61641c51e02711f8b9c46e2df1918bbc5c63371998cbc6563274d54a8fffd902bff4abb1fc77ac8b65db2cd91acb9674b2d638efdf8bcc50e21f0e3857c1ee08f1538bad366a0f19f675a5cc931f58d125371f28a4c282fffc8ee95b65fc60616b1498a5c44e29b17b8bec7362ff19d8fcc72e3431c98c1c71639f1ff901c7f64c3fff4ac91cd9df1858a7c69e3a32698fdc98e4cb22d900c7563471878aac45e1db0b9842c13603afe97dad4166cacc14bc925be5da3ea7a3eb14cc51ffffaff58654494b0b24597ad4d678b60e2a32078e9c76e40b209905c99e52b29794ed346537509a9dd437ffec0164bb32289ec5b47ab24e3571a58ebb4659cf20d8efc83e45f299935ca7e597367a9ed4e6a234ddab8cccd9da95d2487be34754fa7db29b8a4e8cdfff7d53ec6423604926d2bec03634b19d96ecf367eb1c59ead1d68db47d9f2d27690b3eda52d4f6a879b7ffe4c4f7e91252e2d534bdb255a56d23698b3dd98ac89635b0d580ebd35cfadad66eb03567aa6d4cf545964b5552ea49cfa7688a9acf92525140fffe8ecc95a3e5a4ad2d647b55d1eed856c0c145b0f1898d8c6e63531af8dad5b636f56f8d6d696b475a1fffa5952eec6f6ada48325ad59680b265b1326d6c9ca865ff2d591cd5d655f2fd9b8d0d6afb549a8ad386b63331716a694991ed4d2253e1f68a6c292fffd2fa96b4b47bfd306c9d64db27d302ca3890c9c64df1bb952caa6bcb2ad99eca8ebbb2abaecd75ebaa8fbfffa6a3e0296748fa5fdabed61661b63e4eb231953cb3679b399b39cc0666b39bad5d5dea8350fa6dd77e6d2e554d3927beada1ea6f3e5949c507fff7c0c8fa4cf240a615a1680367fc8de427235923c8f648724191fd936477649b23d916467641b1fd8f7ffdf05250911e4223df4d5b62e3b3245958a49db1b2cf9ced0de73f671981ccdebb75a7ab9d4fea174d7b21cdadb8a9af2657d734854fc7dc29c0a53ffef6b931c8aad2ed1eb4cdabad6547fb6663bb1e9875c7963c71e18dec79eaf35adad4d9d6cef67bb52fffb44df3122db88c7ce9d972db4e598f2bb939cb466db3cf982cc26cf365199cd7a6b6b581aa1d4669cb6aba1eb6d52464d0fad69229ecfae53914ad13ffff492a33d1968fd4b1a61d2569294c7a6253169954d8a77536e9db4d6a6e53c6a154efa84541ea0dfffa79536a98d4b6a4d520a8d144ea1a506a8013e69e64eca73137e9b24d2a66131697e4b8a5912ae94a6d4f43b6c8a8649a9f5ed205401f74a742963ef7ffd47b6db9135206ccd4c9c7b642b27993bc9ee4fb281b0eca0ec3327faf0d84ec2360fb06d82ec13fff251a6ca8ff21675fa79db7724b983cb4dc3b2859b7ce8e7af6afb3fd92e6775e3ad7d5eea8f513a6fd85687ee1f5119333e71a4aa7f3ef94ec52ffffa6ec8fe9bd4e1b4dda7e9c16b7b5b5ad6d356b1b655b2ed9d6b3b66db7adbf6f9b705bdedb96f5b7a7ffe9e1245a66538ae59713a34db86d9f6b8b4f5a06ccb650b1b5872c055e8ae756d2b35580ab35532a65b54cf45bdaa1326b7d9348d5047e229f0a6a4daa81a86fffed05269b425a1ad0790ec8664372258f5c87ed03221b5ad85edcb6e3b56db7ed636dbb6cfffc94a4834f5b7c281eccf710b72e61b2b39a0cb667533dd9badaded0764fb0dd79eb6757faa5d45e9c76dda1cb94543a4d8fb3693aa18fca54114efffea17652a6fe3dedcf6a0b71d38f223926c93e4a3255929d536dd371db73dae6e2f715b76dc46e1f70dfffa7a5396df56d1a4bdc52e53944cb8669337d98ad1067a76f1b5ed9f6cab621af6d6e6b0b551a8ed3a6e373a56e4a8849b9edad265419f80a782988f97ffe92d6d0c9247d2dd5943b4ee5af2b595fcb6ed132dfb42dbaee3f6b3b8cdd2ee27747ba2dd0ee82cd525692153dedcdfffb8964af2e3987cdde6873d5a22dc86dc36bbb43d94ec3f5ebadbd60ea9f51ba73dd26742e574988fabce195ca0c3b4131044150ffffdba31f1945cae65832dd975cb9e5d32e5976cf966273119efd11e6173d9a53d2969474a1a4fd277ffe9f5a24b9867c33ab9bccd1662f2ef961ca3e4b72278f9c6ce317157891c3be177087829c07dfd6fb7ba6d2c5beea2526f7c3b4a15087e129e8a67fff4e7a74dad248795eb5cd39328d95bcbc65e733fb92dc8ef7b7bbbdcdd56f6b7b3bd8debef5b7abbd4a8a494ffff4fbcbd5266d756fecdce9573db9d3cd2ee9f72bb77db0ed1f65bb13d7ceb7f58baabd48e9df7bfa21b8bd3a248ef9a67fa96cf6e513137d2dda1bfff92cc956c3d61db695b4edd96e9b775bf6df96ffba65d2ee95704ba45d1ee8d745ba25d0ee84d29fffc9c2457515b97dc56e016edb6bdaf6d47689b35d956c77621b03d7b6ba75b9acfd616ad7551a9bef6f44d749a7b4951f60d0c5341f10a4027cfffdcba99b731c96539b2f798db75e63b6f79a3cd3eeb3751bc4de1ef0b783bc0ddfeefb77bbbcdddeeeacdffffa755322e31732cc6670334da5cceb6f83451baedca6deb6c1b46d966c4b5f1aded626aab521a76de467d2e9f4fc92c3ed1a20a6c3e414905014ebfffdbc6489271b365c06da9669b345e16e6771abc15e06f0177fbbf5df6ef977bbbd5de6ef1777bbb7ffe9f3246914dd36e6b719b815bbedab6bbb50da1ecdb653b1cd87ec0b5ebae8d6deb3b583ab4d53ea6bba9d2b5e0ea272727ceb4b15107e42a00a73fff1f85055cda9399d7b9be7633539dadd7eff33b3bc6dd5efe3793bf6dfaef177c7bf2df8efc37dfbee542c96ee9d4f8d12fffee399bdcc8e9673e3be1de3eeb7727b79dafed17657b11d7beb77587aa9d47e9d77f39dbb9a526e3eef1f657a82cece4c310fd3f7fff70b6955c8ee11707b8ddc16ea5703b9d5d56e3b79bbcd5d46f31797ba85e56f29793bc95e46f21fffa7fde119c5753b9f5c7ee0d6f0b6b5af2d45688b375952c75620b0357b2ba55b8acf5612ad5550a9b6fd34a9796a8b49d5f08d2d5449fa8a8c2a2fffdd5b351788cc9be7b35b9f3bc3e7db7f7c30e17efcf85bc2ce15f0ab853c28e13f09b84bc24e11f08af0dfff7cfdd5344f73dc6fe6ff32ba5bdff6f8b795bb0dcb6df36c5b48d976c535f5ae0d636ab3525a78e18e7e6f3b50192ebedda2aa713e694a450bfffb8f5c82901994cc95c8732198fe0c6fdf82dc15dfd704f825c11e08703f81dc0de06702f815c09e045466f1779ebabe8b73bdfffcd5f0d74c3c01df26f37767b99dbfed97697b31d8bebf75c7ac9d57ea574f7c1bce2dc969071df79cb25d3e674f255881fffecb07a9bd49ea2f507a7bd39e9af4c7a5bd29e92f487a3bd19e8af447a1bd09e82f4079fbcf9e7af3c6993ed9f44f857b77ffde74f207833bb1da4eb874f3a11cd4e5071b3871c04de86e736d1b34d806b335338299e0b9c52763f2f54658a834ed24c5110e8a6f13a31b9267effffbe7d155ce785dc65e32718f8c5c61e30717f8bdc5de2e716f8b5c59e2c715f8ad722fffde2b3559f8b9e695f389c34e0bf0037cdbccdd96e636fdb64da56cc362dafcd716b2355da94d3d71a3459799a7f4969f6ad145381f30a50284b84dd66f1bfffd17e8bb9a3c1ad15f0cb99bccce65f32b993cc8e63f31b98bcc4e61f30b983cc0e5ff2fbfff70abc65d634619e1e35e71f86fc1de01efa779fbb5dcdee076cfb4dd99ec675ffae5d65eac752fa7de67696af3951a93a3e19a5ca8a3f3150853d51893b7fff35dc9fd2ef1a79399dde336ff7931c97e4b7257929c93e497247921c8fe477237919c8be457ffe4afcd2a8067d73b9c6ace0f0db839c02df46f3b769b9adc06d9b699b32d8c6bfb5c9acad586a5b4f9c99d2f5e7ea3b2797d0b4c551a7e92a28a8699dfffcd6670b8a3c50e27f13b387c4ce25f12b893c48e23f11b88bc44e21f10b883c40e1ff0fb87bc3cd317fff9ab4cfe4d678b8db9afe1cf07f80bbebde8eedf73bb83db4ed3f66bb1bd80eb9f59bab3d4ce9ff8a79c8bd0540a4b8fb868b29c8f9c52a143678d51dc878fb7217909c83e417fff901c7fe3f71f78f9c7be3d71e78f1c77e3b71d78e9c73e3971c78e1fff536f33f3efc9b8f8f19f89bc33e0cefff7cbbcbdd8ee5f6fbb63da4ecbf62bafbd70eb1f55ba93d3cf2074bf7a1a8bc9cdf36d2b5439f8ca7e29bfffde8f3939fcd24e71b48fa46d22e913487a42d20e90347fa3ed1ee8f3477a3ad1ce8e346fa36d1ae8d34cbfffd19dcff3fb9e5ce5e6c732f97dcb1e52725f915c7de38718f8adc49e1e70bf845c15e046fef7dde50e92ef4f50392fbeeda2ea733e794ac50ffff7eb3f55f40fb97e93f45fa0fcf7e73f35f98fcb7e53f25f90fc77e33f15f88fc37e13f05f80fbf7df7ffdf74fa37c4bdbdeaaf3b790bc1dddaed375cba7dd0ae6b728b8ddc3ae036f4b73db6ad9b6c0b59da9bcd3d31de96a372777e9b4bd5167e72a18a7e9a3fffbb9ddcaee3770b9dddbaedb76cbb5ddaaed3768bb3dd9aecb764bb1dd8aec3760bafdd7aebb75ca8f5e92f1dfffbad5d02e4d70cb795b62d7d6a4b4559c2cad63cb115822bdd5d4add5682b0d56caa954e393b9dfbb7d32e44ef8366fa8ecf2e4f3127ffff3f5cbbd2572e793dcb7e5b72d7969cb3e5972c7961cafe5772b7959cabe5572a7951ca7e537297949a60ffff3433ffca3e44f1bf8abc3be10f01f7dbbd3ddcee7f70bb6bda8ecdf63bb03d74eb3f56ba9bd40f2f749b7a2a82c985f7ad1953a9f44a5a289e6bffff9df25ee76f3b39d7ceae74f3a39cfce6e72f3939c7ce2e70f3839bfcdee6ef3739b7cdae6cf3624f5fffe6b72e3945c88e377153875c20e036fb37a5bb8dcf6e136d5b50d9b6c73605ae8d676ad3535a80e786922f515049303ef1a30a743e814b0511a19fffe85f42da15d0a684f425a11d08683f41da0dd06682f415a09d04681f40da05d02680f405a01d00699b499a32fffe7fb3c99cacd8665b2f9962ca464bb2298fac70631b159892c3c617b08982ac085fdafb9cbcd0c5dd29a122c7c4339148079c27c09539e3d0ae84ffffa0fd06e82f413a07d02e80f4039ffcfee7ef3f39f7cfae7cf3e39efcf6e7af3d39e7cf2ffff3bb9a9cbae50721b8d9c52e1c707b809beade86edb739b82db46d3b669b1ad806b9b599ab2d4c69fba11a64bd354724f0fd46982a30fd05441507ffef857c1be05efef7d7bdbde5eeef757b9bdc5edef6d7b5bda5ecef657b1bd85ebef5d7adbd65eaef55fffbd4de3eeeb75bba0dc9ee1b6f3b6cdafed4b68bb38d95ec7b623b04d7bebab5bbad0d61eadb553a9cf42f4cf7c3a8fc9edfaed335479faca8e2a3
open Friedland.Binary.PivotSteps
def mask := geometric 7436 7686
def z0 : State := (blocks 7436 (row 11 26 26 P) 10 7686 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7436 mask 24 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7436 mask 24 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7436 mask 24 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7436 mask 24 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7436 mask 24 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7436 mask 24 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7436 mask 24 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7436 mask 24 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7436 mask 24 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7436 mask 24 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7436 mask 24 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7436 mask 24 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7436 mask 24 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7436 mask 24 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7436 mask 24 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7436 mask 24 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7436 mask 24 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7436 mask 24 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7436 mask 24 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7436 mask 24 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7436 mask 24 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7436 mask 24 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7436 mask 25 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7436 mask 25 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7436 mask 25 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7436 mask 25 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7436 mask 25 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7436 mask 25 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7436 mask 25 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7436 mask 25 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7436 mask 25 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7436 mask 25 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7436 mask 25 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7436 mask 25 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7436 mask 25 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7436 mask 25 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7436 mask 25 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7436 mask 25 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7436 mask 25 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7436 mask 25 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7436 mask 25 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7436 mask 25 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7436 mask 25 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7436 mask 25 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7436 mask 26 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7436 mask 26 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7436 mask 26 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7436 mask 26 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7436 mask 26 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7436 mask 26 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7436 mask 26 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7436 mask 26 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7436 mask 26 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7436 mask 26 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7436 mask 26 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7436 mask 26 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7436 mask 26 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7436 mask 26 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7436 mask 26 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7436 mask 26 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7436 mask 26 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7436 mask 26 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7436 mask 26 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7436 mask 26 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7436 mask 27 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7436 mask 27 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7436 mask 27 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7436 mask 27 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7436 mask 27 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7436 mask 27 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7436 mask 27 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7436 mask 27 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7436 mask 27 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7436 mask 27 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7436 mask 27 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7436 mask 27 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7436 mask 27 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7436 mask 27 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7436 mask 27 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7436 mask 27 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7436 mask 27 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7436 mask 27 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7436 mask 28 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7436 mask 28 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7436 mask 28 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7436 mask 28 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7436 mask 28 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7436 mask 28 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7436 mask 28 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7436 mask 28 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7436 mask 28 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7436 mask 28 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7436 mask 28 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7436 mask 28 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7436 mask 28 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7436 mask 28 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7436 mask 28 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7436 mask 28 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7436 mask 28 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7436 mask 28 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7436 mask 29 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7436 mask 29 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7436 mask 29 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7436 mask 29 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7436 mask 29 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7436 mask 29 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7436 mask 29 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7436 mask 29 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7436 mask 29 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7436 mask 29 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7436 mask 29 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7436 mask 29 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7436 mask 29 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7436 mask 29 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7436 mask 30 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7436 mask 30 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7436 mask 30 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7436 mask 30 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7436 mask 30 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7436 mask 30 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7436 mask 30 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7436 mask 30 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7436 mask 30 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7436 mask 30 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7436 mask 30 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7436 mask 30 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7436 mask 30 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7436 mask 30 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7436 mask 31 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7436 mask 31 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7436 mask 31 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7436 mask 31 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7436 mask 31 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7436 mask 31 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7436 mask 31 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7436 mask 31 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7436 mask 31 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7436 mask 31 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7436 mask 31 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7436 mask 31 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7436 mask 32 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7436 mask 32 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7436 mask 32 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7436 mask 32 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7436 mask 32 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7436 mask 32 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7436 mask 32 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7436 mask 32 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7436 mask 32 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7436 mask 32 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7436 mask 33 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7436 mask 33 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7436 mask 33 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7436 mask 33 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7436 mask 33 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7436 mask 33 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7436 mask 33 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7436 mask 33 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7436 mask 33 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7436 mask 33 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7436 mask 34 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7436 mask 34 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7436 mask 34 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7436 mask 34 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7436 mask 34 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7436 mask 34 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7436 mask 34 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7436 mask 34 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7436 mask 34 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7436 mask 34 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7436 mask 35 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7436 mask 35 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7436 mask 35 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7436 mask 35 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7436 mask 35 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7436 mask 35 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7436 mask 35 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7436 mask 35 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7436 mask 36 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7436 mask 36 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7436 mask 36 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7436 mask 36 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7436 mask 36 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7436 mask 36 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7436 mask 36 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7436 mask 36 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7436 mask 37 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7436 mask 37 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7436 mask 37 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7436 mask 37 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7436 mask 37 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7436 mask 37 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7436 mask 37 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7436 mask 37 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7436 mask 38 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7436 mask 38 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7436 mask 38 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7436 mask 38 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7436 mask 38 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7436 mask 38 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7436 mask 39 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7436 mask 39 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7436 mask 39 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7436 mask 39 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7436 mask 39 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7436 mask 39 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7436 mask 40 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7436 mask 40 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7436 mask 40 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7436 mask 40 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7436 mask 40 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7436 mask 40 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7436 mask 41 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7436 mask 41 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7436 mask 41 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7436 mask 41 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7436 mask 41 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7436 mask 41 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7436 mask 42 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7436 mask 42 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7436 mask 42 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7436 mask 42 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7436 mask 43 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7436 mask 43 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7436 mask 43 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7436 mask 43 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7436 mask 44 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7436 mask 44 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7436 mask 44 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7436 mask 44 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7436 mask 45 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7436 mask 45 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7436 mask 45 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7436 mask 45 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7436 mask 46 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7436 mask 46 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7436 mask 46 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7436 mask 46 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7436 mask 47 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7436 mask 47 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7436 mask 47 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7436 mask 47 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7436 mask 48 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7436 mask 48 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7436 mask 48 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7436 mask 48 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7436 mask 49 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7436 mask 49 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7436 mask 50 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7436 mask 50 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7436 mask 50 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7436 mask 50 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7436 mask 51 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7436 mask 51 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7436 mask 52 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7436 mask 52 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7436 mask 53 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7436 mask 53 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7436 mask 53 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7436 mask 53 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7436 mask 54 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7436 mask 54 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7436 mask 55 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7436 mask 55 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7436 mask 56 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7436 mask 56 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7436 mask 57 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7436 mask 57 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7436 mask 58 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7436 mask 58 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7436 mask 59 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7436 mask 59 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7436 mask 60 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7436 mask 60 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7436 mask 61 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7436 mask 61 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7436 mask 63 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7436 mask 63 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7436 mask 64 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7436 mask 64 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7436 mask 66 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7436 mask 66 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7436 mask 67 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7436 mask 67 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7436 mask 69 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7436 mask 69 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7436 mask 71 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7436 mask 71 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7436 mask 73 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7436 mask 73 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7436 mask 75 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7436 mask 75 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7436 mask 77 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7436 mask 77 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7436 mask 80 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7436 mask 80 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7436 mask 83 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7436 mask 83 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7436 mask 86 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7436 mask 86 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7436 mask 90 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7436 mask 90 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7436 mask 94 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7436 mask 94 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7436 mask 98 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7436 mask 98 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7436 mask 104 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7436 mask 104 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7436 mask 110 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7436 mask 110 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7436 mask 118 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7436 mask 118 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7436 mask 128 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7436 mask 128 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7436 mask 140 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7436 mask 140 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7436 mask 157 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7436 mask 157 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7436 mask 181 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7436 mask 181 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7436 mask 220 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7436 mask 220 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7436 mask 297 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7436 mask 297 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7436 mask 327 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7436 mask 327 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7436 mask 1 z163 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 26 26 122 P 7681 ops=true :=
  PivotSteps.verify_of_pass 11 26 26 122 P 7681 ops (by decide) (by decide)
    (PivotSteps.append 7436 mask 24 7657 z0 z1 step0 (PivotSteps.append 7436 mask 24 7633 z1 z2 step1 (PivotSteps.append 7436 mask 24 7609 z2 z3 step2 (PivotSteps.append 7436 mask 24 7585 z3 z4 step3 (PivotSteps.append 7436 mask 24 7561 z4 z5 step4 (PivotSteps.append 7436 mask 24 7537 z5 z6 step5 (PivotSteps.append 7436 mask 24 7513 z6 z7 step6 (PivotSteps.append 7436 mask 24 7489 z7 z8 step7 (PivotSteps.append 7436 mask 24 7465 z8 z9 step8 (PivotSteps.append 7436 mask 24 7441 z9 z10 step9 (PivotSteps.append 7436 mask 24 7417 z10 z11 step10 (PivotSteps.append 7436 mask 25 7392 z11 z12 step11 (PivotSteps.append 7436 mask 25 7367 z12 z13 step12 (PivotSteps.append 7436 mask 25 7342 z13 z14 step13 (PivotSteps.append 7436 mask 25 7317 z14 z15 step14 (PivotSteps.append 7436 mask 25 7292 z15 z16 step15 (PivotSteps.append 7436 mask 25 7267 z16 z17 step16 (PivotSteps.append 7436 mask 25 7242 z17 z18 step17 (PivotSteps.append 7436 mask 25 7217 z18 z19 step18 (PivotSteps.append 7436 mask 25 7192 z19 z20 step19 (PivotSteps.append 7436 mask 25 7167 z20 z21 step20 (PivotSteps.append 7436 mask 25 7142 z21 z22 step21 (PivotSteps.append 7436 mask 26 7116 z22 z23 step22 (PivotSteps.append 7436 mask 26 7090 z23 z24 step23 (PivotSteps.append 7436 mask 26 7064 z24 z25 step24 (PivotSteps.append 7436 mask 26 7038 z25 z26 step25 (PivotSteps.append 7436 mask 26 7012 z26 z27 step26 (PivotSteps.append 7436 mask 26 6986 z27 z28 step27 (PivotSteps.append 7436 mask 26 6960 z28 z29 step28 (PivotSteps.append 7436 mask 26 6934 z29 z30 step29 (PivotSteps.append 7436 mask 26 6908 z30 z31 step30 (PivotSteps.append 7436 mask 26 6882 z31 z32 step31 (PivotSteps.append 7436 mask 27 6855 z32 z33 step32 (PivotSteps.append 7436 mask 27 6828 z33 z34 step33 (PivotSteps.append 7436 mask 27 6801 z34 z35 step34 (PivotSteps.append 7436 mask 27 6774 z35 z36 step35 (PivotSteps.append 7436 mask 27 6747 z36 z37 step36 (PivotSteps.append 7436 mask 27 6720 z37 z38 step37 (PivotSteps.append 7436 mask 27 6693 z38 z39 step38 (PivotSteps.append 7436 mask 27 6666 z39 z40 step39 (PivotSteps.append 7436 mask 27 6639 z40 z41 step40 (PivotSteps.append 7436 mask 28 6611 z41 z42 step41 (PivotSteps.append 7436 mask 28 6583 z42 z43 step42 (PivotSteps.append 7436 mask 28 6555 z43 z44 step43 (PivotSteps.append 7436 mask 28 6527 z44 z45 step44 (PivotSteps.append 7436 mask 28 6499 z45 z46 step45 (PivotSteps.append 7436 mask 28 6471 z46 z47 step46 (PivotSteps.append 7436 mask 28 6443 z47 z48 step47 (PivotSteps.append 7436 mask 28 6415 z48 z49 step48 (PivotSteps.append 7436 mask 28 6387 z49 z50 step49 (PivotSteps.append 7436 mask 29 6358 z50 z51 step50 (PivotSteps.append 7436 mask 29 6329 z51 z52 step51 (PivotSteps.append 7436 mask 29 6300 z52 z53 step52 (PivotSteps.append 7436 mask 29 6271 z53 z54 step53 (PivotSteps.append 7436 mask 29 6242 z54 z55 step54 (PivotSteps.append 7436 mask 29 6213 z55 z56 step55 (PivotSteps.append 7436 mask 29 6184 z56 z57 step56 (PivotSteps.append 7436 mask 30 6154 z57 z58 step57 (PivotSteps.append 7436 mask 30 6124 z58 z59 step58 (PivotSteps.append 7436 mask 30 6094 z59 z60 step59 (PivotSteps.append 7436 mask 30 6064 z60 z61 step60 (PivotSteps.append 7436 mask 30 6034 z61 z62 step61 (PivotSteps.append 7436 mask 30 6004 z62 z63 step62 (PivotSteps.append 7436 mask 30 5974 z63 z64 step63 (PivotSteps.append 7436 mask 31 5943 z64 z65 step64 (PivotSteps.append 7436 mask 31 5912 z65 z66 step65 (PivotSteps.append 7436 mask 31 5881 z66 z67 step66 (PivotSteps.append 7436 mask 31 5850 z67 z68 step67 (PivotSteps.append 7436 mask 31 5819 z68 z69 step68 (PivotSteps.append 7436 mask 31 5788 z69 z70 step69 (PivotSteps.append 7436 mask 32 5756 z70 z71 step70 (PivotSteps.append 7436 mask 32 5724 z71 z72 step71 (PivotSteps.append 7436 mask 32 5692 z72 z73 step72 (PivotSteps.append 7436 mask 32 5660 z73 z74 step73 (PivotSteps.append 7436 mask 32 5628 z74 z75 step74 (PivotSteps.append 7436 mask 33 5595 z75 z76 step75 (PivotSteps.append 7436 mask 33 5562 z76 z77 step76 (PivotSteps.append 7436 mask 33 5529 z77 z78 step77 (PivotSteps.append 7436 mask 33 5496 z78 z79 step78 (PivotSteps.append 7436 mask 33 5463 z79 z80 step79 (PivotSteps.append 7436 mask 34 5429 z80 z81 step80 (PivotSteps.append 7436 mask 34 5395 z81 z82 step81 (PivotSteps.append 7436 mask 34 5361 z82 z83 step82 (PivotSteps.append 7436 mask 34 5327 z83 z84 step83 (PivotSteps.append 7436 mask 34 5293 z84 z85 step84 (PivotSteps.append 7436 mask 35 5258 z85 z86 step85 (PivotSteps.append 7436 mask 35 5223 z86 z87 step86 (PivotSteps.append 7436 mask 35 5188 z87 z88 step87 (PivotSteps.append 7436 mask 35 5153 z88 z89 step88 (PivotSteps.append 7436 mask 36 5117 z89 z90 step89 (PivotSteps.append 7436 mask 36 5081 z90 z91 step90 (PivotSteps.append 7436 mask 36 5045 z91 z92 step91 (PivotSteps.append 7436 mask 36 5009 z92 z93 step92 (PivotSteps.append 7436 mask 37 4972 z93 z94 step93 (PivotSteps.append 7436 mask 37 4935 z94 z95 step94 (PivotSteps.append 7436 mask 37 4898 z95 z96 step95 (PivotSteps.append 7436 mask 37 4861 z96 z97 step96 (PivotSteps.append 7436 mask 38 4823 z97 z98 step97 (PivotSteps.append 7436 mask 38 4785 z98 z99 step98 (PivotSteps.append 7436 mask 38 4747 z99 z100 step99 (PivotSteps.append 7436 mask 39 4708 z100 z101 step100 (PivotSteps.append 7436 mask 39 4669 z101 z102 step101 (PivotSteps.append 7436 mask 39 4630 z102 z103 step102 (PivotSteps.append 7436 mask 40 4590 z103 z104 step103 (PivotSteps.append 7436 mask 40 4550 z104 z105 step104 (PivotSteps.append 7436 mask 40 4510 z105 z106 step105 (PivotSteps.append 7436 mask 41 4469 z106 z107 step106 (PivotSteps.append 7436 mask 41 4428 z107 z108 step107 (PivotSteps.append 7436 mask 41 4387 z108 z109 step108 (PivotSteps.append 7436 mask 42 4345 z109 z110 step109 (PivotSteps.append 7436 mask 42 4303 z110 z111 step110 (PivotSteps.append 7436 mask 43 4260 z111 z112 step111 (PivotSteps.append 7436 mask 43 4217 z112 z113 step112 (PivotSteps.append 7436 mask 44 4173 z113 z114 step113 (PivotSteps.append 7436 mask 44 4129 z114 z115 step114 (PivotSteps.append 7436 mask 45 4084 z115 z116 step115 (PivotSteps.append 7436 mask 45 4039 z116 z117 step116 (PivotSteps.append 7436 mask 46 3993 z117 z118 step117 (PivotSteps.append 7436 mask 46 3947 z118 z119 step118 (PivotSteps.append 7436 mask 47 3900 z119 z120 step119 (PivotSteps.append 7436 mask 47 3853 z120 z121 step120 (PivotSteps.append 7436 mask 48 3805 z121 z122 step121 (PivotSteps.append 7436 mask 48 3757 z122 z123 step122 (PivotSteps.append 7436 mask 49 3708 z123 z124 step123 (PivotSteps.append 7436 mask 50 3658 z124 z125 step124 (PivotSteps.append 7436 mask 50 3608 z125 z126 step125 (PivotSteps.append 7436 mask 51 3557 z126 z127 step126 (PivotSteps.append 7436 mask 52 3505 z127 z128 step127 (PivotSteps.append 7436 mask 53 3452 z128 z129 step128 (PivotSteps.append 7436 mask 53 3399 z129 z130 step129 (PivotSteps.append 7436 mask 54 3345 z130 z131 step130 (PivotSteps.append 7436 mask 55 3290 z131 z132 step131 (PivotSteps.append 7436 mask 56 3234 z132 z133 step132 (PivotSteps.append 7436 mask 57 3177 z133 z134 step133 (PivotSteps.append 7436 mask 58 3119 z134 z135 step134 (PivotSteps.append 7436 mask 59 3060 z135 z136 step135 (PivotSteps.append 7436 mask 60 3000 z136 z137 step136 (PivotSteps.append 7436 mask 61 2939 z137 z138 step137 (PivotSteps.append 7436 mask 63 2876 z138 z139 step138 (PivotSteps.append 7436 mask 64 2812 z139 z140 step139 (PivotSteps.append 7436 mask 66 2746 z140 z141 step140 (PivotSteps.append 7436 mask 67 2679 z141 z142 step141 (PivotSteps.append 7436 mask 69 2610 z142 z143 step142 (PivotSteps.append 7436 mask 71 2539 z143 z144 step143 (PivotSteps.append 7436 mask 73 2466 z144 z145 step144 (PivotSteps.append 7436 mask 75 2391 z145 z146 step145 (PivotSteps.append 7436 mask 77 2314 z146 z147 step146 (PivotSteps.append 7436 mask 80 2234 z147 z148 step147 (PivotSteps.append 7436 mask 83 2151 z148 z149 step148 (PivotSteps.append 7436 mask 86 2065 z149 z150 step149 (PivotSteps.append 7436 mask 90 1975 z150 z151 step150 (PivotSteps.append 7436 mask 94 1881 z151 z152 step151 (PivotSteps.append 7436 mask 98 1783 z152 z153 step152 (PivotSteps.append 7436 mask 104 1679 z153 z154 step153 (PivotSteps.append 7436 mask 110 1569 z154 z155 step154 (PivotSteps.append 7436 mask 118 1451 z155 z156 step155 (PivotSteps.append 7436 mask 128 1323 z156 z157 step156 (PivotSteps.append 7436 mask 140 1183 z157 z158 step157 (PivotSteps.append 7436 mask 157 1026 z158 z159 step158 (PivotSteps.append 7436 mask 181 845 z159 z160 step159 (PivotSteps.append 7436 mask 220 625 z160 z161 step160 (PivotSteps.append 7436 mask 297 328 z161 z162 step161 (PivotSteps.append 7436 mask 327 1 z162 z163 step162 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7436

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness7436 : BoundedSquare 11 26 :=
  LiftTwo.bounded 11 26 Ex7436.P 7681 Ex7436.ops (by decide) (by decide) Ex7436.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H3_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness7436
