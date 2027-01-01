import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1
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
      (groupRows (a*(b*c)) (a+(b+c)) (row a b c P) r 0,op,0) = true) :
    verify a b c r P m op = true := by
  rw [← of_short a b c r P m op hw]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,hp⟩

end Friedland.Binary.PivotSteps
namespace Friedland.Binary.Ex5290
def P : Array Point := #[(918,2376038,1652011),(797,951089,4507528),(115,2806128,6327561),(894,7197451,4604438),(1016,2449668,5691314),(940,5368759,2384047),(704,2847247,4050269),(64,4588538,4622520),(147,1292202,350342),(292,7284804,6849879),(821,1449836,8093576),(499,6209028,7689713),(602,2047444,1385078),(188,7289409,1219044),(542,1826674,7279486),(1005,6550536,1192900),(805,7964468,5300742),(850,6697592,5813084),(439,125954,5986990),(207,4404511,2763429),(624,2073568,8168535),(803,7458018,5375687),(733,2322854,5025578),(913,1954767,2123600),(860,8302217,3443586),(880,3101190,4615925),(883,1609713,4004744),(689,5855163,2872624),(190,7324645,6322404),(610,7994788,8057801),(629,3376956,7097676),(760,4803746,5681144),(737,6275906,3732338),(971,2605766,1579482),(956,4395793,5453278),(140,7761113,5163696),(341,4271792,2157246),(568,4525309,5336388),(607,1449805,487128),(674,676339,3509006),(618,2230336,216403),(37,1137448,8372385),(973,417117,8021528),(975,7555026,4304077),(298,3490020,8157705),(706,3151994,2303772),(829,7763685,2479838),(384,7940161,3490794),(176,5764177,521846),(523,1626415,1001922),(620,8336113,581468),(335,5587235,7505441),(840,105561,6767948),(293,7012232,4633864),(700,2862639,4263377),(796,4444999,1546747),(274,3654162,4534907),(988,4978922,4534332),(511,5964419,7500776),(668,6598925,1495616),(315,4374456,7494752),(514,2800035,3908445),(524,7727092,878083),(144,5706565,5306531),(62,7429973,1298778),(974,7320101,859830),(943,7831783,4397019),(245,6697285,7655500),(503,4494346,289986),(916,1189794,769551),(626,7052232,6670614),(406,4088557,2090301),(960,6239552,7690514),(198,230125,3647317),(93,7497580,5605158),(461,7905350,6667272),(596,745443,6384889),(593,5074188,4363833),(666,1621433,667082),(854,7037866,2598139),(843,1455905,7171584),(857,8116162,7452210),(749,4816805,1021345),(27,4843155,2706678),(12,3244638,6211156),(96,7950768,6477850),(236,6772978,982418),(241,6887194,2896824),(930,2858010,2030469),(261,6911887,1528402),(753,5174295,709942),(329,5088035,3101050),(998,3942097,3065098),(442,88187,7716663),(12,1474618,5333407),(490,8081416,8131820),(196,6544877,5541784),(898,4395578,8008530)]
def ops : ℕ := 0x80020030000018008007004801401000a005803002400e008004401a00f009805002bfff00b805803001a00e806403601c010807803e0220118098048020013809405002901680a805802f01800ac06202e01900d006a033fff80e006c03a01e00dc08204801c80ec07a03e01f8108086040023811008a049025011809ffff02581300a404d027014c0a005102a01540ac05702d81600b405c02e81640c205e02f81800c606203501900ca06903581980ce068fff81b80d806f03a01b40e007103901cc0ea07803b81e40ec07a03f81ec0fc07c04001f4105fff040820c110084043821411208a043023011608e048824812008d049823c12809604b827412a09804d026c13209e04f82701400a3fff8284149fff054028814a0a905382b015a0aa05582b814c0af05a02c01660b105b02c81700b7ffffffc16a0b905e02e817c0bd05d82fc1800c1061030c18c0c4065031c1920c5066032019a0cb067033c1a00d106903501aa0d3fff835c1b40d606c037c1b20db06e03781ba0e007103841c60e407383941cc0e907403a81d80ed07703bc1d60f0078fffc1e80f207b03dc1f00f507c83e81e60fb07f03f01fa10008383fc202102082040c20a106084842821010c086fffc21610e087844822011308a844422c11908a045c23011b08d047023a11e08f8480244126fff848c24e121092849025012e09484b426212a09584bc25813009904d426813609b84cc27213c09d84e027414109f04f42801440a17ffc29014309f851428e1460a5052c29e1490a685482a01540a705642981530a885582abfff0ab85602b415c0ad85782be15d0b305802c21690b1058c2c81650b385a02d416b0b885b42ea16e0b785d02d81700b985c82ec1770bc85e02fbfff0bd85e82f817e0bf86003041810c186243081870c5862031418c0c9063431dfff0c7864c3201910ca866033a1940d0066c32e1960cc867c3341a10cf068834a1a30d206983501a70d686a43541ab0d606c436a1af0d806dbffe1ae108884842621510b886042821610c886c43421c10f088444022210e8890447fff10f88a844a229113889845622e11688a045823011788c446423311a88d046c23711c88e047823a11d88f447e24011f090c4821b8122890bffe2461238928488248126092c4a0249126895049e25212709444aa25312b095c4b025cfff89644ba25e130097c4c425b12d098c4c2265133099c4c826813789b04d226a13689c04dc26b13889c84e627513b09d04f21b913bfffc4f427e13d89e04fa28114009f04fe2821420a185062851440a2c50e2891470a2851bfff1498a3051e2901488a4852a29614a0a6053229c14b8a685362a014f0a8453e29d1510a905462a71528aa054c2a91550aac5581b71568ac055dfff1578ad456c2b115d0adc5702b21598ae45682bb15e8afc5802be15e0b04585fff1618b1058a2c81648b1c5942c61658b4c59a2cc1670b3c5a02d11690b585aa2d916a0b5c5b62da16e8b8c5b02dc16f0b885be1bafff8b805c22e41738ba45ca2ea1730bac5d82e81770bb45de2f01788bc85e62f417b8bd45f3fff17c0bd85f42fb17f8bf05fc3001818bf46083011810c2060c3071828c2461c30b1890c2862030f1860c3462231318b0c506361bdfff8c5462e31818e8c6463831a18f0c7c6403211910c8c6483251938c986503291958ca865a32cfff8cbc65c3311980cc866a33319a0cd867033719d0cec67233e19e8d0067834119f8d106863461a10d1469034d1a38d246941bc1a67ffc69634e1a80d446a434f1a98d546b63541ab0d5c6b235e1ac0d686b835f1ae8d846c1fff1b10d8c6c83651b38da86d23661b40db46d636e1b60dc46de3701b98dd86e43771ba0dd46f037a1bc8df46f63821bf8df07021bb1c20e0c70dfff1c38e1471038a1c58e2471c38c1c80e3c71a3921c88e547303931cc8e6c735fff1ce0e7473e3a21d08e807483a71d18e9873c3a81d28ea47543ae1d60ec07563af1d88ec876c3b31db8ed47683ba1dd8ee07781c3fff8ef877a3b91df8f008484231e3108884a42721310a085242d21590b885e42c21510c0863fff21990c886843521b10dc87243a21f10e087643f21e10f48804422219104888446222911c89244a226112089e44b22691387821c0fff91448a03c322911508aa45622991608ae45922d11708c445d230116c8c646122f117c8c8466232fffc8ce46a2340e508d246b23611b48dc46f23811c48e847223b11ec8ea47323b91e48f447c23f91e090448424191f478e1be2437ffc8fc480240922490a487244122891a48b2479238918492248124492649824a125492dfff24b926c93449924e127493c49f25012889424a5251929094c4a725412a49544ab25712c495a4af25612c89664b025a12d47921bf25b92d8973fff25c12ec97a4bf25d13009784be261930498a4c226313109904c926393289984cb2677ffc9a24cd269134c9a04d526793509ae4da26d93589b04dc26f13649c04df26e93849cc4e2273938c9d04e427913947961c1fff93a89d24ec27593b49e24ee27a13c09e64f527c13dc9f44f627c93ec9fc4ef27e13f49fffff2819408a00504280941ca0a5062841424a1450c286942ca2250f2871440a2451828a1454a32516289945ca3451c28e947879a1c5fff946ca4051f2909490a44523293149ca5252529914a0a5452f29694b0a6053329594d4a5c53629894d3ffe53729c14e4a7453b29e94f0a7c5402a214fca845412a51520a8a5432a39524a8c54b2a61544a9c54d2a795407901c4fff9548aa65552ab9550aac5582ad9568abe5592ae9570ac25602af159cac45642b195a0ad7fff2b315a4ada5652b715a8ad85732b815bcae45712be95d0af05752bb15e4aee57e2bd15ecaf857f2c09600b0a5832c116107981c2fff9618b125872c59620b1458d2c61638b1e5912c81648b2c5982c99650b2a5972cc9674b35fff2cd9678b385a02d0967cb445a42d2968cb525ad2d516b0b565a62d716ccb5e5b02d896d0b645b62da96dcb725b82de96ec7941c72de7ffcb7e5ba2e09700b8a5c22e19710b8c5c72e59720b925ca2e69740b9e5cc2e7174cba25d731998d8c68637fff98d4c7263831d18f4c7863f31d9900c8264231f1910c8a6463239924c906433261928c9e64e32596f875a19cfff9944ca864d3281948caa65332c1958cb665a32e1974cae66032f197ccb26623309990cc7fff33299a0cd6666334999ccd466d33719c0cde66c33919cccec67733a99c4cf267c33a19e0cf467b33e99fccfc68134017487a01cc3411a1bffe6853441a0cd086893439a2cd1e68a3461a34d2068e3489a60d2e69434a9a4cd2469afff9a64d2c69b3501a74d386a134f1a88d4869f3519a94d506a63549aacd646a73569abcd546ac3571adcd606b135a976079e1c6fff9acc79c5db35c1ad0d726ba35e9ad8d766bc3609afcd7c6c23619b14d806c63639b2cd91fff2ea8f48d946cc3621b4cda26c93669b40d9e6ce36b1b50da46d736c1b54db26da3701b70dba6df3709b78dc46e337297647a21cd37317787a9fff3721b9cdd06db3749bb0dd66ea3789bb4ddc6ef3781bccdea6f237b1be0de86f91e9fffcbb46f73811bf0df66ff3801be8dfc7013831c0cdfa7043829c1ce1270a3861c40e1070d3871c2ce2270f38917747ac1d02f01c5ce2c715fff9c4ce3271438e9c60e3471b38f1c7ce387233901c84e447243939ca4e4dfff3959770e5a7253951cb0e5c72f39b9cc0e627283999cd4e6473639c9cd0e7473b39c1cf0e7e73d39f1d04e867403a2177c7aa1cefff9d14e967463a11d1ce9274a3a41d34e9c74c3a81d44ea474f3aa9d50ea67573ad1d58eb1fff3ad9d64eb875e3ae9d7cec87603b09d94ec67673b31da0ec476c3b49da8eda76f3b59dc0ee47713b99dd8edc7743ba97847b01cffff8f5ceee77b3bc1de4ef477c3be9dfcefc7803c09e08f067843c29e20f0c78a3c61e1cf1bfff1ec9e2cf207893c71e44f1e7943c91e58f267953cb9e60f3479b3cc9e70f3a7a03cf9e84f447a33d29e98f487a73d417887b41c80e98f88bc7fff3d49ea8f567ad3d81ebcf587ae3d89ec8f747b53d99edcf687bb3db1ef4f79fff2f28744f7c3c23e01f10f7e7c13e19f18f847c53e71f1cf907c93e81f30f947cb3e69f3cfa47d53e89f4cfae7d43eb17987ba1d23ec9f63ffe7db3ee1f68fba7e53f11f78fcc7e93f51fa0fda7eb3f61fb8fe4844422a11d091fff425a12508c84a426213d09a84e42921410a285342b21510b085942aa16d0ae85d42d217d0b886042f21850c48653f797a87bc1d5fffa18d0c88671efa1a10cc86a434a1ad0de86d43721b10e487143821cd0f087443aa1d90effff43c8f810f488143da2090f887d43fa1f911088a4402211106885446223510c887444a239116892448223d12a8973fa97907e81e344b1fc5123fff44997b912889844d226d13289d450a27114089e452227d1448a3452a299155fff3f817bd1508b3453a2a51568ad45622c11628ae45a22d91648b945aa2e115e8b745d22f117a8bf45f22ed1848c33fa17cc7c61d64627ffd1807f6460a31518c8c9465233918e8cb464234519a8d0466233d1a68d246a23611ac8d5fff9fcd1b88da46ba3811b68d946f237d1c28dd471a3951c48e6472239d1d08ee477a3ad1d48f2474a3b11da8f13fc97c07ee1e6fffa3c11ec8f447ba3e11ea8f347ca3e91f68fc47ea3f91fe901482a401206908482240920dfff485a425218907485243d22490e486a44d22091148a245923091548ba47523691948f246923892048fa48d2429223fb97c47c21d7492249bffe927492a4a125292c495a4bd25492d498a4cd25c93049ba4c926893549b24e1273fff49d24ed27e93d49f25152789404a1250d2889464a0a51d2949494a425392a094c4a5a54d29a94f4ac25492a89563fc17c87c81e4fffa5452aa9573f0a5692b295c4aea57d2bc95b4b025852c696a4b125912cc9674b425a52cbfff4b725ad2d87df4b6a5c52ea96f4b825c92e69794ba25d92fa9784bd25f12ee97b4bf260130e97f4c2260d3049863fd17d87ca1d4fffa6293129854c4262d31898e4c8264931e9814c6a6453269944caa6593309974cca671337fff4cea67933e99a4d0a68d3409a24d326953489a74d4a6a13569ad4d526b13649af4d726c53609b34daa6d136c9b7400181c7cc1d9fffa6ed3729be4dc26f137a9c04dfa6e93829c24e1a71138c9c84e627353a49d44e7a7453a69cbfffa75539c9d04eb27693ae9e04ec27653b69dd4f2a78d3b89df4f127913ce9ea4f427993d29ee4f627bd3d69f03ff97d07ea1e50f3a7b7ffe9f14fca7c93e69fa52b295d4b29fb52ea97d4aaa5852d29814b6a5e531a9714c3fff5312998392a65534a9914d0a67536a9a94dea6c53729c14e4a7453aa9d94e2a7353ba9ed4f2a7853d29f14faa273fd97dc7ec1e9fffa0093f8a7e5402a054fea845442a19506a89542aa1d514a8b546aa3151ca90549aa3d522801fffaa513faa965492a6152aa9754d2a75536a9c54f2a8953eaa4550aa95540aa6554aa8d554aa75592ab155a9fe40197e07f01e8fff86c8fc6aab5542ab955eab155a2acd56aab655caadd57eab855d2aed578abe560ab0957bfff4032b0d58a1b35602b19590ac4564ab2d594ace5662b355a0acf568ab555a4ad356b2b515b2ad756c2b6d5bea003fe18147f21ecfffa7155ba9c756e2b8d5b4ae65722b815c2ae55712b9d5d4ae8575abb95d2aec576abc95e2a0357827fd5deaf6579fffd5e8af857babed5f2afa57e2bf55fcaff5802c0960eb01581ac1160cb05584ac216149c93dc169c72c185fffa805616b10586ac4561cb13587ac49628b1558bac59630b1958dac79634b1d58e2c7d643fff5902809644b245942c95652b265952c9d656b2d598acb165cb2f5982cc9668b35599acd966eb3959c2ced67ea0840b17e47f41ef3f02cf13edfff4fa181967ab4159f2d11680b425a3ad0d68ab465a5ad21694b4d5a4ad3169ffff304281140a7e45a72d416acb525aa2d556a6b595abad6d6b0b5a5aead796c2b635ae2d7d6cab625b02d996d2a1040218347f81eb4f0adad6cffff5b6adb96c8b6a5b62dbd6e0b755b8adc96e6b745bb2de16f8b7b5bbade96f2b805c17ffd702b894ef2df5708b855c1ae1970eb885c5ae29718b8d5c7ae4171cb935c8ae5572eb995ca2e49730a1540397d47ce1da404ae71010b9afffae6d73cb9f5d22e75742ba25d02e8d74aba75d42ea574cbaa5d62eb9761fff40caec5770baf5d92ed0f3cbb35daaed976ebb95e2aef1776bba5e4af1d798bcb5deaf19794bce5e431a579aa2840b98387fe1ee5e97ffd8ccc6a634319d8d6c705e7b1b58d8c7163931b98e6c6f63b31d18eec7563c31f58f5fff63cb1fd8fcc80640af41904c85641b219908c87644b221918c9064ab22d91ac8e645325991ec9164a325d7a2a3040c182c8001f040d7ffd7829f564c281d932c9b64eb27d934c9e650b281946ca46513299938ca5653b2ad95dfff65420154169f7656af4d95ecb065632c5966cb465932ed96ccb565bb2e1974cbc65eb2e597ecbe661331d7aaa2940f18708161fa5097ffc7d6cc65eb330d7b8cc56623321992ccb665333d998cd0669334599acd466b33399aabd4fff8fa9428be366db3659a6cda66e33799bace066fb3899c2ce367233959d0ce6675339d9d8ced674b3cd7bca2a40e18247fa1edfffb3c9036cf567833ad9e2cf467b33dd9f2cfc67db3e19fad0167d34099fcd0867fb40da0082dfffb41da12d04685342da24d0d6863441a22d136873459a34d0f68ab451a30d1968bc22da36d1f68f34817bea2c41118408021f2fff8ff8c14bd85f0b485a44d23692b49da48d2869334a5a5ed2a695b4c1a62d2e69b34b1a71fff307af5da6e3c45f034e5a6ad3a69e34f5a76d3e69fb501a82d426a1b531a88d466a2b521a9b0886a3b5257baa2b40f98748181fbfffaf88ba8be46a7353daa6d506a8b549aacd556ac3551ab2d576ad356dabad5c6afb579ac0be5308b58dacdfff5f3359dacad686b535b1ac8d6b6b735b5ad2d6f6b935c1ae2d736bab5d9af90896ba35f57e69f83f3975878a1b4fffaf65756be75df2fa17d8beb5f72fa57d4bf45f7afd57dabfa5fc2fdd7ecbf95fdaff57f8c065ff7ffd7fec005f8af6977ebad5cb2dfd6d0b5159d2c8d618af556f2b1d560a9954129adaf709f6bd3605802a1340517e87d21d841035fd422d82517fffd804c046c03611afcd836c3b615b0cd8a6c6364a11508c85c433a14282efffa865412c076c9b645806d946cb3655b2ed996ce3661b3ad9b866b66a1410b78524235b3d0b66d0367d810a2d40e98307f61ea6d0fffd41ada26d6368db48da96d536b9b5adab6d439ddcf0daf6d8c3421450ba867c2e61a2a2e6dbb6cbffedb06db386dcfee7b73d39e5cf8e7e73eba39d00e83872c39a1a90bd851c23e1210e4752b70181ea063fe97b07b61ca6083694bcee82fffb015814db37433a15d02e887423a3dd210eb7453a461770e7874c3a21f6c116067ffcbd2db46dd3a4981ae9675e3ba9d28e98749bb4de8d0fc87fc3aa1a70bc852c239d2b0fe74e36e1824a1740597ec7d81dbfffb04db6ae976e236f1d32dbf74dba75d34e9f7533a9ddad100880c44e22b1128acc4622affff6e13039b82dc3750baadb8aea9756baa1d58eaa7573abe22d11787ec3b21a50be853c245d6515a7603719870a32417987881a1fc6e3fffdd68eb0758bad9d66eb875ebafdd86ec6760c24a1ab0a6897c40a255114895c4a6259fff6eb3af9d84ec7762bb21d88ecd7a43b55daeed88adc24e23311a88243b61ad0bf854425615912d781b765874a3341098848201fffffb02d82ceca5203b2db90ec976cbb71db4ed476dbb7ddbaee0770bbb1dbcee4780bb89e31fff6e6a875828ee6776bbad786eee778bbbdde8ef27783c15df2ef5779bb8dd98eb574f3a1ddf110377b3729842a3f418988081e1fefffa86982ad7760bbbedb96dd777bbbe9dfaf027823c19e10f097853c35e350aa8603c1e183fff611a859844dc96ec376de16f117873c31e20f19787bc75e24f1c78dc309e3f0c3855bc8212915d78f3771876a3e419188c8242015f937bbffec3c6f7bc85becf30794bc89e5ef33798bcc9e68f3579b43b9ebb09a878441620ec24fffb7b5beaf395f837c1e76f3779d3ce1e78f3e79ec2c5e4af3f7a043c9e850c4856c25a20d1587a3b87187ea3541218488041f150c7ffd84cdbb614bd39e46f497a5bd29e98f4f7a9450e25d1308a345022831448a1461a30bfff61ca871832e047a83d45e9af557a9bd51ebef608afc51626711c7b1c3be1af0c5854c25e1e31877af37c589ea3441a1894828203fffb0f58a8df47ab3d89ec2f677b2bd99ec8f75884c46e2631478b0452231118c8c4c63e315fff61f37c9838f147abbde1ee8f687bbbdea316f798b0c52e26911d88543d21b10c68574261f1719e7bb3779884a41412987c81c1fdfffbda8c26f7d518b101edcdfe7c63e3df1d1628ce44ca31d15e8d145722931b68cec6d2366a43fff97f5efcdf37d13e9984ef7c7c8469631b0af8b1c52a26b11e885c3ce1b30c788642662111b77d1b821886a39414185080c1f5fffbe9d888fa9523be921eae1e87bc5322e11798bc45de2ed1758ba45ce2e517195945be2ddfff7bda87dedae057c8c36984b11f8dd468632314d8b2453a26d17a886c5ee3c30f68daca665612267d5387d8a0a4641a9890826202fffb73c6fcecf5e03dfdf08f6b7c13e49f00f817c9be51f2af8d7d2beb1f50fad7d9bee9f73fff70530a9f56fbb7debf40700fbc7d83e59f0ef737ae3d15e4cf177803ba5da4ebb7523a35fa31b97ea37dd882a4241818888222007197ffdc70fd27eabf9e3250008c8467e3411a68d1c6e23491bb8de483e395212908c842569fff6f03fadc3afea890c371fa71668dec69e32917d8e5c53e2711e290a4a6e47b23e958ca6a59122781638cd8a6a48419989882a2041f47ffd850c1a7b4b62db1af596c42031f2ed897ce3e6a1370db86f432253b0dd964cbda5ea837201fffd8a2e066feb881f82fd67f42dfa004fef8584545b1d0c98874be61bf2c795aca7a6192157ff36e5858a1b40917f07e01dffffb115894d327cc3731b9cf996fc208df5cfb17d7c48a2411238924b32621125986cc92646836fffb0b98a4d2d6fd3885f7cfd77ec3fb202b2138e646adc6b1e39874bde47f2cb95bca8264b2167ffb81d88ca3741318548081f3406fffd856e0b7923825c18f28711bcade5cf2789bc4e627531389dcbea67d13c988cc9e675fff7dfa039860e0f6fcb77dfb6fed819479e02d2198e848b1c493289894bee4512cd95b4a7e68124380238d18aca4441d18a4830207706fffcc02e0e616be0e007005800bf662a1006859454e2cb2ce9724b8e5c51689704b7e5bcc5530bfffdba2fde7e03895fdd0077d947920312298e6c86a677326987cbe24812ca959ca725c3255816b8d9868a2340a180c7e41e1fffa829f8500c804c6fa3511bf8e0486e42f24890c49064392e5994ccf65f935499e4d4a6a30e0fffc03941901991045fdfb51968e246b64851e68e7c8ae67f32b98a4bf65cd2cf95c4a866af257817b89d890a38413985880a1f4fffa839812dda7b817a1fd31697083fd2326fb58cac65e68532a9b74d066a736b9b54da66d1fff7e1a878bd6c186eeb889fe2fe080bc7b23852318eacd5a68b32e98bcc025d32d295dca926e125481738f18aea4941c189c82c205fffbf757851d26e9476e3a31d98e7475e3ad35c8ea474e6ab3589b64e6e7353999cc4e5e72d16780d7ffe488e1290ec5f17891c18ec46aa3d122d9b6cd7668d32f98c4c065d52d395e4a96739256818b8dd85ea2140817fc7dc1dd7c57ffdc26fc4708be15f92fc67e3bfd5fe700880e407a03b06180dc0ce06105d82e416e0b5fff6fdb8ee06901f8053fd9fb8fc57dbbe6df12f727adbd11e5af1677fbba1da2eba751ba3273b25a82f38518b0a4541c98a082e206fffb799fe116a8a947ca3311f08f7c7ba3db2038f5c7aa3d31ff8ff47f63cb1fb8fd47e63f0e397d0496248d22a90f7ffe3e31da8e1c6b233517e8b6455627d12788843e61c50cb85a42766b31fc7f937857b69ca3dc96a072e186fffb8a5836e2b7e43855f991c67e53f3a6df37391748be70f3869c2ce127073829c0ce026fffff82fb8e983ae166ffbfe9f7102092cc80a7412309b94d6e68932d98b4bfe5d12d195d4a8e71324781b38b58b2a4b41f18b483820bfffa9298b8fe37b637f23031837f2bf866e938a9d0c60273d3b49d9ceca7633b09d7ceba75bfff830289583d2326f43fde06afe6922c80273f3889b8cd6a68732c98acbfa5cf2d095cca8a76b25c812b9018b4a4e41e98b083620a527b743ffedd38e2bf3e3bb1c8811c02e7173cf9e74f367993cb9e54f267913c79e34f16789fff51b38f601b233900b789fbf02292dceda74538c9bacd7a68f33098ccc0a5d72d495eca9a7a124981cb8998b6a4c41d98a8832208fffc085c31204902c8264112079034e8e7733b7a1550a6851427a135096849423a1150868411a9831fffe494e1790fc7723e720a9ea4ef674d38f9bc4d8669533398e4c165dd2d79604aa685b25d81e3909862a2040797f87da1dc7d0c04fffef9e62ec03e02301481bc0920c507c83dc1ea0f307883bc1da0eb074839c1ca0e3fff83230ca0710268093fedfc8fcd7db3e7df10f717ad3d0de58f1577f3b9dda0eb97513a2e8571ae83eb8058bea5041f98b883a20c91ac0ebfff23691c48de88f23b91a5112859442a20d10287f43ea1ed0f287743aa1cd0e286f1af832fffe497221a19482e3e92399eb4ee27513919bd4d8e69933598f4c1e5e12d99614aae88725f81db8fd86aa2440998087e21e0fffc6c60d524d92649964bd26393149864c127693ac9d24e7272938c9c24df26e936c9b24d7fff833499249f23a91148323eb1de8e3c6c23331828b5c55227b126887c3e21c30ca859c27277f27d83f38f98c2a5242098c083e20efffb0da0530289f6b9067d71df8154fa27cf3e69f2cf927c73e29f0cf827bf3de9eecf727b6de38347ffd83f445a173ff20ff2779e8ceee74938d9bb4d7e69133198d4c0e5d92d595f4a9e7d3267815b91586ea2640a98107e61e2fffc89244726894a4a4e5252799484a3e51d28d9464a2e5152899444a1e50d2859424a0e505fff93dc9aa49d23c912c83a3ef1e08e4c6ca3371848b6c55a27f128888c3ea1c70cc85ac27a861295840b8018c4a5142018bc83c20d81ec1620af056fffc1520a7052828c14209f04e826c13209704a824c12208f046822c1120870838367ffe07d0278083fe5fc4fcb7da3e75f0cf6f7ac3d05e54f1377e3b95d9ceb77503a2689326682ab911866a2240898007de1defffb181c8ce737393791ce0de5737390dcd8e6b73539a5cd0e677333995cc8e637313985cc1fff624b91dc54e19701379dba8dbd6d3363daf0d616a534cda38d05677335d980ca964931ee7a529184039bd8bca4d41e18ac8342099287ffe4a3278a0249f280527aa004ffe7fd3fd9fe4fee7f53f99fc4fde7ed3f59fa4fce7e5296fffc9a64a5446a17c8363ed3ea9e9cef274b38e9bbcd8269333298dcc125db2d695fcaa280327e834b7a588ea3a414986080e1f673a7ffd8c7059a3bc20a8eb474a39d1ca8e3470a37d1ba8db46ca35d1aa8d3468a33d19a8cbfff625c19e08344ca1ab8a280f3f09ecceea7573949becd9a69f338990cc2a5e72dc962caba8f529784339b58c8a5342118c484020ffffd079bd4ffda0dbfe2833418a0bd05a82b414a09d04a823410a07d03a81b40ca05d02a813084fffd1e207f44aa19b7ae80b3ee9ebcf027533929bdcd9269b33698fcc225e32da961cab2839280836b8b989aa3c41598688121f8fffd2a210b4a6a52b9c69474a2a50d28293f49ea4ed27293749aa4cd26292f496a4ad252927fff835d1d9c59448a18d06a8073ec9eacefa74f3909bccd8a69733498ecc1a5df2d8960caaa949298843b9d58caa5442198c8842210fffb979c5ee5c72db969cb2e5872bb959caae54729b949ca2e50727b939c9ae4c725b929c92e76fffb921c60e1a701b7b1baadbe6d3b641af2d626a5b4d1a3ad06677b361982caa649b1f2785281837b97d89ca3d416186c8141f9fffd18e081461a30517e8bd45da2e516e8b5459a2c515e8ad455a2a514e8a5451a28513e89d4a983851effff44da1b507e8113f19ed4f0e7593959bf4d9e6a13399914c2e5e92dd9634abe8c925382138c5840a0f3ff17b47b81cba495247fff48fa47523691948ba455226911487a435216909483a41520690147fa3f51f68f94a7fffd1e68c544ba1a507680d3ef9ec4f067553939be4d9669d3379904c265e52db9624ab692127f8373975898a3b41518648101f7
open Friedland.Binary.PivotSteps
def mask := geometric 5290 5488
def z0 : State := (groupRows 5290 56 (row 10 23 23 P) 98 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 5290 mask 64 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 5290 mask 64 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 5290 mask 65 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 5290 mask 65 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 5290 mask 66 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 5290 mask 66 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 5290 mask 66 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 5290 mask 66 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 5290 mask 67 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 5290 mask 67 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 5290 mask 68 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 5290 mask 68 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 5290 mask 69 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 5290 mask 69 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 5290 mask 70 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 5290 mask 70 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 5290 mask 71 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 5290 mask 71 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 5290 mask 72 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 5290 mask 72 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 5290 mask 73 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 5290 mask 73 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 5290 mask 74 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 5290 mask 74 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 5290 mask 76 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 5290 mask 76 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 5290 mask 77 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 5290 mask 77 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 5290 mask 78 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 5290 mask 78 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 5290 mask 79 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 5290 mask 79 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 5290 mask 81 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 5290 mask 81 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 5290 mask 82 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 5290 mask 82 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 5290 mask 84 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 5290 mask 84 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 5290 mask 86 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 5290 mask 86 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 5290 mask 88 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 5290 mask 88 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 5290 mask 90 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 5290 mask 90 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 5290 mask 92 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 5290 mask 92 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 5290 mask 94 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 5290 mask 94 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 5290 mask 96 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 5290 mask 96 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 5290 mask 99 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 5290 mask 99 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 5290 mask 102 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 5290 mask 102 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 5290 mask 105 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 5290 mask 105 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 5290 mask 108 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 5290 mask 108 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 5290 mask 112 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 5290 mask 112 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 5290 mask 116 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 5290 mask 116 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 5290 mask 121 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 5290 mask 121 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 5290 mask 126 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 5290 mask 126 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 5290 mask 132 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 5290 mask 132 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 5290 mask 139 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 5290 mask 139 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 5290 mask 147 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 5290 mask 147 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 5290 mask 157 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 5290 mask 157 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 5290 mask 169 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 5290 mask 169 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 5290 mask 184 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 5290 mask 184 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 5290 mask 203 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 5290 mask 203 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 5290 mask 230 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 5290 mask 230 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 5290 mask 270 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 5290 mask 270 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 5290 mask 341 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 5290 mask 341 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 5290 mask 507 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 5290 mask 507 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 5290 mask 190 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 5290 mask 190 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 5290 mask 1 z45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 23 23 98 P 5487 ops=true :=
  PivotSteps.verify_of_pass 10 23 23 98 P 5487 ops (by decide) (by decide)
    (PivotSteps.append 5290 mask 64 5423 z0 z1 step0 (PivotSteps.append 5290 mask 65 5358 z1 z2 step1 (PivotSteps.append 5290 mask 66 5292 z2 z3 step2 (PivotSteps.append 5290 mask 66 5226 z3 z4 step3 (PivotSteps.append 5290 mask 67 5159 z4 z5 step4 (PivotSteps.append 5290 mask 68 5091 z5 z6 step5 (PivotSteps.append 5290 mask 69 5022 z6 z7 step6 (PivotSteps.append 5290 mask 70 4952 z7 z8 step7 (PivotSteps.append 5290 mask 71 4881 z8 z9 step8 (PivotSteps.append 5290 mask 72 4809 z9 z10 step9 (PivotSteps.append 5290 mask 73 4736 z10 z11 step10 (PivotSteps.append 5290 mask 74 4662 z11 z12 step11 (PivotSteps.append 5290 mask 76 4586 z12 z13 step12 (PivotSteps.append 5290 mask 77 4509 z13 z14 step13 (PivotSteps.append 5290 mask 78 4431 z14 z15 step14 (PivotSteps.append 5290 mask 79 4352 z15 z16 step15 (PivotSteps.append 5290 mask 81 4271 z16 z17 step16 (PivotSteps.append 5290 mask 82 4189 z17 z18 step17 (PivotSteps.append 5290 mask 84 4105 z18 z19 step18 (PivotSteps.append 5290 mask 86 4019 z19 z20 step19 (PivotSteps.append 5290 mask 88 3931 z20 z21 step20 (PivotSteps.append 5290 mask 90 3841 z21 z22 step21 (PivotSteps.append 5290 mask 92 3749 z22 z23 step22 (PivotSteps.append 5290 mask 94 3655 z23 z24 step23 (PivotSteps.append 5290 mask 96 3559 z24 z25 step24 (PivotSteps.append 5290 mask 99 3460 z25 z26 step25 (PivotSteps.append 5290 mask 102 3358 z26 z27 step26 (PivotSteps.append 5290 mask 105 3253 z27 z28 step27 (PivotSteps.append 5290 mask 108 3145 z28 z29 step28 (PivotSteps.append 5290 mask 112 3033 z29 z30 step29 (PivotSteps.append 5290 mask 116 2917 z30 z31 step30 (PivotSteps.append 5290 mask 121 2796 z31 z32 step31 (PivotSteps.append 5290 mask 126 2670 z32 z33 step32 (PivotSteps.append 5290 mask 132 2538 z33 z34 step33 (PivotSteps.append 5290 mask 139 2399 z34 z35 step34 (PivotSteps.append 5290 mask 147 2252 z35 z36 step35 (PivotSteps.append 5290 mask 157 2095 z36 z37 step36 (PivotSteps.append 5290 mask 169 1926 z37 z38 step37 (PivotSteps.append 5290 mask 184 1742 z38 z39 step38 (PivotSteps.append 5290 mask 203 1539 z39 z40 step39 (PivotSteps.append 5290 mask 230 1309 z40 z41 step40 (PivotSteps.append 5290 mask 270 1039 z41 z42 step41 (PivotSteps.append 5290 mask 341 698 z42 z43 step42 (PivotSteps.append 5290 mask 507 191 z43 z44 step43 (PivotSteps.append 5290 mask 190 1 z44 z45 step44 lastStep)))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex5290

namespace Friedland.Binary.Ex4693
def P : Array Point := #[(6918,201980,397387),(7293,220501,21226),(2122,506182,268056),(3981,212303,481420),(6421,435082,159024),(7929,249875,187721),(4780,467487,476113),(1790,264602,73020),(2309,73268,396260),(777,324204,419118),(2053,517609,476970),(4363,515263,369714),(6638,315571,472995),(1204,162607,51781),(5979,38663,471251),(6968,358605,173119),(3868,293504,52797),(2899,227632,165779),(5005,335767,478681),(1676,506781,289682),(3908,232099,453672),(4271,136573,32653),(6595,481541,287677),(7504,7362,48902),(5896,440450,209099),(5819,432457,411592),(5474,327820,600),(5013,258777,434144),(7108,174659,127880),(5983,170501,368912),(7131,33022,100175),(7513,297540,116237),(1955,421185,507270),(1168,421098,284684),(3670,47824,42177),(8137,167801,458798),(4162,523225,489074),(4009,57178,158045),(4516,152616,370442),(1023,287017,174458),(6673,483525,283265),(1665,505329,419131),(4942,286907,308081),(2357,233303,48042),(4885,418348,201800),(2598,301807,126934),(2379,96401,99296),(6730,97901,17288),(5020,514484,344279),(2131,249840,36221),(736,355847,397203),(1067,459681,78408),(7565,20260,441692),(658,470902,366647),(7562,434824,283431),(5600,205152,439283),(5778,275028,144512),(4275,425528,123471),(6959,112828,469259),(5567,309226,432676),(7781,219899,303928),(2255,236225,258294),(5409,336172,522327),(5737,480742,515093),(6499,187364,43188),(2657,321275,60477),(3985,307797,330379),(2747,443065,99814),(1991,8499,383512),(2221,61413,369798),(1807,195067,416591),(1397,174345,223416),(6684,32607,52748),(6416,76734,448436),(5716,114701,23716),(6694,300872,332507),(7455,491007,280074),(4933,356825,38796),(219,65245,332923),(1545,317896,435205),(4719,62755,205107),(750,194060,437175),(8033,60842,19080),(4961,11344,102022),(7873,508923,96979),(5883,64957,251257),(1726,381239,419822),(501,491242,356174),(187,285337,223147),(5084,53216,438254),(2130,36703,115779),(590,339176,157843),(2870,228626,94539),(501,264051,244912),(323,312730,52912),(5729,518120,205142)]
def ops : ℕ := 0x1ffffffffffffe0010010014006004004801c00dfff004002801a00c005803801e011008004c02401700a005402c01900c006803a01b00f007004202200f8090046029012809c04002601500a3ffe02f01580c005803101a00b806603201680dc06a03601c00f3ffe03901d00ec07a03f02080f8084043022010008a047023012009204b025013009c04f02881340a005202981500aa05602b8177ffffff02d017c0b605802c81700bc06103001880c606403281980d006b034ffffffe06703501b00da07103701bc0ea07403981dc0f207003b01c80f007c03d82000fc07f03d02080fa081043020c1080870448214115fff044023411608c048023812409904a025812208f04b825413409b049fffc13a09c050027c13c0a204c02901460a1052829814e0a805782a41580aa05582b415c0b005a02c816a0b105b82f416c0b805f7ffc1740b305c83001820bb05e02fc1840c3062032018c0c70670314197fff064833019a0ca067834c1a00d106903581a80d706a83681b00db06f03701be0d906e83801c40e107183a81ca0e6072039c1da0ec0777ffc1d00eb07483bc1e20f007a83d01e40f807c83dc1ec0fa07f83ec1f80fe081fffc20210208203f420010a083042c20a10e084043022210d0b505b02d21140b685ac2dc16f0b885c02e41730ba043fffe1750bb05dc2f01790c005f02f617d0c105e830617f0c305f830e1880c2062830218efff861431218d0c7862c3181950c806443261960c9066032e1940cc866833619d0cf068c3401a10d2067033e1a8089068bffe1a90d5869834e1a50d606b435e1aa0d806b83681b10d986c836e1b6fff86e03721ba0da86f43761be0e007043781c20e1871037e1c70e287203921c60e5072c39a1ce0e6073c3a01d20ea07443a6115fff87543ac1d80ec87683be1e10ef075c3ba1db0f107803ca1e30ee07903d3fff0f3079c3d41e80f587bc3da1ee0f907d03d81f10fa87c03ee1f60f987e03f21fa0fe87ec4001fc0ff88043fc2031010810227fff102881c41020c105082c41a20e103082441e210108884842a214109885fffe21810e085843221a10d887c43c22010e8888442224111889844a22711508a045222c11588b445c22f11988c446023211a8458469fff11b08dc47223811e08e847623d11f88f848024112189104842491228918498247fff892049624f126892849c25012889484a825512989584ae25812e89684bc25f13009884b625913089904ce26508809984c7fff13489a84d026c13709ac4da27113789d04e627513b09fc4f6279fff89e84ee27813e09f85aa27d1690b505ac2d916b8b4c5b02dc16d0b745c42de16d8b7c5c02e41718b845ca2e61738ba05021181748babffe2ec1758bb85da2ef1780bc85e62f117a0be05ea2f717c8be85ec2fb17f0c085f82fffff8c145fa3081808c186003031820c2c60e3091850c3061c30d1878c4462031218d0c4c62831618c09c020e31918a8c5c639fff18d8c7463c31f1918c806443211920c9464c3271958cb0650329196fffc65432e1978cc06623351990ce066833319b0cdc67833b19c8ce867c33d19f8d006843431a08d1068a3471430477ffe3491a30d2069634c1a68d2869c34f1a80d486a23541a98d546ae3561ac8d63ffe35c1ad8d7c6b435e1b08d8c6ba3661b00d906ca3671b40d886d236a1b68db86d636c1b88dc06de3741b90dcc6f028008b8dd7ffe3771bb0de46f637c1bd0e0c70037d1c10df86fe3841c28e047103861c48e30715fff1c38e2c71a38f1c90e4471c3901c98e5072a3981cb0e6873239b1cf0e5c73a39c1d00e7c7443a11d28e8c50611afff8e987663a41d48e9c7583aa1d58ea075e3ad1d70ed07623b51d80ec876ffff1dc0ee477a3bc1db0eec77e3be1e08ee87883c01e10f1c7923c31e30f3479e3c81e50f2c7983d11e70f4c7a83d61ea8a10237fff1e80f487b03d71ee0f647ba3e01ef8f687bc3e11f28f907c63e21f48f9887843d21dfffc88044121f110888643f22291208884462249128896447226113489c44f22811448a445322a915c8ac3e7144047c8a845922d7ffc8b645d22c11708bc45f23011948cc46223091a08c6469233fffc8d446423691b08dc46b23791c88e647023891dc8ea47b23d11f08e847e23b11e48fe47d23c120490048224312107d428708f7ffc906489244121c91448b246123490a48e248123c922492249925092c495fff925c93249a24c126c93849f24e92789404a525092989444a3252129c9504a925512ac95a4b025712b095e4b12590fa0512120fff92cc96e4b525c12d096c4b925d12ec9784bf25e93009824c4262930897dfff263930c98c4ca26713209964c926613349a24d026793549a44d326a13609ac4d726d136c9ba4d926e13789c04e11f60a342484e226f938c9cdfff27413909ca4e727493ac9d84ed27513c89dc4ef27813c49e64f4fff93d49f44f827d93d89f84f927b93f49fe4fe2811404a085062819400a0e50a2829420a1850b2869424a1c3ef1450487ffe3f1288143ca2a5112899450a2451f28b9468a2c51928c1480a365212920fc0a39fff2919494a4c52a2949488a4e52829614aca6252d29914cca6853529b94c0a6c53829e14f4a7253a29d94fc7e429009394f8a80541fff9508a8a5462a4150ca8e54c2a4952ca9c54a2a6953caa05512a91554ab255afff954caac55b2af969cb4a5a42d316a0b525aa2d616b8b565ad2d816d0b665b12d796d4b785ba2aa0fac5041192d97ffcb6e5b62dc16f4b765b92df16fcb805c12e11710b865c52e3172cb945c8fff971cb925cd2e6173cb9c5d02e89754ba65d82e91758bb45d42ed9764bbe5dc2ef1774bc05d72f19784bc45581fa0a2c245fff2f29790bd45e72f317a4bd65ec2f697b8be65e82f797c4be05f72f917e0be9fff2fc97d8bf45fd2fd97d4bfe5fe2fe1804c086033039800c046053041818c1c6093051834c1660c3089840ab83f31470497ffe60f30b1848c2661530a185cc3261830d9878c3861a30e987cc406233121894c42622fff9898c4e62c31418a4c5462b31718bcc6062d31898c8c6c63531998dcc6863a31e98e0c7264031e15787ea28c091fffcc7663f32098f8c866423231928c88648322992cc8e64c326993cca064932a9944c9c654329fffccac65232c1968cae65932e196ccc065d32f197ccc46613321994cc666b3339998cd066a2a20f6c4e410933499b3ffe66e33699c0cde67533919d8cee67133a19cccf067933d19f0cf7fff33f19f4cfe6813411a00d066853451a18d0e6893421a30d166883469a3cd1c6913481a48d2869534b1a4cd3055d1fb8a3c24dfff34d9a64d3469c34e9a80d3c69f3519a90d446a83529aa4d426a63569a9fffe6aa3579aacd5c6ac3581accd626b73591ad4d706b635c9aecd686bc35e9c34d7e71035d1c38e227143879b08ac03fa14884a0e2671238b7ffce2a71938d9c60e3c71738f9c70e3472638e9c80e44723390fffce487253951ca0e4e72c3949cb4e6272b3971cd0e6073239a9ccce5e73739b1ce0e7873939d9cf4e7c73a35f15847f02930951cfce80747fff9d2ce847413a31d0ce907493a51d10e8a74c3a71d34ea274f3a97ffcea87503a99d54eb27563ab9d6ceb075d3af9d68ec275c3b01d78eca7623b21d9cec67663b81db0ed26c12b10fec524129fff9da0ed476f3b89ddced676d3b91dccedc7743ba9de4ef07763bd1decef9fff3c01df4efe77e3c39e04f067843c31e20f047893c29e28f1878b3c71e44f1a7953cb1e3cf207973c91e4cd865651fc8a50257fff3ca1e60f3279a3ce9e70f3679e3d09e80f3e7a23d19e90f4a7ab3d31ea3ffe7aa3d39eb0f5a7b03d79ea4f5c7b23d89eccf6e7b43dc9ed4f6c7b83de1ef4f747bb3df1efcf827c03e29b10ac640214c84c0f85fff3e19f1cf907c43e51f18f927cc3e69f2cf9e7ce3e89f50fa07d73e99f57ffe7d23eb1f60fb67d93ee1f78fb47df3f01f74fc87e13f11f98fc67e53f39fa0fd27eb3f61fa8fda7ee36315ac7ec29b0997ffcfe07f23f79fc4fec7f43f99fd4fee7f93fc1fe8ff87fb3ffa008ffa7fe400fffd0068064022025014807405a02100a80c408a03501c810409203d02681440aa05903281740c20750366c82b60ff0534131fffa06903c82140fa081044823412a09104e826414207105487641720b50f1fff43ba1f505687a43ca1f10f687e44022110fe881441220d10a888443222510e88a445a23912488d44820bcd8a5642018a7826bfff363a0c112e88c44aa23d128898449a25912289f44d227113a89944da278d92832fffa2811428a2452229514c8a3453a2a91568a9457a2a115c8ac456a2c11648b1459a2d116a8b64189b28acc40414e04cd1708b7fffa2e4d988bb45d22f917a8bc46123051808c4462a31d17e8c64647ffcd968c3464a32919a8d4465a33119e8ce46823451aa8d6469a3491b48d746c236d1bc8d946fa3811ba82c36b95bc80c29d09a20d3ffe8dc47123851c88e347323951ce8e847523ad1d28ef47623b51dc8f0fffa0d51e28f447aa3d91e68fa47ba3e11e48fb47e23e51fe90147ea3f9200902481a41520c90b486241106c6cd2b6901c542138fffa421212907485243921e90d488a45d22091248a244d22a91848ca45923491bfffa47123e92248ea48123c923493a48524c92449424a525492549624c925692e496a4cd26093449aa0dcda856e2028a8026ffff204a4c526e92f49d24d927693949e24e127a93e49fa5012829424a1a513ffe9454a3251c7da9494a4252929894d4a5a53d2a694e4a8a5512a09554a925592b095a4ada5652b895f41f1b38ae040814f84dbffe95d4b025852c49644b425952bc9664b1a59d2d496b4b725b52e096f4b9fffd2d89724b8a5d92ee9754ba25e12f297a4bda5f130097d4c125fd3029864c225f93109854c1a61d31284136a95d88142a409dfffd31498d4c5a64d32a9944c626593309974efa6693c09994f0a7913c49e74f3278d3ca9eafffa7ad3d09e94f627b93de9ed4fa27c53e49f34fb27d53e09fa4fc27f13ee9f94fea6390526c02ab8fb850a11c4fda803ffe9ff501a7f9402a02502a81140ea065042825416a0a509283141bfff507283d42aa20508284d422a1450b285d430a1d50ca879434a1b510a871444a1f511a89144ca274cda0ccdb25712058a88273fff512a8a1456a2951528b545ca2f51628c1462a3451ba8e5464a3851aa8cfffea3651f28f1474a4151da8f5484a3f5222915486a40523291d494a48524a93d498a4b528293549c99c4219b58ae840c15184e8db49a0528fffd4a8a52529a9594aea5a52ca96d4baa5552c297d4b8a5e5319b63ffea66530a6754c0a6553129914d0a67536a9a54d8a6a53729ad4dea7053929cd4e2a7453aa9d933e84436e15cc81a2a609efffcae46db53ba9e14f4a7e53caa094f6a7d54029f1506a855422a194fea87fff95e0dc2a8a5442a25518a91540aa3551ea8b5482a39526a9254a2a6d52ca9554baa69530a9d54f26a107a6de2ba903c55a1444d52a6553ea9cfffaa81542aa3552aa89552aa75522aa1554aa6555aab155e99e558fffd564aad5572acd560ab455aaadd56caba55caae1578abb55eab0157eac45612b0d57cac14d4a0fcdc45792080a9c27c98f562fffd356ac75632b25598ac85652b2d5a0ace566ab3d5a2ad356bab515aa9a6fffab59320ada56e2b615b2ade56dab8d5beae756eab915caae0570ab895ccaeb5742ba55da9a74211b80aee40e15284f15d4aeffffabb95e4af05762bd95e8afc57babc55f4b4957aad29690b4b5a87ffd69ab4f5a72d4d6a2b4c5aa2d496acb585aaad696b2b5b5aead796aeb615afad716c0b625b1abcd35884036e95f882a2ac0a1a6bbffeaf857cad916ccb655b42d9d6d2b6b5b62da96dab6f5b72dc16eab71fffa6b55faafe5b92dd16f0b735bbadd96f2b7a5bdadf96feb7c5beae01702b875c22e09710b8357fa6c508a6df2be104c5541414232e19713fff5c7ae15714b8b5c62e35722b905c72e51724b935cb2e5572eb99fffa12d73cb985cd2e71736b9f5d0ae8173aba45d2ae8d744ba65d3aea1752bae5d52eb5756b004d7a11cdc657a2088aa027ffff580ac41758bb05d7aec5764bb35da2ee176abb65dcaee976ebbb5deaefbffeb035832ef177ebc05e12f05786bc45e4af1978abca5e3af2179abcb5e62f3d79cbd45e82f5561e9b94241b9cb064161588523ffe51d4abaf457b2bd25e9af5d7b6bd65ec2f697bcbdc5efaf757c0be45f17ffd364be35f42f857cabe728f2fad7d2be65f52fb57e2bee5f82fbd7e4bf45fc2fd57d8bf75fb2c4d36884d37215ec8242a90a07ffd7f6bf95f9afe97f8bfd5ffb0017fcc02600b00d808c056033035814c07fffb025816c0f607304d810c0c6083045828c15609306982cc1760c306d83ac1c610306583cc2258926cd0926e82c0105c55c1455847ffd848c1f610b09584ec2361330bd858c31615b0a585cc2a61830b586bfff61a30c960ec3361eb0dd872c3661c30f187cc4061fb109886c456233111882c4c623b121894b114d82128dca58420d0ac8293fff626b14d892c5562a312d8aec5258ab1598b2c5a62c316d8bcc5c62fb175635fff63031958c4c6763331a18d2c6f63631ad8d4c79658b2d5966c7865bb2c996ccb865cb1ed6289b54291ba4afe4181578519071fff57dac098c2cb465d32fd978cc265eb2f998ccbb663b301982cc4662ac5d098cc9fffac59990cca631b32d99cccc666b33d9a2cd366933559a8cd766833659bccd863b2c1134283b36915a47fa2970977ffd89ccdb66d2c619cccdc66fb3759c0ce1671339d9cace367233ad9d0ceafffac719d8cee679b13d9e0cef676b3c59e4cf567a33dd9eccf967c33ed9f4cff67f3405a00c7159126d909c6ed2c090a4580157fffb1fd9fad02682b40da08d06684341da14d0b684b431a1ad106893439a22d14fffb1b5a2ad16689b471a2ed1968d3481a36d1d68c347da54d1e691b485a4ad29692349d8f4b234dda144dd658220c8ac028ec6e695b1c3ffec7269334b5a58d2869734bda64d31699b4c1a68d3669c34dd902c8069cfffda74d3b69e30a1a7ad4069f3505a84d3f6a2350da98d476a4b535a8ad466a731cd60a9a241c9b40ace3fe14a84b3ffed4a6a7a14da96d506a8b54daa8d526aab559aaed586ae3565abcd5f716fffd0a8d5d6b13581ac6d616b33591acad5a6b3b5a1ad4d6b6b4b5b5ad8d6f6b835ddae4d7463e2c7937a85037516148362b30a57ffd906c7d6bab5d9ae6d716bc35e5af6d7d6bd35f9b08d7f6be3609b06d80fffb21590cd856c3361db10d896c6362db14d8d6c73649b2ad8f6c8b661b2cd9770db869b34c7e58ea6e90cc6fd2c910ac5841596cdb667ffe594645b675b42d9c6cf367db46dbb6d03689c62da96d438b9ccdfff64236bdb54e1c6de14bdc3ce1d711387dc40e21711b891c4ce30713b8adc4ae28717b6f590eb264dfa19cdf65952160b0c2b4b0b586fffdb266cf71936c9c68e356d5b8e1c66e3771b38edc72e3a7cbb8f966c6ec593fffdb7ce406d73701c86e417213911c90e457233925c94e47725b931c9ae4e6e131d16129a341d1b44ad03ff14b04b7ffe41c4e03231ca2e5372bb955ca8dc372b3969cb0e5972e3975ccee5b730a737ffedc420039a191ae5e734b97dcd4e60735b9b5cdce64737b9c1ce2e7b7363e59d42de2649ac9136e857377961883a2b40a5ac6d651fff6d2b9c9cf2dac739b9f5b60e7474039e9d02e7e73fb9f1f06e8359c7ffd63edc66dfba15b5ae847453a09d1ce86743ba31d64fbf74fbe61f08e907ccbb61b8ac90594a7050ac6ee2c3907856a14cfffb6d0de0e8f6c83a45d1ac82749ba49d28e9574c3e15d2cfa987643b61fe6fefffb239b82e776e3ba5dd32ea374d3a95d4cea274eba81d48f9a7ce3e1df54fbc762b739924b254de2160de258820f8ad829adc96e7b729d4eea87553aa5d58eadfffbe19dd6eb075a3eb60111017d0c4e3ffedd075c3751d6edb175abacdd74ec875cbb2dd8cfd17e7be25f37104878c4e5f58ed96f0b27d6749cf4341bfcb2c42d162056fffec50650bad9d78eab75ebaedd8ef117c43b29f7cfbd7e03f05fa1100892fffdd7cebf63abb018a2ec97663e2ddd8ec37e9bf4a1dd12676d3eadf3d0ef8813f11dbcde464f2cd539886337d16448502bf0ab2747ffeece76dbb35dbafd477fbfd5dfcfd57fb3fde254ff9894449e29713afffbb89dbe9a47783bb5dc2f9d7c53e31f870097eb45322791297d8440e1e115e7fd3bb9bceca059ba7390ca6fc2c990a85821587703699db9fff61d3bc5e08f007c73e35faefe37f245422eb13b8a6c58229ced0648bb91ba4ef77f2fffdde6ef27fc3ff20391618a7c4f625902f88343ce2e700a780b691876ad24b4a000d2e52e1e289701e7fff42cac65b90ee5771b74df5cfb1789bebe232fb288bc45a22b114889c44bffe8555903755bcafc2777bc09f8aef57d9c5d22bf15189f44adf3f1058794461f68f036e8b2896729d34321c04b3042f1630575928dd77d0402ffff00d806378df8eee6807c54a2e31788c4461e30d1728c2328fffefd86f5bc15b66fd98073fee0610428bb458e2a713f896c46a20f0f48c2c075e24df7647aca938a85a37996288422b80a7fffddecb0a4e13c51e0ef0a7ed3f8a022fe8811408602501f80f415a0ab01b4e87ffde0cb0c768c1e9e48f37820c0ba0410107febf99fb8fc97db3e8df2117982a3c59be8c98595a6f90b86f42c59088572150fffbb49386de6769bc55de8ef8767bc25e32f1878bbc69e3af257933ce1e95fff4e337a9e3ef2f78e3c2ddfaee976bbb11d62e9e745b9e1ccae5271fb8b22cb03179d37d5948b3b4e921a4e005972170b142b9fff6f440ce064f1e811c0d592b03681a45023631648bbc63235b1ac8d5c6abffec977ff37e1e7301381bc10e0490578c545ea2cf1548a0c4ba23710887ac6ca0f6f4b6f6329567a9d44351c08b324301638579b6ffff6e5b7e5e10fe77884001f8d045822411a0db06c835c1aa0d3068833b6d7ffede979137320f8f2782cc11e07302680ac00dfd2fdd7e53eddf48f918d741c1e98df664b2cb538885b37916248402b70a72cf1e56f23fffbfc1fdef287f6bfb1fd6fea80140960ff029851c28a1430a0fffacb1e78f4d78dc1f60df05a82440ee0510178023fc5fbcfcb7dc3e95f251af852bca5bb0ca759f27550d87032cd10c459015f435fffdbdcdd976b3c3207afff80b462636718b8e1c70a2c51c08dfc6fa37bfff42eb6e5be2f2c82fc215e5b1b5839463e2f91698ab450e26111d88543de38b0ab7a7b7c1952b404eba1b8e0a59c2198b282c3fff79dc16e0b8f3f830c1623450498c6c67e33d19d8ce466e3351998cc465de9d03c8257ffde5505d83ac70636907e8c745ee2d11558a144be23910987b4682148f3d6ed31dd61c9a541e1b4cad440114c04bddd4efc6fd7ffddf2f357983d55ea8f537a93d45ea0f627b0bd81ebef5e7aeb777ffef577a13ccde40f0d77d3b9dda8ec17573a6dd10e75731393dc78e298e44131ed0dff64d2cb939085f37b16348482bb0a97ffd662db6787bd020bd0638edc71e38d1d88e2475a3ab1d48e9c74a3a31d0fffacbdbf8f317b1c29a1051c98d8468e32117d8b3455e28913188f442e1f11da8313d05b70ca65a1a7690e27082cf90d859a164fffb76e0dd08082741d236d1ee8ebc7b23d71ea8f4c7a23cf1e68f2c7923c7fff8154141bad07685447663951b78d246462fd16a8ac451626511f88643e63e10837b2b7f595ab444eda1c8e125a021b8b382cbfff4c8b192113088843bcba13103884b4256129093849424612108f8474237ffef3e64442a5325084838c18209703a813c052002fee7edbf21f6afa27c7c68612ef666fdb2a167e9d64369c10b364321648583ffedf26ef3859bdadfe7003849c22e10707b839c1ae0c705b829c12e08703fffdc02def6f03735b74da76ca3605adcd5b6a434d5a44d0f67e33a59accc38b5c269e86e136552d053b086f38316748682cb0b17ffd912f56861413e18104d85f42f61790bb85d42e61710b785b42d61690b36563d93fff0a784e42060ef064828c0fa057018802bfc9fbefcc7dcbe99f271dc860bd71be6c8a590a6e109e6e62be90505561427a2bd13ffef597ac3d6ded2f7b7bd3de5ef0f777bb3dd5ee8f737b93dc5ee1fff7b3bd69e8ef34790bc39df6ee876abb09d5ee9c744b9d9cc6e5071eb8aa3db0aa7beb851956b424eca1c0e0e59e21a8b302c7fff84ec2b615f0ae8eec8a244f226912c892447222910c88243f21e90ec873fff08685fc1ce1331ef8f047363751a78ca46062dd15b8a444d624510f87e48b2158f7c70bb2b968a9dc4399c28b424381678599e93fff90cbd19bb921690ac852427212908c84241f20e906c83241720a904bdfffff22b6efbd223e51df8e646e634d1938c045b62b514789a448621d0fb90c42c1ed8e0364e2ccd39486137c163c84c2bd0aa3857fff252928bdfa45324e926c93249724a924c92248f246922c912487242fffb81645b21a7b547d23c31ce8ddc6a232b1828b7c572293136891c4421fb24f861be01c30caf5a327750e870b2d110e45a0167fffbdba1150d584dc34e1a50d1868433e19d0cd866432e1950c9864431e18cf81fffc31216309e845c1e20cb05281fc0b20330067f9bf81f9afba7d3be523e70d67b6b811936b324e4a180dee58e2128af02a7fff87543a61d10e787343961c90e387143861c10df86f43761b90db86d4367fff0d7862c2ca13f08c83cc19a0a7040816c06a00eff47f0bf39f76fa87cac94e1d6f8270cb2c168e9de43a9c30b4643a16885a1e6d2079034817fff20390148064011ff8ff47f63f91fb8fd47e63f11f78fb4943fff22a90bbcca3e31de8e5c6e234b1928bfc5b22b3146899c48221b0fa9024351ed6e0264cacc138e85e37a96308462ba0a8fffe48123f91f48f647923b91d48e647123791b48d646923391948c646122f92a7ffe45d21b90447d63c51cf8de46a632d1838b8457629513789244461fd24186c3dbdc0cc9d59a272d0c46f92c8109c57c155
open Friedland.Binary.PivotSteps
def mask := geometric 4693 4896
def z0 : State := (groupRows 4693 51 (row 13 19 19 P) 96 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 4693 mask 82 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 4693 mask 82 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 4693 mask 83 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 4693 mask 83 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 4693 mask 85 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 4693 mask 85 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 4693 mask 86 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 4693 mask 86 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 4693 mask 88 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 4693 mask 88 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 4693 mask 90 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 4693 mask 90 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 4693 mask 92 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 4693 mask 92 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 4693 mask 94 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 4693 mask 94 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 4693 mask 96 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 4693 mask 96 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 4693 mask 98 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 4693 mask 98 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 4693 mask 101 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 4693 mask 101 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 4693 mask 103 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 4693 mask 103 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 4693 mask 106 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 4693 mask 106 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 4693 mask 109 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 4693 mask 109 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 4693 mask 112 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 4693 mask 112 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 4693 mask 116 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 4693 mask 116 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 4693 mask 120 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 4693 mask 120 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 4693 mask 124 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 4693 mask 124 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 4693 mask 129 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 4693 mask 129 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 4693 mask 135 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 4693 mask 135 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 4693 mask 142 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 4693 mask 142 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 4693 mask 149 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 4693 mask 149 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 4693 mask 158 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 4693 mask 158 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 4693 mask 168 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 4693 mask 168 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 4693 mask 181 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 4693 mask 181 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 4693 mask 197 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 4693 mask 197 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 4693 mask 218 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 4693 mask 218 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 4693 mask 247 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 4693 mask 247 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 4693 mask 292 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 4693 mask 292 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 4693 mask 370 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 4693 mask 370 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 4693 mask 561 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 4693 mask 561 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 4693 mask 158 z31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 19 19 96 P 4890 ops=true :=
  PivotSteps.verify_of_pass 13 19 19 96 P 4890 ops (by decide) (by decide)
    (PivotSteps.append 4693 mask 82 4808 z0 z1 step0 (PivotSteps.append 4693 mask 83 4725 z1 z2 step1 (PivotSteps.append 4693 mask 85 4640 z2 z3 step2 (PivotSteps.append 4693 mask 86 4554 z3 z4 step3 (PivotSteps.append 4693 mask 88 4466 z4 z5 step4 (PivotSteps.append 4693 mask 90 4376 z5 z6 step5 (PivotSteps.append 4693 mask 92 4284 z6 z7 step6 (PivotSteps.append 4693 mask 94 4190 z7 z8 step7 (PivotSteps.append 4693 mask 96 4094 z8 z9 step8 (PivotSteps.append 4693 mask 98 3996 z9 z10 step9 (PivotSteps.append 4693 mask 101 3895 z10 z11 step10 (PivotSteps.append 4693 mask 103 3792 z11 z12 step11 (PivotSteps.append 4693 mask 106 3686 z12 z13 step12 (PivotSteps.append 4693 mask 109 3577 z13 z14 step13 (PivotSteps.append 4693 mask 112 3465 z14 z15 step14 (PivotSteps.append 4693 mask 116 3349 z15 z16 step15 (PivotSteps.append 4693 mask 120 3229 z16 z17 step16 (PivotSteps.append 4693 mask 124 3105 z17 z18 step17 (PivotSteps.append 4693 mask 129 2976 z18 z19 step18 (PivotSteps.append 4693 mask 135 2841 z19 z20 step19 (PivotSteps.append 4693 mask 142 2699 z20 z21 step20 (PivotSteps.append 4693 mask 149 2550 z21 z22 step21 (PivotSteps.append 4693 mask 158 2392 z22 z23 step22 (PivotSteps.append 4693 mask 168 2224 z23 z24 step23 (PivotSteps.append 4693 mask 181 2043 z24 z25 step24 (PivotSteps.append 4693 mask 197 1846 z25 z26 step25 (PivotSteps.append 4693 mask 218 1628 z26 z27 step26 (PivotSteps.append 4693 mask 247 1381 z27 z28 step27 (PivotSteps.append 4693 mask 292 1089 z28 z29 step28 (PivotSteps.append 4693 mask 370 719 z29 z30 step29 (PivotSteps.append 4693 mask 561 158 z30 z31 step30 lastStep)))))))))))))))))))))))))))))))
end Friedland.Binary.Ex4693

namespace Friedland.Binary.Ex2560
def P : Array Point := #[(542,23402,38388),(29,55269,15029),(921,1961,57815),(399,23901,62559),(972,4232,27793),(979,20067,22357),(97,38277,33534),(843,10147,6324),(281,22746,40016),(2,50881,10155),(771,34331,5663),(821,4013,24197),(262,48485,36174),(722,54975,3915),(820,25346,61195),(171,38588,57249),(652,20317,19134),(391,20569,13946),(211,29696,35081),(184,39798,8594),(587,47077,25689),(557,27781,15476),(255,44831,53425),(115,38080,43993),(767,4908,53192),(456,18406,27193),(120,38091,18540),(936,59455,12963),(811,11451,26573),(800,50894,59396),(351,29566,56716),(930,5916,34102),(759,54258,64251),(486,27530,56720),(473,23767,8578),(455,18040,9185),(240,10280,19411),(319,4489,59972),(307,33887,6837),(599,34380,19479),(417,61167,14907),(418,61815,55486),(317,49941,34832),(941,58634,47439),(777,23209,63284),(762,39939,54182),(892,29826,4267),(74,48110,3213),(345,26842,21027),(178,50439,12194),(760,27248,22407),(494,23817,43393),(286,137,61211),(732,40287,41739),(267,33567,34885),(807,3786,10558),(277,7738,32863),(270,63746,5568),(879,43626,35884),(470,50012,9410),(258,42279,45496),(917,65286,50835),(158,30682,61121),(185,64578,42600)]
def ops : ℕ := 0x2005002000c004006003802001200b005003c01c00cfff804801a013008005402201600b805003001900d007403c01c00f8080048022010806c0460260138097ffe02801680a805602f01480b806002c01880c806603401b80d406dfff01c00e407a03c01d00ec07c04002080fc08a0430210118090044023812809204c025813809a04ffff81440a005202981500aa05602b81600b205e03001680b805bfff817c0ba06103181900c406703301940d606803481bc0d806d03881b80e006a03a01cc0e407503b01dfffe07803d01e40f607c03e820010208204181f810c08b0438213ffe085044022811208c046823812808f048024812209704b025412609904c026c13809d04d027c1400a104f028bffe0a5056028c1560a4053029c1500a905902b41540b0fff82b81660b105a02d416e0b605c82e01760ba05e03001840c106183481881030820314202100082831fffe10e081041c212106085042c21e10c08404442241130880453ffe11908a845c23e11608c046823811b08f0480242122091849024a128093849825612909704a82600c609984b0263fff09784d426413409b84d82701390a004ec27413cfff84f82821420a1851c2881450a3052429014a0a6052c2a014e0a9053c2a81550a885582ae1530ac0323ffe1590af056c2b815a0af85842c61600b305882c81650b485a82d01670b77ffc2d616c0b785c02e41710b985dc2f01740ba85e42ec17a0bd85f030017e0c0860c3080ca0c2861fffe1820c4861831018b0c506303261910ca063c31c1920cb864032a198fff866432c19a0ce067834019f0d086983461a40d386943441a80d506a43601ac0da02f7ffe1b10d9080036a2010d9880c404206103882040a20a1058813ffe20c104883441c210107884c42221210a885842821810d886842e21c10e886443e21e110888036c0cbfff888c444224112889844e22b11408a445822a11688bc45c232fff88cc46023511888e046823611b88e447423b11e08f447c241121090c47e240123891048a2480db8343ffe246124893049424e126893c496252128094c4a225412b09544ae25812d89684b225d1300973ffe25f12f098c4c426113289904cc26713409a44d426b13b89b42fe07ffff89b04dc27013909bc4e227313a89d04f827813b09f84f627d13cfffc4f42821420a044fe2801418a1850a28c1438a2051428d1458a3c51228e1488a4052a2920dd0350371fff14b8a4c52c29414c8a6853029d14f0a6c53829f1500a88373fff1518a845522a41528aa054c2a71558aa85582ad1570ac05622b215a0ad456c2b315b8ae43780d115c0aebffe2bb15e0b005822c21620b185862c51680b205a42d4fff8b446043001820c046063061838c1461030c1848c3461430b1890c3c62030e1888c5c6322d30cd834c58ffff1898c5062c31818a8c7063431d18d8c7863e3201918c84649fff1910b2864c3271940ca464a32a1958cb065a32f1990cc466032e19a0cd466c33319c0b543840d519c8cdc67633afff8cf468034219e0d0c6883411a38d3068a348fff8d1869234a1a58d4069a3511a98d3869e3521ab8d846b23541aa8d586b435c1ac0d786ba2d70df83586be3601adfffc6c83621b38d8c6ca3661b50da06da36b1b70da46dffff1b60dc86e63711b80dd46e83761bc0ddc6f237a1be0df46fc37b1c10dfc7003811c18b583a00d7fff8e147082d81c30e1c7163881c50e2471838f1c88e54724393fff8e4072c2cb1ca0e5c73239a1ce8e6073639c1d00e7c7423a21d18e9073c3a61d28e9c7502d90e98363ffe3a91d50eac75a3b61d60eb87643b01da0ec476a3b71dc0f08767fff1dc8f007743bb1e88f047863d01e9100078c403200901080a40720110208124061e40b303760ccfff902857a40c1de103882040b20790448284152091058826417fff90608343c415f907c832420212106c83c42120e108884a423214109885642721490b078a2da0e9036bffe1ab2170f1c85442f21890cc86e43521810c887243a21c10d3ffe3d421d870086c43e21e110088244322111148924442241118896447226113c8a44511ea8b8435c0e1fff914c38244a22b91388a045522c11588a845922d91688bc45cfff91808be1c423091888c646423291988d446823391a48d646f23811b08e247423991b87a62db0e8836c8e4475fff91d88ee47e23c11e88f648023c91fc8f84812411213ffe486241921490e4962491220926491244925092049724a926493049c24d127c93c49b1ed0bc03860f0250fffc9404a2255929094a4a625192a494e4aa25412c09624b3fff92b89744b428012c8a0450125a9410a0a503283141ca12508285142ca1c50c28692dc7ac2df0e283647c2513287fffca225102891450a2e51628e1454a3251828d146fffe51d28f0f2ca3e5212919480a4c522294149ca4a5292959490a5452c29694b8a5e4b61eb8b883940e2fff94cca6253229814d4a6e53429b14e8a7253f29e94f8a7053b29e1504a81fff2a21508a925432a2951ca8c5482a51530a9654e2a79534aa05522c012e07922c90e303247b1fff2a89554aa65572ab1568aa85582ad9570ab255d2af157c7b2561fff9580ac85652b19588ad05662b515b8ad256c2b395b4ade5712b595ccae04d11ed8b743a80dd2b90e3bffe5742ba95d89145772bc95e0af457b2bf95f4b0457e2c27ffcb064c12c31614b0238d2c39620b165892c51630b1c5912c79634b205922ca13007c42e50ed0394b264c2fff9664b2a5972cc1668b3a5962cd9670b3e5a32d11678b43fff2d2130cb405a52d3169cb525a82da96a8b625b02d916ccb725b42db96e0b744c51ee8b803aa0e0fff96ecb7a5b62df9704b805c32e21708b8a5c92e3171cb905cc2e87ffcba25d62e99748bb25d73001804c0c604301180cc0e6053041824c1860b2ea13487c02e40eb0393ffe6121f21840b5660a3089858c2661730d9854c3061430d1887ffe61930e0f28c405ac3111890c4a62631398a8c4662b400200cc5280231618a0baa4ac1f28bcc38e0f3fff97287986423201910c826453219918c906493239928c966501f81948ca7fff32616b8ca865132d1960cae65532b1980cb6659400a040cb86612e6931c79a2cd0e40337ffe66433199a4cc46653351998ce0667338a049026820408a050ce5fff33419acce669033a19dccea67633c19e8d2267940b2010d2482134a9a4cbb04d31f30b983c80dffff8fcc99257c33d9310d2869634c1a5cd446a03509c00d46806fff93407be66c25d9a98d3267c2f29c04e087023831c0ce0a7083882088e126a42ed13187e82f409f83d09affff26a176cd4a70738a1c30e14716389a090e2a71a388a098bc44d6fff9c489726aa38c1c70e327213911c5ce4c7233902404e4a8303951a9cbbc4de1ef0b783bc0de2f81acbffe7273681c9100a7313941ca4e60840396205d02a910fff9aa0e6a6c039916b4e6673639c9ce0e808074199d8120881b4802060e6e6d22f013547e22f10ed83c467ffff21f98f0c7663a31c98e0c6e63631a98d0c6663231898c3ffe6b336b1ac0d626a934e1238cfc66e32f193867c62e30f1838ea08253a118f8bc84cb1fa8bd43ae0f535a7ffcd8273a3a19d10e8274541920d5082831421a14908486039a7ffce8e6b535c1d20ea27493a51d30ea4757405a09d0328083ab2110ea66c32f093287c62e30e4838fffe6c73b09e00b968343b19d9106e846422a44d0a0862481a450be26c23ac7ffced27623aa1da8ee4774429a11d07082340d20290948483b81b18b9e4cf1e78b3c39e0cffff9a3891868c3459a28d126883439a18d0a6843419a08d02680fff9b24da26c435b9ab0d3a48f33e99b4cba64d31e98b4c3a60d4902200ee268d2f913607e42f20ec03cbffe5f336a9db0da87763aa9da0ece7663b29dcceea7823c09e0fffe5e334d1e10d6c7773c39e14ef276b3ac9d18e7672b38d9c2d2468903e01b64be84da1fb0bd83b20f62ef9b17ffe7893a5a0a101283642a21450ac870499a18d22292136bfffcbba7883c321910e883a43322510ae88449a249522a9054982300f146ca2f313887d22e90f103a4da7fff3c5a160f1886141ca1c50d087249aa5052c6882498a503ffe6e03c91e44f8282941da1250ea86542aa49126e92748ba41d2c88773c81b68bea4d91fc0be03be0f825f9aebffe77c3bd9de8f2e7783d01e64f2a7b43c99e50f627b0fff9b84fa07c525e1e84f2c78d3be9db4eb474d39e1cb4e3a70d4b02340f726bd2fb13807f22f90f003e7ffe6e339e9e74eb679a3d29e60f647a43ea9f50f447d23e89f80d37fff3ce1f10f6a7a73cd9e38efc76e3ae9d38e7c72e38f1c392868763ec1b88bd04e11f40ba03c20e81df9ecfffe7b6425a1690b2878433a2d910a886440a2c91628b03eb7ffd16682a1de9ee112e88743ca1a50ba84d41ea0b503a80d4a2a2dcf6e6e52f3938c7ce2e70f2839cf47fff4419ef0d7288845a23051888c54aaa51d0e68c24a8a540d77fff3eb9f1d16a86d43ea23512a965463a51127292948ca4252a88c63e19b34bd24e71f50ba83ce0eafff9d78f3c75c3e11f28fb27c63e41f94fea7e43e99fc8fe27f0fff9f9cfb47c93dd1ea0f3e78f3bf9dbcebe74f39f9cbce3e70f4aca320fe869e2fc13947fc2fe0f183fbffe0e63f117a8dcc7aa4a4a1e92ae7e14baa59d2e687b4b8a5c0bf3fff36e9f3c17e7a63eda2e51229614ab251926c92648b24192e88d13f49b90bd84e41f60bb03d20ec3fb23551a88b8fffa3592d28c34bb25992f29844a9a349302980fff9fa10b68c945d22610d48894bba5a12b094849c24a12309084c3a35cfee6e72fb922c7ee2f70e583dfffe7f946e936d0d68da46ca3611ee8f647aa3d11e68f2478a3c3ffe4df469a3311787e3449a2290f886c42e213107882c40e20313068fa3f99b60bf44e91fd0be83cc0fa3dffffcf7a5bc35e1eed30a9784dba6d936a9b44d9a2ed3629b02ff1f98dbc7cdfff9eb512c9864bd25a92b494a49d24a923490a4dca2f4f7c6be2df12f877c2be0df02f8ff47fe3fc7ffcd909ba4fca6213ee9b84faa7d13e68f84f8a7c3ffe7ea36d9f2d3767a944ca6252f696b4ada52d27692b48da42d3ec8fb3fd9b30bf64e61fd8bec3d00fb0f507fbffe1cc0fd87e83f21f80fb87d83ea1f40f987c83e21f0fff87b03ba1cd0de86b433a18d0be85b42ba14d09e84b423a10d4fd23e4ff86e82fe13307f82fc0fe03f3ffe7ab44ea27105689a454a2a114e8a6452a291146892450a2811f9fff46da32917c7ae44da22d0fc86e42f213907c82e40f20393148aa3f59ba8bd64ea1f58bac3d60eb3ef9f78fbbfff4eda7693b29d84eba7593aa9d44e9a3793a29d04f91fb3ffe7cc4d91eb11449824b925892a494249924892249024e92370fb86dc2ee13707b82dc0ee0373ffe6fe3759bf0df66fa37c9be0dee6f637a9bd0de66f23789bc3ffe6e936f9b2cd7e6ab34f9a3ccfe66f32f993cc7e62f30f983d3f68fe3ff9bfcbfe4ec1ff8bfc3fe0ff3767ffc9d089e4cda6693329984cba65932a9944c9a6493229904fc7ffd3ba4c84de9ab515a98d4bea5b52ba94d49ea4b523a90d4cea334fda6ed2f693ac7da2ed0f683b4d9ffff4e6a32d3969ca4e4a72138e9c64e2a7113869c24e0a7013f88ab4ee7ffd3786ae4ce262d2f896c4ae253127892c48e24313988ce3e71b38b9c4ce1e70b3839c0cefffa2391da88c475a3a91d28e8473a3991ca8e4471a3891c28e047ffffd1be8cf45fa2b113e88f43fa1bd0be84f41fa0bd03e80f4c623b0fdc6ee2f713b87dc2ee0f703bbffe8ae4d6a6b13569aa4d4a6a134e9a64d2a6913469a24d0a6813fc8ee4ef273937dfff4cf26392fc96e4af253927c92e48f243935c8af3d79abcb5e4af1d78abc35e0af27f93fbffe4fc27d93e89f24f827b93d89ea4f427993c89e24f0fff93b49ba4cd25e92b493a48d23e91b48ba44d21e90b483a40d4fea3f4ffa6fd2fe93f47fa2fd0fe83f7ffe9ee4f6a7b13d69ea4f4a7a13ce9e64f2a7913c69e24f0a7813fffff4efa73d37e9af4cfa63d2fe96f4afa53d27e92f48fa43d3de8ef3f79bbcbde4ef1f78bbc3de0ef
open Friedland.Binary.PivotSteps
def mask := geometric 2560 2688
def z0 : State := (groupRows 2560 42 (row 10 16 16 P) 64 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 2560 mask 275 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 2560 mask 275 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 2560 mask 306 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 2560 mask 306 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 2560 mask 351 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 2560 mask 351 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 2560 mask 421 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 2560 mask 421 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 2560 mask 554 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 2560 mask 554 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 2560 mask 779 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 2560 mask 779 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 2560 mask 1 z6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 16 16 64 P 2687 ops=true :=
  PivotSteps.verify_of_pass 10 16 16 64 P 2687 ops (by decide) (by decide)
    (PivotSteps.append 2560 mask 275 2412 z0 z1 step0 (PivotSteps.append 2560 mask 306 2106 z1 z2 step1 (PivotSteps.append 2560 mask 351 1755 z2 z3 step2 (PivotSteps.append 2560 mask 421 1334 z3 z4 step3 (PivotSteps.append 2560 mask 554 780 z4 z5 step4 (PivotSteps.append 2560 mask 779 1 z5 z6 step5 lastStep))))))
end Friedland.Binary.Ex2560

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness5290 : BoundedSquare 10 23 :=
  LiftTwo.bounded 10 23 Ex5290.P 5487 Ex5290.ops (by decide) (by decide) Ex5290.check

theorem witness4693 : BoundedSquare 13 19 :=
  LiftTwo.bounded 13 19 Ex4693.P 4890 Ex4693.ops (by decide) (by decide) Ex4693.check

theorem witness2560 : BoundedSquare 10 16 :=
  LiftTwo.bounded 10 16 Ex2560.P 2687 Ex2560.ops (by decide) (by decide) Ex2560.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness5290
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness4693
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2560
