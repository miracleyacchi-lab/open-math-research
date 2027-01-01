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
namespace Friedland.Binary.Ex5200
def P : Array Point := #[(1101,596854,888599),(6573,800876,66173),(2090,123647,519502),(6234,471326,495186),(5338,398056,827037),(1720,98419,511555),(233,936711,876364),(3194,453790,636945),(6245,804424,2209),(5701,467023,279268),(5911,840776,239875),(4843,991189,107193),(7385,332850,32076),(183,26682,681099),(4436,9653,984770),(7220,399722,719831),(1775,1016113,442622),(5947,30452,553260),(1817,800799,459159),(7694,519897,579716),(1910,362494,242082),(5545,229409,797912),(3766,998501,303859),(7590,22534,436397),(6862,960779,583485),(7555,673495,104858),(1523,659925,1040758),(5929,901720,310788),(991,779246,348857),(7337,756532,1020529),(5827,525127,981930),(7924,442612,532381),(6800,954399,702867),(1556,318105,297963),(4814,1020738,925347),(4091,887303,986620),(4140,412462,617614),(6991,36203,503555),(1989,779859,836139),(3312,434440,697035),(1418,384958,575458),(7232,737192,813525),(5526,774076,392905),(709,460285,696001),(4166,113175,816257),(1342,546244,880754),(3222,388522,513481),(6003,31012,492118),(357,323517,737550),(6950,1030948,644676),(4860,606262,412720),(5302,178625,176784),(4115,237962,1029782),(101,807953,209209),(4421,964781,902080),(4492,243455,424102),(4209,360528,998735),(6943,605862,370435),(3762,953948,282360),(5401,574616,638525),(7841,764832,5987),(3144,821723,898577),(6722,1001020,929227),(7688,776475,537396),(6629,135528,543874),(6369,588627,215467),(3491,995853,58850),(3942,912272,382454),(4670,581332,209547),(7709,529238,433482),(3973,852861,374122),(3395,362890,1662),(4412,566346,653777),(6443,642203,347223),(3754,628994,29334),(6592,240759,666235),(1452,577510,612852),(1481,902834,96052),(6541,577796,835818),(6974,856097,976172),(2092,34036,882634),(7730,705811,73876),(682,910246,17502),(3711,15268,790779),(6190,294857,261682),(2201,114808,836017),(5119,193578,361154),(2379,72893,175606),(1308,267614,552999),(7799,176313,688555),(2236,679690,746157),(2413,476790,736757),(2638,520612,496785),(936,24783,327161),(3167,360021,441366),(6523,197174,270974),(891,265771,943529),(5982,534896,1024185),(1713,1012467,635069),(3537,856729,1022942),(171,236322,18733),(3255,153577,37043)]
def ops : ℕ := 0x1ffffff8007ffe005001000c008006005801c012008006002801a010007004801e014fff804c02201500b805803001a00e006403a02400d808803c01f010008404602501300a405002701500ac05802d01700bc06003101900cc06a034fff80e007203601d00dc07803b01f810407c03d021011008a040021fffc08c048026011c09604d02481280b8050027013c0a405102a01580aa05302b81600b205a02d81780ba05f03001840c4063fff81900ca06603501a40d006b036019c0dc06d03801c80e607403881bc0ec075fff81e40ee07a03d81f40f007c03f81f8108081040021c104089041821810a08a046822011808b047823812009104a824c12409d04bfffc12809604c026413409b04f027c14209c050028814a0a3052029814e0a90567ffc1500aa05782ac15c0ad05902d01620b005c02cc16a0b705b02e81720bd05e02ec1800be060830c1880bf061031418c0c70640327ffe0ca065833419c0cc06783441ae0d0069034c1b20dc06a03541ac0da06f0363ffe0db06e837c1c00e1071038c1ca0e4073039c1d00e907503ac1da0ef07903b01e60f107703d41e00f407d83d81f00fa07c83f8201fff07e03dc20210307e83fc20a104081041820e10a0858420218109086844c21c10ffff8450220111089045823011908d046c23c11d08e047c244120092848c242124099049c25a13309604b826013109b064826813509bfffc3261900ca864432c1970cd86643281980cd067033a19f0d006783481a30d0868bffe1a50d4069834e1a90d506ac35e1ac0d686c43641ae0da86c03661b40db86d83701b90de06e83761bd0df07003861bf09c0707ffe1c50e1071038c1c80e387243961ce0e5073c3a01d10e607483a81cd0ea875bffe1d30ed076c3b01d90eb87703ba1df0f207883bc1e60f187943c01e10f387a43d01ea0f587b03dc1ed0f787c43e01f20f984bc3effff0fa07d83ea1fa0fd87e43fa1fc0fc07f840220010287fc406202102081840e208104882841ffff106082c422210106884841c214109885842a21810b886443421d10f086c43e223111088444a21c113089024c227fff88a044022911808b445422f11608b845623211988c446823511d08dc472238fff88f846c23b11f890047823d120890c484244122891848e24a124092c49224d128093049c25912909584a224f12989544b013cfff895c4b625412d09804b825e13089744c426313209944d026712f89984d226b136fffc4dc27113909a84d826f13809cc4e827513c89e04ec27713d89f44f427e1400a0c4f827f1408a0850c2851448a2c51028409d7ffc50e28c1450a3851e28d1480a485222941498a5452c29714c8a6853829814dfffc53c29d1500a8454829f1510a985462aa1558aa45502ac1568ab855e2b01588acc56a2b215b8ad05782b61600af457c2c115f84e7ffe2c31620b0858c2ca1628b1c5902c91660c886403211920c8c64a3261938ca4654328fff8cb065632e1968cbc6603311990cd066a3361998cdc67233b19e0ce068033d19d0d0468633e1a20d1c67e3421a28b2c277fff1a40d286983491a58d3468c34e1a80d4469e3521a98d506ac3551ac0d686ae359fff8d6c6b835d1b00d906bc3621b08d946c635f1b70d986d03691b38da86d836b1b68dbc6e03721b88dcc6ec3741bb8de059a13d1bd8dfbffe3751be8e046f437f1be0de47003831c40e0870c3841c28e2870e3891c58e3071bfff1c70e4c71e3911c80e487283951cb0e5c7303991cd0e7073639e1cf8e807443a31ce8e847483a51d30e9c7502d20a10eb7ffe3a91d58ea875e3ae1d80eb07623b21d98ed076a3bb1db0ee076e3b91dd0ef077bfff1df0f007863c11e20efc7843ca1e48f1878e3c51e40f3879e3cb1e68f447a43d01e60f4c7a83d51eb0f6c7b43d81688507ffe3de1eb8f647b83df1ee8f807c43e31f28f907c23e71f40f987d23f21f60fac7d43ed1f7fffc7e03f11f98fb87ec3f51fa0fe47fe3fa1fd8fe07f83fd1ff100c80440520010187ee404200902081240a2078b402804072087ffc81640e2061034824413208905082c41520d105c83241820e906c83841efff907c842420211909084a422214109884e42a21490ac85a42c21710bc86243221b10cc86843021d90e087243c21e91045a8144fff90f888043a22110fc888443222913488c44722611388a244f22a91408a645222b115c8a845b2581167ffe45822e12c89624b625992e09684b525c92dc97e4ba25d93009784c125e930897c4c4263130c86a2a508a93209924c5265931fffe4ca266133899a4d026893549a44d326b133c9a84d726d7ffc9b04e026c937c9bc4dc26d93749c24e327413889ca4e627393ac9c84e927513b89de4f127613dc9da4f027993d09e445d169850c9fc4f527cfffc9ec4f827d13f09f64ff27e9400a04501282140ca0a5062851423ffe5072859424a1850e2879444a245102899434a2851728a9460a2c51a28d9464a3851e28e9484a3e5252919480a485222300b60291fff22d14a0a5652629394a4a5852d29714a8a6053129914bca6a53429b14e0a7653329d14dc8c3fff29c94f0a7a53e2a21504a7e5422a0150ca8a5462a39520a9254b2a51530a9c54d2a79540aaa5512ad117c59e13ffff9558aa85522ac955caa65582ae156cabc55d2af9580ac25622b21594ac6566fff95a4ace56b2b415b4adc56f2b895c0ad85742b995a8ae45752bc15d8aee57a2bc95f8af657c2bf95f4b125832c116108c42d50a2fffcb105852c01618b025872c79628b1658d2c61654b205932c9165cb2258e2cc7ffcb2859a2cb1664b3659c2ce9678b3e5a02d09688b465a42d296a8b4c5a72d496a0b565ae2d696bcb645b02d616ccb6846516b0518b6a5b92db7ffcb6e5b82d896ecb7e5be2e296f0b845bd2e31700b925ba2e19707ffe5c42e51720b985cb2e6973cb9c5d12e91754ba65d42eb1740bbe5d72ee1778bba5e32f11790bc05e52f39798bc25e82320b5c28ffff2f497a8bda5ef2f597c4be05ec2f917d8bea5f42fb97ccc8464032197e0c83fff3239914c8c6443241924c9464b3271944c986523269940ca664f32a9958ca865932b9960cb665a32e9970cbe6602fd91ac5b614bfff9990cc265e331198ccd2665333199ccd066a33619accda66e33899c0cde67333919dfffe67533a19e0cf267633d19f8cf668033f99f4cf86893409a30d066823421a18d0a6873441a2cd1a68a34817e48cc2d90a49a50d246913479a4fffe6953471a64d3069734d9a58d4069a34e1a78d3e6a234efffcd426a63529a8cd4e6a43551aa4d506ad3559ab0d666b03571abcd626b435b1ac8d6a6b735c1ae4d766bf35e9b00bf446316d0528d83fff35f1b08d746c435e1b14d8c6c33651b30d926c83639b40d9a6cf3689b2fffe6d23699b38dac6d436a9b68dae6d836c9b6cdba6de36e1b84dbe6e23701b94dc66e43739b98dd06e93751bb8dd65fe2338b7829dfff3761bc4dda6ef3791bccde06f637b9bd0dea6f837e9bf8df46f937e1bfcdf7fff3819c00e047013861c18e087073841c28e0a70b3869c24e227123871c3ce2671638c9c40e2a71438d1c6ce2e71c2fe11a85b814c38f1c74e407183909c7ce467223927ffce4c7253939ca8e5072c3969ca4e6072b398fffce5c7353991cd0e667383979cf8e7273a39b1cece6e73d39e1cfce827453a01d08e887433a59d1ce8c7493a417fc8d02df0a79d2bffe74d3a71d40e9874f3aa1d44ea67563a91d60eb67593ad1d70eba75f3af7ffcec67603b21d98eca7623b39db0ede76d3b81db8ee27733ba9dd8eee7743b91de0ef277b3be9df0efe77a3c01e08c0246c1708544f03fff3c21e0cf0e7853c41e18fa07d13e91e28fa67d43ea9f58fae7d83ed1f67ffe78b3c61f78fb67dd3f01f70fc67df3f21f84fca7e23f39fa0fcc7e93f51fb0fda7eb3f79fb8fea7f03f91fdcf126002348b802a07f13f9fffcfe87fa3fc1fecfec7fd4009fe50087fe3fe1ffd00e805400200d011fff401201901a809407a02901c80b4062041024811409a05102a81740d205903281840e206d03a81f40f208104278e30591ec5d615b414fffd04682c411209104a826414209d05482d41720ad06682f41820c5064834fffa0dd06c83541ca0e107483d41e20ed07c83f4202109082846422a10d088849423a12d09c84842621350a084a3c818208f02e80ac213d0a285342a7ffd0aa85b42b21650b885242ba1610b485d42f21810be861431fffd0c4864432a19d0cc86843521a50d686c436a1bd0dc872439a1c10e287443aa1e10ec87743ca1e90f687c43f9e3cc0846e17205510fa87efffa201106882442a20510c889444221d11488c442223911a88b4482247ffe89244a223d12689744c225512c89944d226d13a89f452a27114089e45122851468a6453a2911528a845522b8f286052380b942abfff45622b51628ab457a2c11648b345c22d116a8b645ca2dd1748bc45da2f517c8c14607ffd17e8c2462a31d1888c346423191928cb465233919a8d2469a33119e8d146823511aa8d646ba3651b879130311d85cc156fffa36d1ba8d823a23791be8e146d23811cc8e2474a38d1c88e547423a91d88eefff91d51d68f0476a3c51de8ff47923d11e68fc48123f51ec8fe480a40120a903482242120c90d484a44120e90b3ca981c8ee2e70abfffd224915488a4652c09134b0a58d2ca9624b3259d2d89644b525a52d69684b77ffd2de96d4b825c92ee9734bb25d12ea9784bca5f12f697e4bd25f52fe9804c0a6093089834c3a62530c9884851e58c124791748567ffe9144c7262931698c4c7a6353229904c9264d32a9974cb26513349984cda677ffe9164ce267d34099e4d0a6893469a44d5a69d34a9ae4d326c13529ac4d426a935e9b24d8a6cd3689b64dc245cf3860c23e0bb02b89b54dba6e53769ba4dfa6f3ffe9be4dea70d3849c04e227153949c74e32725391fff4e5a7593989cd4e727413a29d24eca7513a69cf4eba7613b69da4ee27753c89e04ef277d3c69e14f1279523c79830511e85d415afffa7993ce9e84f527ad3d89ef4f6a7c13e69ee4f8a7d13e49f64faa7dd3f49f8fffa7e5402a004fda7fd3f89fe5032809406a04502a81d410a09506283d41aa105052839426a1250a285542c9183cb98348fa2ed0aea85fffea1850591bd434a1950ea86d43ca1c50fa88d442a225132881448a29513fffd450a2c238a8a945aa2f51728ad460a33518a8c9468a3551b28e146ea3a51e28ed47aa3e51fa901482a4248d1e64c1c47e1770579237fff521a91948aa4a524291d488a49525a9414a2a5252629594a6a5552a2963ffe92052ba9654b8a5a52f297d4baa6253229814cea6353329954d0a6a534a9b14dca6b537a9b54e0a73538a494f3460f23f8bbc2bffff53924914f2a7a53c29ed4faa7c5402a455e0a8c547aa414fea8d578abd95e4af3fffaa39238af75432be15e8afb57cabe95eaafd57e2bfd600b0457f2c15602b06584ac21614b07585aa4924c79e30812005e01605867ffd61ab0e58aac4561eb10589ac65630b1258d2c79644b1458fac6d63ab2558e2c8fffeb215902c91650b2c593aca564cb2f5992cb9660b2d598acd1666b3659aacdd670b3959d2cf15269283ce98449022f10b0fffd67a79b59dad01682b425a22d0d68ab475a4ad2968cb485a6ad2d6a0b4e5a67ffd6a2b555a7ad596b07555acad5d6b6b5c5aa2d696bab605afada56bcb615b12d956d4b635b22db56d0a954939e7cc2c48617b0599528a7efffaa09508a9654baa694b6a9854caa71536aa0550aa89546aa4552aa9bffeaa7554aaa153aa8353a298549aa39512a8453fa9e94eaa70535a9994c2a5c56d6b705b62dc96dcb71555a4a8f4061b2458bec2d7fff494aaa96deb735ba2dd96eab795bbade16fcb7c5c02df56feb815c3ae0970ab84496fffd558b835c42e2d712b8d5c32e41714b925c62e4572ab985c9ae59728b975ccae6973ab9f5cdaabd2587a1309920c5e616355aae83ffeba15cf2e71748ba65d42e9d74aba95d52ead75abac5d72ebd760bb25d9aadbffebb15daaee1768bba5dcaef5786bbf5ddaef1780bc25df2f1178abc65e0af2178ebc95e6af3956892f3d118489042f20b124c3ffebd23d1af3d798bd15e82f4d7a8bd85ebaf757aabd95eb2f817b6be15f27ffcf56be25f524cd7cabe35f42f997d2bec5f6afad7dcbe75fa2fd57eebf05fb2fe17f6bf960e2ff57fcab84989e90c2848417a0593ffeab75fd3085840c0160eb20583ec82641b079848c806433221908c85643b22fffec8a647b23153ec89646b24191cc94649324592ac9664c326592ec9a64db27593cc9c650b281944c2255ca4e0f506182440be02d1fff654b291946ca664fb2a994aca865632ad95acae65832c596acb2659b2d195ecb7fffb2e196ccba65cb2f197ccbd6603305984cbf662b30d988cc765db29d926cc6664b321994ccb612aaf525c7a630c92245f2169527fffd502ccd542b34199eccc66733499a6cd166bb3599a8cd566d33619b2cdc55d337d9b6aae66efffd9c0cde52733859c6ce267333919d2ce5673b3b59d0ceb67633a99dccef6782fbd50e8f73b417608902b80942b07ffec2867a33c59eacf2679b3d99eecf867cb3ed9fccff67e33e9a0ecfd680b403ffeabe681340d846d046833421a0ad09687342da1ad0c685343da22d1368a3449a30d1968bb441860abc4959eb4c3a48d17e85b7ffec316193459a3ad1568e346da34d1e690b481a4ed1f6913491a4ad28691b49bffec3361a34ada52d2a69634b9a5ad30698b4bda64d3369a34d5a6ed3969c34eda78d3669fb4f5a7cc45561a4e4f5261f2478bfc2dffff558b501a82d426a2350da74d466a3b515a94d4b6a43525a98d4e6a8b535aa0d5355db53fffed526aa355daacd596aab561ab8d5d6ad3579ac2d5b6afb591ac4d636b43595ac0d6761aaacd24679330191cc5c6153fffb599aded6b6b4b5b1adad6e6b535c5ae4d706bab5cdaecd746bbb5e9af0d796bdfffdaf8d7d6bf35fdb00d826c0b60db0cd846c3b615b14d8b6c6b625b10d906c7b639b18d926c8b11157e9323d2985490a2f50b2a4d7ffed936cab661b36d9c6cd3679b3adac6cfb665b60dad6d7b6c5b64e116d07ffdb5c9347083859c24e1470bb84dc32e1870d3855c36e1c70f387dc3ae20712388dc42e2871336cd88eac049b1eb0c3848c17e05b3ffeac261336d5c52bda6dd389dc4ae2e71538b5c5ee2b71838c5c58e3271a38cfffeac45ee36d1858da271ab8e1c6ee3d71cb8fdc74e3b71f38f1c86e407213911c82e457233925b6cc37562a4f4f5e62c24e0c302f9fff56336edc8ee48727b92dca4e4c7283951ca2e537273969c9ae5972ab959cb0ac9fffb705caee5b72e3975cc0e6272fb9a1cc2e66731b991ccee6a734b9b5ccae70735b9b1cdcdb76232b292747aa30d12285f416afffb9bd800e7173b39cdceae7473c39ddcf2e7e73d39f5cf6e7f7403a0dcf91307427ffdd02e82742b00dd10e89743ba29d16e907463a39d1ae918993a59d29135749c511d1ee926e1b13559693f3d818809203000b87ffd852bfc6e03709d2adb874bba65d3ce9874eba6dd38ea374fba85d44ea47507ffd7fec4a6e236e5b8aea57533a9dd50eaa754bab1d5aeab757bac9d6eeb4758bad628ceb0759b719892ac84a01ec4c4249118085c5b7ffff6de3ae1d6ceb975d3af1d76ebf75ebaf9d82ec57603b19d8eeca7643b25b8eec4765bb33ffeecf6ca3b35da4ece7683b45da8ed376abb5ddb4ed876ebb65db916f76dbb85b7cc2754f2438efc5ee22f0b3827dfff6e43b89dbeee07723b79dcaee8773bb8ddd2ee6775bbc5dd91478a63bca2b4ef4fffbbb5ddceef77bb659de6ef077abbd9df4ef977c3bede03149899c52e26ef008afbbf1dfadd46242b512887b43121250608174fffb72de04f07781bc15e08f0678444c5e131388ac3c2e2baf0a8adc581e1916efffbc51bb2f0d89dbc55e1cf1978bc53e27516c8a2c5b62e31818b845662911348b9c601f40f186e7312d59a93b3df18b893c30e0bf7ffde52f414863c71f44fa17d1be91f4afa78c1c5d9f4d1857d4c6ae3051948d47ffdf50faa7d5a43df6af1e7da3eb9f6cfb77dc3eea3331958c245ca2b914a89b457a354fbb78eb76186cad04a71efcc5e49f18785fde21fff62cb17db7afb96eb3c59f78fbd7e43ef9f7efcb7e4bf31f94fdc7e6bf79805fff6ebb0e1b94f287e73cadf9efe07e83f49fa2fe37efbf91fcafd37e0beb62f11747eebcf1bd0c58569a504f666232498c0c2e7fff78d29d5e40fe17eabf99fc4f1f7f8bfc1fe4fe77fac5de05b13c8b1461a32dfff7953cf9facfc279629d9fe6ff47fb401233702c7fcc019fef17b8b1c54227f1888d4c015e7addb6152b7529a7bd316927461a17dfffbcfde86f4861cbd01ff0ffd7ff3d09ff502f8b23fee29d18a8c646b65d31d178dfffde8ac3a7a33cb5e8900a804c0220651d4803c02e01918d8bcc5962a313d8cbc74a05cf476eab16959893c3da989492a3050bafffd876ddd6ed3779e43031761c0ce27d1af8de470e2731c18e046fe37d1bd9107ffd878de06e4c035b42f4b807404601f1d0798bd3635d1988c3c5d62c314d8a0470a3cb0407a837718b8ad14a29f00c604a01880603ffec2b6f5b742034adc80cc0d2036f238a9454e3411678c4c63e33d19c96acb03ffead5626374e038da57a5406208301d8cfc74e03d0308b446422f91e68aa4b1233b1e882a3cbdbd2c5b5702530f786312508c44302efffffbcc1e22f0f7913cb9ea2f337993d51e92f4c7a9bd55eacf527b23d95ef1fff7acbd71eaef4e79c3c99e24efe7753b59d84eae74d3a19ce4e5e72538d9c451e48f3c0e5f1adfd62eab792a07c131912886241823e17ffd23f0426e63c96040f58821c11208b1b08d6466a3ab1d68ecc7623b71d7fffb7a9ecc9218239d85eb704a823459a3d50578e2c6c634518e8bd476a5af2c196c47720b0f916fe31415c294f3e198cc9463130c1fffdeceddf7b53da609304d7b4417e0ad05d82441660ab06b82d416e0d50698347ffded8de57af3dba0fb05e789c1be0d906082640d603f0107fe3fa1fa8fc07d64b523d706d7bcb7fd8c0adf4a91f18c6c4a618b0619c029517b6fffe06cdfe81c40ea06f1b48d946ce3711a18dacbae3d31b6961cba3ffedec6f0bdea0fc8f5810c1ba0e11f18f648323f51ed8fc488a5d92ea96b4b0a625234840be31c00c61571a558f926392548c64313fff7c74049ed71a3841c13a0f8f6f8dbc71a38f1c88e5472650d2fc98a4c96621fff7bdbdc60e307379ac1fe1251de8ff489a47520e91b497a5fb2fe9774b6a58d3169254201f20e02616ab892a67c431a12906281846d27ffde690728e2369a10d1dd825c7e63dd1f38fdcc0a3fb30097fccea62332481237c1bc4f7d8417ffe14b1cb8ffc8364252219244a1664f313980cbb65b32c599348d614ef366d3b0115108fa3b517688942ba0953e3ffff0848d2477e3e11f48fe480e40320290048124c5211908483e55d25d92e7ffdf0128885c4982493238912484e40b1f58f0c7363731a58c5c5f62d31558a0cce65610907c9380d882ae44aa1f14c6a4a518a8617ffef737bac171bc71f2830bdc23c11ef903481e447328994cd926c733c9b0cd81f28dedfffbe06410f37831425246f2ac92fc92e44f3389954c5660b2f196ecb266cb2848523dd1bcec4e563a4dcf4e6172438bdc2cef4f567fffdbe6def7f53fa60e90758444216115093848c2561a10cf84d4336198ae5fffb811ba2f9585d429a12d08983cc1960a303d812c056002fed7ecbf15f633629454339ef8dee62f2b3927c7ae30f12385fc16efffc2e5ebf0bb8e63dca413215843c85a633225914ccfa65b3509a7cd3a69b34c814fffdeecf5a85442f242923c9144ad24993669464d026593189824bc25b92c89aa49921a6f826f931895a49423d918889243020b93ddffff08d6f2381604d09783b408e0450fd85ec2aa1f50f987c43de1ed0f587a7ffdefede66e7c34617f0a984c422e0ef063827c0ee04f0137ffbfadfaefc37d7ccee50f0fb7c9b8198a2ae84ac1f20c704a818c0623ffedaa47c4301e7524d860c93a4572509a0cdf249f35299ecde26ab3769a8cdd12aadf58693dfa513fff85648e64332b1930cd9e6a733f995cc5e6072ef96dcb1e6f325185f3ce5b52bf1544a3e4ed25d92248ae4252f83fffc2855cd0b384f427615709b86b42661890d9856c4362190d58854352211fff7c2c3f15610d786442be13908c83c41920a103c8144052000fec7ec3f11f61375956c425f2ce0961f2ba52b27ce31f12b863c18efffc36a45510090db14a45f26387fc99a6f73a49d1cda67433a09cfce7a73b39c87f7ffd8a70d8945c31e32323b90ecace6fd3689ab4d0a65d31a9834bca5bd2ca9d2c9a621ef876fbb1955ae9473db989c92e3070bbfffe15d0b079248724350b190c485e7253779c84e3e6f538d9c64e2e7153899c43e6620711086dca464a9fff916cea65733819b54d6668b33198ecc265eb2e1966ce564830b5793b65d80aa774739d5cb8e437153845fffea8a60cb06182ec1660ab051826c12608b04181ec0e606b031816c0a604b0215dcc6462b30fd85dfff6032fc97bcbca5db2e8971cb7a5b32d4967cb2a58b2c0a71d2568613cedb56c1a545a3eced65db2258aec25728d880ca5616926bfffcdb651d0c39d14f367993cb9e54f267913c79e34f167890b2fffc40a4592688634abe4813a89c8ce026d93589a24cc263930897a4b825993d0948442df08df4631ab5928c7b6313125860c17684fc37620bfff949ca4a843394947ce9a83b41ca0dd06a833418a0bd05a82b414fffc2822090dc94a495e7a72439d5ce5e70736f9adcd1e66731f985cbde5c72cfa0f4aca21cf9a70431015d495a3e518e895431a0c53e61c15fff9184fee56b3d19fc494e79d37d9fa4fce7e53f19f84fbe7dd3ed9f67ffdbe34227c349964a53d291eceaa72d3829b74d6a68d33298f4c2a5ed2e29674fd656d1117ceb8358aaaed4ae9f34c7a4ad18e8635ec1fff91748fa77f3be9decef247f3ba9dccee276f3b69daced27673b29d8cec2575fffa12bd867ed2589eac8c675b3999c2cdc66bb34999acc8661b2f9972cb467832448893e21becc6656c2520f7062824c0c202f12594af4fa5b513e79f34f967c9fff9f14f867c13df9ef4f767b93db9ed4f667b1fff4a1d07e4cf3f76d1cf3e7773a79c9cdfe6d73579a1ccbe637307979cb7e5973e395bc44df2ee07627ab9d2ae7c731b929c62e187fffc45648b26c953c90a54b2a4951ca8a5432a094fca7a53b29c94dca6a53329895efffe52f0c9936c96e48f23390fc82e3ef1e38e7c6ee34f1938bfc5ae2af1439fecaa6232f896fcb1a55b29493dc98a49323090bcfffd8fcc7d62a319d8f4c7963c31dd8ecc7563a31cd8e4c7163831bd8dcc6d6367ffd8d0c57621b0bd836c075f9af7d796bb75d1ae3d6f6b675a9acfd656b17581d08e5771177cdb82d8f6aeb4ad9f2cc764ab18d862dec7fff878c3c21df0ee862c3b21d70ea874c3a21cf0e6872c3921c70e2870c381f3d1168837ffe1bd0ca85b428a11d07a833414a07d02a80b4009fdcfda7e33eca7f3255876bd75b9ac3d556a474f1a5fd2368b7429bfff935504655140f9fd503681940ba055026811407a035016809403a0150068012b8fffd0824df3ff9f5cf5e7873af9cdce1e6e735f9a5ccde64730f97dcb9e5a7413955c451f16dfb635ab6d2967bb315926c61617ba13fffe872df8a1bd0da86b434a19d0ca863430a17d0ba85b42ca15d0aa8534287077ffe84d40e9ff4faa7ad3c29d74e6a70d3729af4d2a66d3229874bea5cd2d2a1d4a9a234f8a6fd31a95b494a3dd18a893430a0bd4a0ffff28194049fe4fd27d93e49ee4f527993c49de4ed27593a49ce4e52719384afa555296fffc9ba4b5246919487a4151f68f1473a3751a68c945fa2d51568a1504a5050f27b13749884ab24911e48c04472171054a87744ea26fffe89744aa24d12288f446a22d112887442a20d10287f43ea1ed0f3fff438a1250427f93e89ea4f027593989c24dc26b934899a4c826192f89724b428992bc88c3e71c18c7c5762570f9863c2560c70319fff89744b625912b89544a62511278934496249123891448624111f88f4476239fff88dc41e1e70df865c2de14708f83dc19e0a703f815c05e006fef7edbf1df6744f95fc4bdf3ee0f63fabbd2be7cf31f92bc63e18f
open Friedland.Binary.PivotSteps
def mask := geometric 5200 5406
def z0 : State := (groupRows 5200 53 (row 13 20 20 P) 102 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 5200 mask 67 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 5200 mask 67 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 5200 mask 68 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 5200 mask 68 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 5200 mask 69 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 5200 mask 69 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 5200 mask 69 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 5200 mask 69 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 5200 mask 70 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 5200 mask 70 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 5200 mask 71 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 5200 mask 71 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 5200 mask 72 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 5200 mask 72 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 5200 mask 73 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 5200 mask 73 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 5200 mask 75 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 5200 mask 75 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 5200 mask 76 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 5200 mask 76 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 5200 mask 77 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 5200 mask 77 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 5200 mask 78 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 5200 mask 78 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 5200 mask 80 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 5200 mask 80 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 5200 mask 81 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 5200 mask 81 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 5200 mask 83 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 5200 mask 83 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 5200 mask 84 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 5200 mask 84 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 5200 mask 86 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 5200 mask 86 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 5200 mask 88 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 5200 mask 88 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 5200 mask 90 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 5200 mask 90 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 5200 mask 92 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 5200 mask 92 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 5200 mask 94 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 5200 mask 94 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 5200 mask 96 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 5200 mask 96 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 5200 mask 99 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 5200 mask 99 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 5200 mask 102 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 5200 mask 102 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 5200 mask 105 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 5200 mask 105 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 5200 mask 108 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 5200 mask 108 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 5200 mask 111 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 5200 mask 111 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 5200 mask 115 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 5200 mask 115 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 5200 mask 120 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 5200 mask 120 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 5200 mask 125 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 5200 mask 125 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 5200 mask 130 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 5200 mask 130 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 5200 mask 137 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 5200 mask 137 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 5200 mask 144 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 5200 mask 144 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 5200 mask 153 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 5200 mask 153 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 5200 mask 164 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 5200 mask 164 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 5200 mask 177 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 5200 mask 177 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 5200 mask 193 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 5200 mask 193 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 5200 mask 216 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 5200 mask 216 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 5200 mask 247 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 5200 mask 247 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 5200 mask 298 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 5200 mask 298 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 5200 mask 394 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 5200 mask 394 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 5200 mask 528 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 5200 mask 528 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 5200 mask 1 z42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 20 20 102 P 5406 ops=true :=
  PivotSteps.verify_of_pass 13 20 20 102 P 5406 ops (by decide) (by decide)
    (PivotSteps.append 5200 mask 67 5339 z0 z1 step0 (PivotSteps.append 5200 mask 68 5271 z1 z2 step1 (PivotSteps.append 5200 mask 69 5202 z2 z3 step2 (PivotSteps.append 5200 mask 69 5133 z3 z4 step3 (PivotSteps.append 5200 mask 70 5063 z4 z5 step4 (PivotSteps.append 5200 mask 71 4992 z5 z6 step5 (PivotSteps.append 5200 mask 72 4920 z6 z7 step6 (PivotSteps.append 5200 mask 73 4847 z7 z8 step7 (PivotSteps.append 5200 mask 75 4772 z8 z9 step8 (PivotSteps.append 5200 mask 76 4696 z9 z10 step9 (PivotSteps.append 5200 mask 77 4619 z10 z11 step10 (PivotSteps.append 5200 mask 78 4541 z11 z12 step11 (PivotSteps.append 5200 mask 80 4461 z12 z13 step12 (PivotSteps.append 5200 mask 81 4380 z13 z14 step13 (PivotSteps.append 5200 mask 83 4297 z14 z15 step14 (PivotSteps.append 5200 mask 84 4213 z15 z16 step15 (PivotSteps.append 5200 mask 86 4127 z16 z17 step16 (PivotSteps.append 5200 mask 88 4039 z17 z18 step17 (PivotSteps.append 5200 mask 90 3949 z18 z19 step18 (PivotSteps.append 5200 mask 92 3857 z19 z20 step19 (PivotSteps.append 5200 mask 94 3763 z20 z21 step20 (PivotSteps.append 5200 mask 96 3667 z21 z22 step21 (PivotSteps.append 5200 mask 99 3568 z22 z23 step22 (PivotSteps.append 5200 mask 102 3466 z23 z24 step23 (PivotSteps.append 5200 mask 105 3361 z24 z25 step24 (PivotSteps.append 5200 mask 108 3253 z25 z26 step25 (PivotSteps.append 5200 mask 111 3142 z26 z27 step26 (PivotSteps.append 5200 mask 115 3027 z27 z28 step27 (PivotSteps.append 5200 mask 120 2907 z28 z29 step28 (PivotSteps.append 5200 mask 125 2782 z29 z30 step29 (PivotSteps.append 5200 mask 130 2652 z30 z31 step30 (PivotSteps.append 5200 mask 137 2515 z31 z32 step31 (PivotSteps.append 5200 mask 144 2371 z32 z33 step32 (PivotSteps.append 5200 mask 153 2218 z33 z34 step33 (PivotSteps.append 5200 mask 164 2054 z34 z35 step34 (PivotSteps.append 5200 mask 177 1877 z35 z36 step35 (PivotSteps.append 5200 mask 193 1684 z36 z37 step36 (PivotSteps.append 5200 mask 216 1468 z37 z38 step37 (PivotSteps.append 5200 mask 247 1221 z38 z39 step38 (PivotSteps.append 5200 mask 298 923 z39 z40 step39 (PivotSteps.append 5200 mask 394 529 z40 z41 step40 (PivotSteps.append 5200 mask 528 1 z41 z42 step41 lastStep))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex5200

namespace Friedland.Binary.Ex4800
def P : Array Point := #[(551,596854,888599),(3287,800876,66173),(1045,123647,519502),(3117,471326,495186),(2669,398056,827037),(860,98419,511555),(117,936711,876364),(1597,453790,636945),(3123,804424,2209),(2851,467023,279268),(2956,840776,239875),(2422,991189,107193),(3693,332850,32076),(92,26682,681099),(2218,9653,984770),(3610,399722,719831),(888,1016113,442622),(2974,30452,553260),(909,800799,459159),(3847,519897,579716),(955,362494,242082),(2773,229409,797912),(1883,998501,303859),(3795,22534,436397),(3431,960779,583485),(3778,673495,104858),(762,659925,1040758),(2965,901720,310788),(496,779246,348857),(3669,756532,1020529),(2914,525127,981930),(3962,442612,532381),(3400,954399,702867),(778,318105,297963),(2407,1020738,925347),(2046,887303,986620),(2070,412462,617614),(3496,36203,503555),(995,779859,836139),(1656,434440,697035),(709,384958,575458),(3616,737192,813525),(2763,774076,392905),(355,460285,696001),(2083,113175,816257),(671,546244,880754),(1611,388522,513481),(3002,31012,492118),(179,323517,737550),(3475,1030948,644676),(2430,606262,412720),(2651,178625,176784),(2058,237962,1029782),(51,807953,209209),(2211,964781,902080),(2246,243455,424102),(2105,360528,998735),(3472,605862,370435),(1881,953948,282360),(2701,574616,638525),(3921,764832,5987),(1572,821723,898577),(3361,1001020,929227),(3844,776475,537396),(3315,135528,543874),(3185,588627,215467),(1746,995853,58850),(1971,912272,382454),(2335,581332,209547),(3855,529238,433482),(1987,852861,374122),(1698,362890,1662),(2206,566346,653777),(3222,642203,347223),(1877,628994,29334),(3296,240759,666235),(726,577510,612852),(741,902834,96052),(3271,577796,835818),(3487,856097,976172),(1046,34036,882634),(3865,705811,73876),(341,910246,17502),(1856,15268,790779),(3095,294857,261682),(1101,114808,836017),(2560,193578,361154),(1190,72893,175606),(654,267614,552999),(3900,176313,688555),(1118,679690,746157),(1207,476790,736757),(1319,520612,496785),(468,24783,327161),(1584,360021,441366),(3262,197174,270974)]
def ops : ℕ := 0x17ffc012000000800c008005003802000c00a005803001a00e008003c02201200a004fffe01600c805402e01a00c006c03801d00f007c044023010009004a02701480ac04202801300a805802d01980b8060031017fffc06403701a00d406c03b01c00e807203d02100f007e040020810c08804801f7ffc08c047024812809a045025813009e04e02801440a805202981540ac05a02b81600b205b02e81780b805f03081800c40630327ffc0cc06503481a00d406703581b40e007103601bc0e406e03a01d40e607603b81e00f207c03efffc0f407f04001ec0fc0820408218106084042822810e08c044024811208f045823411c090049824412a09704b7ffc13209404c026813809d04d827c14009e05102841480a305282a014c0a9053fffc1540ab05602b415e0ae05882cc1600b405a82d81640b905b82e81760b805e02fc17c0c105e831c1840c306283201800c4fff83181940c906703341a40cf06583301a00d106983501b00da06a83581ba0d706cfffc1bc0df06e036c1c00e407083881c60e607683941ce0e907403a81e40ef07603b81d60f107803d81e60f507b83e01f80f4fff83e41fe0fa08003f81fa0fb081040420610a0830414208107084842c210111fff843821810f0880434224119089846c22c11408e047423411808f047c242120091848824a124093849825a12f09604b8260131fff84cc26413509b04d026e13a09c84e02781910c986683201920cb06543281980ce065fffe1990cd867433e19e0d006843441a40d1869434c1a70d686a03521ab0d506b035c1b30d906bc3621b70da06f036013bfff86d43701b60dd06fc3761b90df070037a1c10e2070c3841c60e387143941c80e4fffc3a21cb0e7073039a1d00e9073c3a61d40ea875c3b01d90ed076c3ba1df0eb07783c01e20f0878c3ca1dc0f307903d413d0f4079fffe1e90f607ac3da1ef0f907b83e01f10fa87d03e61f70fb07e03f21fb0fe87e83fdfff0ff88043f8202101881c4082001050818410205104883041a210105883841e211109085c42a21310a088442c14210cfffc43621a10e087844021810f888c43a22511208a444c22211388a845822b11688a3ffe22f11808cc46822e11908d446223a11b08e447623711c08f447e23c11f0900484241121891848824b124891449a141fff891c49424c12789404a424812c89384ac25112989504be25712a89604b425b12f09744b9fff13009884c626613289844c826713409b84d226b13689bc4e427113509b04e627013a09d44ec27913d89dc4f014013d09f7ffe27c13f0a0050227f1410a0c50828a1438a1450c2881448a3451c28f145fffc5182901488a5052429314b8a5853229514c0a6853629d14e0a785402a114f8a8c5442a91540a985482aa1560aac55a144fff8ac055c2af1588ac85662b615e8adc57e2b415e0af856a2c21600b105822c31648c9458c2c81900b17ffe2c71920c8464e3221940c8c65232a1960cac64c32d1980cb865e3311990ccc66a33a19c8cd054a11519b0ce066e33b19e7ffc67a3421a00cfc67c3441a08d146863471a48d1869034bfff8d3069a34a1a70d3c6a23521aa0d546a63501ab0d5c6b035a1ae8d6c6b235f1ae0d786c03641b10d846c63661b28da05961431b38da46d5fff1b58db86de36c1b68dc46e03721ba8dcc6ec3741bd8ddc6f8378fff8e006f237a1bf0dfc6fa3831c08e087083851c30e1c71038c1c48e2c7143901c68e3c72238e1ca0e587263971c90e54598148fff8b2873239c1cd0e6073c3a01cd8ea073e3a31d10e7474a3a11d20e987523a71d58ea875a2cdfff8eb075e3ae1d80ec47663b21da8ed076c3b71dd8ee477c3ba1dc0ef077a3c01e20efc7863c61e08f1459e13ffff8f087923c81e50f2c79c3cc1e68f1c7a03cf1e88f487aa3d71ea0f587b03d9fff8f4c7b83db1f00f687bc3df1ee8f847c43e31f30fa47c83eb1f60f947ce3ed1f40fa87e03f21f88fbc7dc3f81fa0fd85a0145fff8fe47e63f71fa8fec7f83fd1ff0fe87fe40220090008064042039014814406fff9024818408208903881a40f20a104882040b209905482c41720c106483841d20d107c836420210908884842520f109c5a41462119098853fff21610ac85042a21690b886042f21910d486843121990e0874439fff90d887643f21e910488044321e111487c442222113089a44f229914088e44622711488a245522b91508ac45922c11685a8147fff916c8c045c22e91848be46823191948c446423312d096446725892cc96e4b5fff92d89604b825c92f09744bf25d92f49824c225f13009884c5265930c98e4c6264132499e4ca266933099c4d026a11ac5b614bfff93449ac4d526993649b04d726e936c9a44da26e13809bc4df27113849ce4e32729393ffe4e627413ac9de4ea27813a49dc4ed27993c89e24ec27b13d09ee4f527c93ec9f04fa27e93f09fc50127f91a45aa1492801408a0650a2837ffca085052849434a165082839430a1e5112871440a24514fff9454a2651728b1460a3251e28d1474a3851f28d948ca425202911490a4a52a293149ca5052c29494aca5a53029711a85a214a298fffca5e53229994d4a6c53429b94e0a7253d29d94f0a7453e29f9500a86541fff9510a8c5422a29524a945472a41534a9654e2a6153caa85502a91544aac5532aa9564ab45572ae9578ab65602ac11b85a614efff9570abe5622b0958cac85652b315a4ace5682b515b0ade56b2b895b8ae0574fff95b4ae65722bb95d8af25752bd95e0afa57a2be15f8b005812c115fcb0a5832c39618b0858b2c41624b1a58a2c711b05ac14c2c6163cb225902c9164cb285962cbfffcb2a5982cc9678b3659c2cd1684b4459d2cffffcb485a32d31694b4e5a02d416a8b5a5ac2d716a4b5e5ab2d816c4b645b42db16ccb6a5b72dc16e4b745bc2de91bc5ae14f2dffffcb825be2e016ecb845c62e41710b865ca2e49730b965cd2e79738ba85d0fff974cba45d62eb9754bb85dd2ef177cbc05e32f09788bc85e72f29798bd05ea2f617a4bd65f12f817bcbda5f22f991c45b41512fa7ffcbea5f62fb97e8bf06403219914c82646321191cc8864a3241924c9864bfff97ecbf864f3271940ca46543269944cac65332c1964cb465532b996ccb865d32f9988ccc65e3301984cce6642fc91c05b2150334198fffe66533519accd266c33699bcce067133999c8cec66e33a99dcce8678fff99e8cf267e33d99f0d0067d33f9a08d0e6813419a14d086883431a24d1468b3461a38d1a68f3489a4cd2a6902ff11ec5b015b3497ffcd2869734c1a58d3269b34d1a78d3a69c3509a7cd406a23519aa8d486a5fff9a98d5a6a73561aa0d526ab3581abcd5c6b13591ad0d6e6b535c9accd706bb35e1af4d6c6c035f1b0cd7e6c230011e05b81583621b04d746c5fff9b1cd926c63641b2cd986cf3671b34d946d03689b48dac6d3fff9b54da86d736c9b60db46dc36d9b78dc06e136f9b74dc46e33741b94dc86e63739ba4dd46ec3781bb4dd66f12ff91d05bc15437a9bbbffe6ef3799bd0de46f737c1bd8df66f937d1bf0e0070137e9c08dfc6fffff9c14e067063849c1ce087083859c28e187153871c34e1e7103891c58e2271338a1c60e2e71938e9c68e3c71b30211d45c0155fff9c70e3e7203911c84e4a7233921c98e547283939ca4e5a72b3989cb0e5c7303991ccfffe73439a9ce4e5e73739c1cd8e7673c39d1cf4e8873f3a09cf8e847463a19d14e8e7403a51d20e9c74930091d85cc156fff9d3ce9a74b1721d30ea27563aa9d40ea87533ac1d64eb875b3a91d68eba75ffff8b94ec075e3b09d88ec87633b61db8ecc76d3b91dbcee07713bc9dcceee7763ba1de0eea77a3c01df4ef678130291dc5ce157fff9e08f0c7853c19f40f127d13e99f54fa47d63eb9f70fa87da3ec9f6cfb07defff9f7cfba7e03f11f9cfc67e63f21f94fd07e93f61facfdc7ea3f69fbcfe07f13f91fd0fe67f73fc9fd8ff078830311e45d0159fff9e10ffc7fa3fd9ff0ffe7fd400a001004803402a01d00c804405202101680dfff9e2d01880f4082039022812409a05103681740aa07902c82040ca07103081a40fa089042823412209905078730611f05d615c412a09d05282b41520bd059fff41720b506683241820d106a83a41ba0d9072838fffa0ed08c83c41ea0f9080841421212508884341fa11d09084b425213109a854428213909e853428a1490aa78e30411e85d415afffa1590ae85842d216d0b885f42ea1810c685e430a1910c4866432a19d0d4868fffa1a50e2870435a1bd0d886e43b21c90e687443aa1dd0f087943e21fd0fa88043d21f9106882442221510c79030391f45da15d443fffd11087b16fa22911288d445a23911888f449a2451248964482251132897fffa2611382e144d227513e89e44da2811468a1451229114a8a6454229d1548ac455a2b515c8af45822c516478a30491f85d815e1777ffd1668b645aa2e91708b745a22e51768c0460a3091788c6461a3151888c8fff8ba518e8c9466232919c8cf466a3491a88d046ba34d1ac8d546c23691b28dc46f236d1be8dd470238d1c279530511fc5de15ffffa388f288e947523a11d68ed47623c120296047e23fd2008ef47ea5852cc9624b1fffd1fc78c4b3a3d92d09644b5a5a52d49654b6a5b12de9704ba25b92ea9714bb25e52f097a4bba5ed20479630712005e01604be7ffd2fa97e4c2a6052fe9804c1a6253109824c526393249844c7a62d31a9954c6264fffe9914c8265133099c4cba66532c99f4d1267934099d4d0a6913469a64d2a69d3509a94d526b120679830692045e2161fffa6b4c169ab4d826c53649b44d9a6d536e9b94dd26d93709bd4dda70137c9bcfffa70538a9bf4e32720b8a9c94e3a72d3989c44e527353a09cf4eca7393a29d24eaa7693a69d44eea76120a79730792185ec16648223bbffe8f247a241920e90a465a42121290c485a441222912489a45122a916fffa45d232918486a3cd1c88d145ea2a512a881436a16508a83140ea024fea7e14eda7813b89e24ef278523679a308122c5f616bfff9e652349df4f1a7913cc9e54f4a79d3d09ee4f627c13da9ef4f8a7dd3e49f54fa1e77ffe91c4f9a7e13f69f94fea7d94009fa50127f1402a05504280d40ca04503a825414a0d507a82d23e79c308920c5e6163492a843ffea115072831428a1650c285d42aa1950d286d43aa1c50f287d440a22511a49bffea21512a8a1448a2a514a8b5466a2f515a8b1460a3251728d146aa36518a8e146ea3951ea8f924879f30912085e41623d07ffd48461351fa8f1482a40521a911490a47526a915492a46528292d4a2a54fff986d4a4a5a3d1a9554a6a5852b29654b8a5d52da9794aea64532a99d4c0a6653429ad4d2a8c536a9b92507a130a12105e8164fffa49d4d4a9154829c551aaf1547abc95e6a8e54a2bc15ecaf857a2bd55eeafbfffabe95feafc487abe55fab0057f2c11604b01582ac19610b09583ac29616b0d5872c31622b105892a492527a830c12205f0168fffac65628b1358b2c3d634b1558c2c71636b1d58f2c81642b255912c8d648b1f593fffd650b265952ca5658b2e596acc1662b32597acd5666b3459bacad62eb0359b2ce5670b3a59daa5525a79e30b12245f216945ffffd1e2b3d47aad0167eb3c59f2d09686b415a3ad19688b455a52d21692b4c4952d3d69691e5a6fffd6a0b4e45f2d456a6b525ab2d516b2b555abad756b0b5b5ae2d696bcb5f5b0297d1ee7672ec1120570128498fffd530b645b0ad956c4b635b32d9d6d0b695b5adb96deb6c5b52ddd6dab715b87ffd25cb725b9aa4d6e8b765bc2dd56f2b7e5bdadf56f8b7a5bfae05706b845c12e21712b875c02a8125879b30e92345fa16dfffaa85544b865c6ae15718b8b5c52e39722b905cbae3d724b945caae61726b96fffaa8d548b9b5ccae69738b9e5ceae81742b9f5d12e8d748ba55d3aea5750bab5d62e9975ebad5d72ad52667a930c923c5fe16ffffa485760bb15d92ed1766baa5db2edd76abba5ddaee1772bbc5df2f0577abc05e1a4ad77ffff5e12f1178ebc65e4af15790bcc5e6af2979cbd15e5af3d7a8bd25e9af617aabd05ebaa9524679330191cc5c6153fffaf597bebdb5ecaf717babde5ed2f857c4be05f2af8d7ccbe45f3afa97d0be95f5fffd7d8bed5f72fbd7e0bf25f8afcd7ecbf45fbafd57f4bfb5feafe57f0c005ffaff97f8c02600aad125e7a230a92145ea1653d2fffd806c05604302d818c0a6073035838c0f604b08183ac1f610b089902c10fffb078f48c806433209908c87641b225910c8a642b22d918c8e647b235920c94649b245930c96611aadd2607a630e12305f816cfffa4c952cc2564ca929854c9764ab279934c9d64fb26d940ca164e3289948ca3fffa4d1498c2454e304994aca8653b2b5952caf65532ad95ccac659b2c1964cb4658b2d596ccb96132a9d26a7ad30f927061817cfffa4d9856cb765c32fd976cc265e3301988cc1661b2f9994cbd664b31598ccc849cfffd862cc7665b33199acd0669333d9b0cd166b334d9a8cd766d33659bacd5670336d9b8cde613aad92747aa30d12285f416afffb37d4e0ce1673338d9cace4674339d9d2cee67533b59d6cef67833cd9d8fa067a7ffd9e2cf267aa9cd9f0cf967bb3e99f6d0067e33f99fad017d13419a08fa5681bed19fed02619aaf52767af3101240600170fffaa654d8c306193415850d07684b439a10d0d685b431a26d0f688b449a28d10fffa9bd574c34614b0d5a2ad1668bb461a34d1968e3475a36d1f691349da48d21692bed9a40d2361b2ae52707b03109244602171617fffd858d2869334a5a54d2c695b4bda5ad2e698b4d5a60d3669bb4e9a70d3961bb4d1a76d3cfffb4fd808d3d6a134f9a80d416a2350da8ad476a53521a9ad496a63f7da96d516172a5d21c77e2f7117859c13efffb0e1aa4d4f6a83551a9cd556ac355daa6d596ab356dac2d5c7dbbef1ac4fca6b27ffdabad5e6afb59d80cd636b03595accd6a6b4b5a1ad6d717dcbe8df76fa76b83f3dad8d6d6222ae12887b43121250608174fffb0edae4d776b9b5d5ae8d766bc3e85af2fa87e435edf9ad7a7e5bf41af8fdefffb611892d7d7d5b615afcd896c3befdf54fdc7dabf75fc2ff17f03f25f70fa47f1bfc1c20d8861f2aed27a7ab317127861c17efffb665b6277c6c63849c22e1370a3855c2eff37f33859feae1980dbfca009018fffb861c34e1b3bfb895b1ce2470f3899c4ee28715402600aff47f13f31f74fa67e74069c56d8d6242a992807be317927c61e17f6c07ffd592acf616b8a588cd8671638b5c70e2e717b8edc72e3c71d3931c7ae4e5397ffd88eaa861d3661c7cd9b71fb941c80e42720b94dc9ee5472ab90dc62e1d7f43f91c9adac62c2b212867b1311924c606173fffb6291cad90728b915cace526c7b985cc0e6272bb995fcee9d7d63f49fed006fffb669b5ce4671936711cce637323999ce900b74e39a5cece677f5bf4df80faf7fc4065ceadad625aa6929a7bd316927461a17dfffb6bdb66db8554b6c1cd0e6d73736c9cd4e9f7ea39adf7cffa7fe40762b30416c5fffdb6aaaa6db3675b68e7a73cb9e1d4504473bb9edcf8ffd7f4bf55f82fad803c109d3cdb7622ab292787ac312925460a175fffaaad89ac4a6273645d42d33751beba03f02c819bea6063030817c0ba05b090fffaab18a0c3973eb045b76e7e740b9fe080da16dec07a010ff77f2bf45f7afb08194155d60dc06262b312827b53181280620180fffaa6d8b6c407452531d12ea4745b64df84fc38083f5dff2fff807403228b130fffa515578c437463055b74e88758ba3601f0437473a81fb10007f64159f89134806c161d88d9f62cab2d2a07bc31612846221816b7fffdb40d816bfb649b3cdc16d1b689b88db96de370db8adc66e13751baade8fffb725b98dc76df36a1b2cd826b73569a8cd3268f34299ecce266732e994cc9282a415dd52dfd636ab3529c7c031892886241823197ffcf1eeb261e3655d20dc8759bad1d6b02080e402a08b046824c122097047fffb169bac79175b9745b96eba75b3f5a0b4ec781ac086024ffe7f5412a28f1318a44131d90e016362b012a27bf319928c626183fffb75d89edda6ecbae5d7add8767bb19d9aeb8764bb15db6eca765bb69db2ed8fffb7718aadce6ef3bb5d9cd8376fbb71da0ebc752ba3dd00e6c72c3911c60e1c8a2416ddbade9637ab4129e7c231b129862c1866389f05bbbfff75331b9d50eaa753c092045023814404604b15b82cc09a267158fffb1718a2dea7771d95d22ede77041860b907c83541760d10928ae456a28d1328c14291de2dfc6382b452a67c631c92a4632189fffb7f9d04ddb809bbcdd7ceec6efc09e06d03781c40ea0730f68b6461232b180fffb7adbc2ee1771b695ddef0282741ba12d0aa83f429a19d16d8b7457a2951368c342e9de0e006392a752a47c331a129062818460a7ffdb48ee281a3059ded04d75dc1a60bd063835c5ca0db1708b7c6aa30319474a31818a4ded7797ffde2b03b837c1f610509185c43d632f1838b8c5762931358cb4295e2eda660ba9d11f076a2ed112857412a6fffffdde9014827c1820c906c839c1c60e507083a434a10308083fc47a19b0ccfffb7c21f0f2886842e6151094841c1d60cb05181ec0a602affb7f6bf65f8afb18d4c481e00e02639aac52a87c431a929462a185fffb78dbcaecc629c189da2de0828417e0ed077849c6623331d48e9c6b23a31d07023177ffedf183c369dda4f04853c47219f0bb84bc6a23351858bac58629b1398eac3d1e28de462baaf926e7a730b921c5ee1676dfa4ffffec6362fb969cb2ee4772bbe1deaefa781bc05e0af4079fbc29e7af3c4aafffd8e8c41702bca9e2cf0677cbba5daaec1756ba55d0ae7172eb925c6ae218e943e9e7cdec62f2b3927c7ae30f12385fc16efffbca5b9ef2b81e378a0f308577bc21a31309584cc6ba33b1c08dfc6fa37b1bc74cfffdbccdca78c3cb21090ac84c44921791d687e46c23391888ba45822991388e24351e86df26312b492847b231112486041726f3fffddfac5463aba59e0eee6749ba49edaf2d78d3da9ed2f687b3bd99ecaf64fffb7bd8acc3f7a0bcbde32f0877dbb9dda6ebf755ba5dd06e6f72db91dc66e1f8d5c3dded6e0363b2b052b07c831c12a0630188fffb068ed0f306d542f5e630be84dc3023631ec85fc70a35b1e88e2c79a3831e43e2b195e84dee87cfffde390a9844c4861a31d78e1c6be3371878b9c57e2971378f4c305e5cda960ca9851f27692ec91245721296f9fffde22956791bc39e1af1b785bd19e12f347a4bc75efaf7c7a2bde9e88f78fffb7d5ed89207a3bce1e3ef0c77e3ba1da8ec07563a61d08e7072e3921c68e208f2c475ef2e0663caab92b27c931f12b863c18efffbd2a134f70845ab0a13f0d37b7c35a3d7214909c766423210907c83a41b20c7b77ffd586f4887dbcde0030ab846c48e3dd1d88e346ca33d18a8bb458a29d13a90ac365efedf7633ab5528e7b7313925c60e177fffbc79e40d948464229e43088843c80a3cf2008ffc7aa3fb1fc8fdc7ea3f31f8704bdcdf00f4b880c313fff09d90cc4a63e31da8e4c6d634318d8bcc5962a313d902c2c5e4ad97603a9d51ce7572e390dc54e117fffa3e9512a88543aa1950aa84541aa09502a8053fa9f94faa7c53da9e94f2a784af2b5158caaf54f7ffd4eca6252728e944ca124ff27a93ac9c24d7266930c9728ff4319e64dab60daa291f676b2ed912c57612b87ebdc620af2486dfffe3bb0fe799c84a47b23c91dc8ea47323891bc8da46b2347917ffdee509c86c3cda23f0b090c48063e11dc8e446d234118c8bc45922a113c9204401ef6df46322b4d28c7b6313125860c176787bd35eebfff881c40a52320487fc85a51b28c945ca2a513288943ca1a50b284fffbc41ee8f4c882431e4870b390dc81e3e71df8e5c6de34718f8bdc59e2a713f9474489efce0a63c2ac12b47ca31d12a863418a70431ebfff0a0935c496483268861c8fa3db264931c98a4c326092fc97a4bb25cfffb186524df686ac30a4850ad90d481a3e51de8e546da34518e8bd459a2a513e932c499f02e0d63eab152ba7cd31e92b463a18d6e87ffe13d0ae917c8ba45b22c857c8aa453228913c89a44b224911c88a4432208957ffe52add1933432248b0a190ec8263eb1e18e6c6e634b1918bec5a62ab141918c2d1f04df86332b592907b831412606101788649f3a4b2c1892bc95a4ab254fffc94a4a3250927c93a49b24c925c92a493248fff9ece51f0d7933b04e47f22b90bc80e3df1db8e3c6ce33f18b8bbc58e29f13b929c49df06e0763baafd2ae7c731b929c62e187fffbe1616b0dc88bc2ca22b114889c44a223110887c43a21b10c885c42a213108896fffe20ef3986ec32e16f0a3847c1ee0cf05381fc0ae02f0037f7bf6df8efb3936c465f12df9634ab652927b93149264612179fffabb95daac456baba95d2ae8573ab995caae4571ab895c2ae056fab795baadcfffab6158eab354faa2d4eea63527a8ed44ea134ffa7ad3ae9c34d7a66d30e973949c4adf0ee0b63dabad2b67cb31d92ac63618b6e9fffdec2f607afbd79e6af5c7adbd69eb2f587abbd59eaaf547a9bd49ea2f507073e19eedfff7a73ce9e4cf1277f3ba9dacec27573a69d0ce7272f3929c6ce22934c315ebadcd61eaab523a78d2fe91b45ba14dfffc36a50311893fc9aa4fb27c93dc9ea4f327893bc9da4eb274939c9ca4e32708947ffe5210df937c96e48f23390fc82e3ef1e38e7c6ee34f1938bfc5ae2af143941c46df08dfb635ab6d2967bb315926c61617b94bfffe552c68953ca9a54b2a4951ca8a5432a094fca7a53b29c94dca6a53329863f7ffe52d27e937496a48d23290f482a3ed1e28e746ea34d1928bf45aa2ad1429554459f14dfa6352b692947ba315126861417a879fffe1e30f0877c3ba1db0ec875c3aa1d30e8873c39a1cb0e4871c38a1c30e0897446a20dfff86f432a16d0a284741ea0cd05281f40aa02d0027f73f69f8cfb294143c9ec4dd26212ac924479230111c85c4152955cafa57bfff95dcaea5732b895bcada56b2b4959caca5632b0957caba55b2acfffcaa2529280936496248923090e48223e91e08e646e23491908be45a22a914095e44b1f10e0c63e2bb12b87cc31e12b063818cfffbe79f3af9c7cdbe69f32f987cbbe59f2af947c9be49f22f907c7be39f1af8cfffbe2deeef637a7bcede4ef1377fbbaddaeec3757ba6dd0ee7372fb92dc6ee2395fc4bdf3ee0f63fabbd2be7cf31f92bc63e18f
open Friedland.Binary.PivotSteps
def mask := geometric 4800 4992
def z0 : State := (groupRows 4800 52 (row 12 20 20 P) 96 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 4800 mask 78 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 4800 mask 78 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 4800 mask 80 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 4800 mask 80 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 4800 mask 81 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 4800 mask 81 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 4800 mask 82 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 4800 mask 82 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 4800 mask 84 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 4800 mask 84 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 4800 mask 85 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 4800 mask 85 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 4800 mask 87 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 4800 mask 87 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 4800 mask 89 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 4800 mask 89 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 4800 mask 90 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 4800 mask 90 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 4800 mask 92 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 4800 mask 92 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 4800 mask 94 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 4800 mask 94 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 4800 mask 97 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 4800 mask 97 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 4800 mask 99 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 4800 mask 99 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 4800 mask 102 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 4800 mask 102 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 4800 mask 104 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 4800 mask 104 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 4800 mask 107 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 4800 mask 107 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 4800 mask 111 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 4800 mask 111 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 4800 mask 114 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 4800 mask 114 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 4800 mask 118 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 4800 mask 118 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 4800 mask 123 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 4800 mask 123 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 4800 mask 128 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 4800 mask 128 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 4800 mask 133 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 4800 mask 133 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 4800 mask 139 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 4800 mask 139 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 4800 mask 147 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 4800 mask 147 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 4800 mask 155 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 4800 mask 155 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 4800 mask 165 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 4800 mask 165 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 4800 mask 178 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 4800 mask 178 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 4800 mask 193 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 4800 mask 193 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 4800 mask 214 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 4800 mask 214 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 4800 mask 242 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 4800 mask 242 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 4800 mask 285 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 4800 mask 285 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 4800 mask 359 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 4800 mask 359 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 4800 mask 534 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 4800 mask 534 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 4800 mask 202 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 4800 mask 202 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 4800 mask 1 z34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 20 20 96 P 4992 ops=true :=
  PivotSteps.verify_of_pass 12 20 20 96 P 4992 ops (by decide) (by decide)
    (PivotSteps.append 4800 mask 78 4914 z0 z1 step0 (PivotSteps.append 4800 mask 80 4834 z1 z2 step1 (PivotSteps.append 4800 mask 81 4753 z2 z3 step2 (PivotSteps.append 4800 mask 82 4671 z3 z4 step3 (PivotSteps.append 4800 mask 84 4587 z4 z5 step4 (PivotSteps.append 4800 mask 85 4502 z5 z6 step5 (PivotSteps.append 4800 mask 87 4415 z6 z7 step6 (PivotSteps.append 4800 mask 89 4326 z7 z8 step7 (PivotSteps.append 4800 mask 90 4236 z8 z9 step8 (PivotSteps.append 4800 mask 92 4144 z9 z10 step9 (PivotSteps.append 4800 mask 94 4050 z10 z11 step10 (PivotSteps.append 4800 mask 97 3953 z11 z12 step11 (PivotSteps.append 4800 mask 99 3854 z12 z13 step12 (PivotSteps.append 4800 mask 102 3752 z13 z14 step13 (PivotSteps.append 4800 mask 104 3648 z14 z15 step14 (PivotSteps.append 4800 mask 107 3541 z15 z16 step15 (PivotSteps.append 4800 mask 111 3430 z16 z17 step16 (PivotSteps.append 4800 mask 114 3316 z17 z18 step17 (PivotSteps.append 4800 mask 118 3198 z18 z19 step18 (PivotSteps.append 4800 mask 123 3075 z19 z20 step19 (PivotSteps.append 4800 mask 128 2947 z20 z21 step20 (PivotSteps.append 4800 mask 133 2814 z21 z22 step21 (PivotSteps.append 4800 mask 139 2675 z22 z23 step22 (PivotSteps.append 4800 mask 147 2528 z23 z24 step23 (PivotSteps.append 4800 mask 155 2373 z24 z25 step24 (PivotSteps.append 4800 mask 165 2208 z25 z26 step25 (PivotSteps.append 4800 mask 178 2030 z26 z27 step26 (PivotSteps.append 4800 mask 193 1837 z27 z28 step27 (PivotSteps.append 4800 mask 214 1623 z28 z29 step28 (PivotSteps.append 4800 mask 242 1381 z29 z30 step29 (PivotSteps.append 4800 mask 285 1096 z30 z31 step30 (PivotSteps.append 4800 mask 359 737 z31 z32 step31 (PivotSteps.append 4800 mask 534 203 z32 z33 step32 (PivotSteps.append 4800 mask 202 1 z33 z34 step33 lastStep))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex4800

namespace Friedland.Binary.Ex3969
def P : Array Point := #[(104,1048312,1759718),(267,755514,1551783),(7,1076445,1109776),(185,529055,1736054),(225,59516,780977),(325,1797979,1022540),(361,49988,500299),(145,198233,1692256),(463,63786,326238),(75,1220633,285032),(382,365068,1243252),(184,1396504,1123798),(314,1040033,422062),(183,941705,405045),(239,378143,1090647),(437,1162411,1200440),(458,1028295,977856),(257,1161836,467641),(152,1039542,501562),(313,2045876,245928),(429,2092821,1254939),(238,741741,175228),(476,1569620,410993),(288,1876844,1697197),(235,1360689,611903),(115,288667,1314155),(475,595682,1879910),(504,1245831,552472),(18,693233,708419),(270,413050,152419),(44,1627324,428582),(258,1709414,1491282),(201,1531828,1696056),(418,1482513,263456),(411,439967,1494827),(380,1658552,1503632),(346,1105500,1851360),(491,657424,577365),(400,382731,1397747),(114,1836791,1556396),(444,1729058,89120),(488,565842,1499640),(477,82513,1533078),(442,743761,849705),(78,1762450,144804),(355,924145,959376),(226,1984205,986145),(447,381535,392829),(284,1796802,1498798),(61,526256,1720009),(186,964197,910728),(375,581529,305097),(262,470885,1255831),(139,1685176,727938),(421,1969174,1022478),(383,1061375,1104461),(59,510583,843763),(390,1994251,1630457),(389,1002690,811710),(497,2049345,376005),(362,1529795,249406),(111,1982422,904282),(160,1541016,1146216),(300,1829036,1243386),(236,1524363,1738380),(302,1836306,1723270),(30,205350,1011977),(39,783205,2043293),(354,538040,520768),(464,709286,1661001),(321,2012995,1616950),(402,957645,48697),(467,310260,572618),(194,1834012,1937359),(227,2093129,1661441),(470,526049,1202571),(353,1693293,1579547),(154,664710,656476),(198,1232567,1097845),(269,1203187,1247051),(276,1229057,108020)]
def ops : ℕ := 0x800c003000fffc000004002803c014007006003801a00800580440120140080063ffe012009805403201a00b007004001d010807c02e02200d809403c023012009c05402601480ac05002e01780b006202dfff80c006403701a00cc06a03a01b00e007a03c01c80ec07c041021811007e0420207ffc08a046024011c092052025012c09804d028014c09e05102a815809c05702a01640b605802e01680be06102e81800c9fff02f018c0ca062033019c0d406903401ac0de07003681b00e207503701cc0ee072fff81d80e807803d81e40f807a03e81f80fe0840400214104081041821c112086045022c11808e046823c12209004a0220127fff04b824812a09604c026413409b04e827014009f05082881460a405282a01520a6fff829c13c0ae05502b01640af05882b41560b305802dc16a0b905a02e016c0bb05e82e817c0bf05e03001820c30617ffc18a0c4064031c18c0cb06483281980cd06983381a20cf06c83481a00d606a0357ffe0d806d035c1b80df07183801c40db06e83901cc0e107283a01bc0e707503a41da0eb07603b81de0f607883cc1e00f5fff83e41ee0f207a03e01f40fb07e83f8208100082840c1f810808684081fe101083841bffe109085843021410f088044422410e089845022c11508c046c23411708c847023c11f08e8484240122093048c24bfff092049c25412809484b026012d09584c426812f09b84b826413509b04cc27213bfff84e027a13a09e04f828014209f85042901440a1851428c1470a505242a014b0aa05442ae1530aa853c2ac1580a9056bffe15b0ac85702ba15e0af85802cc1610b1859c3741650dd86f03721be0de86fc381fff0e1870438c1c20e287103981c70e4072c3921ca0e687383a01cf0e907443a61d40eb87543b21d80ed07703b61de0b4075bffe1dd0ef87843ca1e00f3078c3c41e70f207a03d21ea0f807ac3d81ed0f707bc3e41f4fff87cc3ee1f10fc07d43f61f60fe07e43fc1ff0fd07f4402200101080c408206102881c41020c105082c4121691068838420211107fffc42421410b084c42a21f10c086c43c21a10b886444022110e888fffe224113087044e22211288a045422911608ac45a22e11788cc46023111b08c846823811b88d447223b11e08f42d7fff12108e847c23f120891048c240121891448e248124893049424b126893c4a0251fff89384a625512a09484b225712b09684b625812e89704bc26213309804be261132098c4ca26713409a84d226f13605abffe26b13709c04da27113909cc4e827513b09dc4f027913e89e84fe27b14189f04fc284fff8a005022871410a1450c2881450a2451628d1478a385222921480a3052c2941498a6053629c14a8a6852e29e0b60a802dbfff14c8a7454429f1520a945422a31530a9c5502ab1560ab855e2a91550acc563fff0b80ad055a2b215b8ad45742b81580ad85762bd15c8af057c2c01620afc5822c21628b0c58e2c61650b2459e16efff8b2c5a42d41668b4c5a02c81660b4459c2d516b8b605ac2da16c8b6c5b82de16e8b87ffe2e216f8b805c62e41728b9c5d22ed1750bb05cc2e81788bdc5d62ee17a0bc05e42ef17c0bf05e62f517d8be42de2fafff8bf45ec30217f0bfc61030a1820c2460230c1868c2c61c30f1888c4062431318a8dcc629fff1ba0dc86323161ba8dd86ee3781bd8de46fe37a1c08df46f83831c10e0070a37e1c38e1071038918d85d3ffe3171c58e2871838f1c88e3871a3921c98e507203961cc8e5472e3981cd0e7073dfff1ce8c6074039f1d18e947423a41d38e987503ab1d48ebc7543ac1d70e8876c3b21d68ed076e3b31da8ee07743200b97ffc6383b918d0ec47763bd1de0ef87883c11e10efc7863c01e30f1c7923ca1e58f23ffe31e1910f3479c3d01e90f447b03cc1eb0f3c7ae3d31ec8f6c7a83d51ef0f707be3e01ee8f8c7c43e11f20f9864c175fff8f947ce3e81f50fc07d63e91f60fb87e23ed1f98fc87e83ff1fa8fd87f43f71fdfffc7f03f91fe0ff47fc400200900880a406201901c81240a204104481640c209103481c41020b104c82a40f20d8c7c2f7fff20a105c83a41820d1078838421212108884c42920f908084a42321390b0854428fff90b485643021890c885e43521990d086c43921d10ec86e43e21e90f087043f221110488e440223113888844819785cc88bfff225912489844f22691288a845022991588b645122911748b445c22a917c8affff23011788c246322c91988d046423111948ce46923511b08dc46b23811bc8e247423a91c88f047323b11dc8f23250bc11ec8f4327fff91f48fc47c23f9200902483242121490c48b243922091248a247923bffe48d246124892630324a124492a49024c126892c49b24c92709404a224e929093e4a9250929893c4a725192a864817125592a3ffe4ad25712c09624b625792d09644b325a92e096e4c825c94ac97652f2967ffca5c4ba29694c4a6453329814d4a6853629c14dca7453929f1504a7653c29e94fca885422a0150ca8c5472610c842ec329fff9524a905452a59534a9454c2a79538aa25502aa1548aa65572ac1568aaa55d1947ffcaac5592af156cab85602af958cac25622b31590ad45672b61594ad65692b415b4adc56f2b895d4ae04c319185ebffe5722ba15ccaec5782bb95e4af457f2be15f4af657e2c1160cb005812c2162cb0bfff2c3161cb125882c69638b1458f2c81648b185942cc1654b225932cb9670b3459b2cb1664b3c59d2cf968098832a0c01317ffe5a12d11690b465a52d496a8b4c5a82d396b0b645ab2d696d4b5c5b02d896ccb684c9fff96d8b705af2db96e8b725bb2df16f0b7a5c02e096fcb8c5c32e11714b885c72e51720b965c92e7131c65617ffff973065c1772e6973cba25d02e91750bb65d32eb9764baa5d62ee1768bb05dd2effffc66a17c2ef178cbc05e12f11798bc85e52f397a0bd25ea2f697acbd85ee2f797ccbe05f42f897c8bea5f62528cb42fc5fafff932cbee5f92fc17f0bf65fd2ff9808bfc603300181cc026053031810c12608fff9334c1460b3081830c1a60e308984cc1e61230a9850c2c61730c986cc3061c30d1874c3c62030f9890c424ca19b0604c47fff312989cc5462631418acc4462f31698a4c5c62c31818c8c6663131a18e8c6bfff31b98d8c7663931c18f4c7c63c31f9904c806423219910c8c645324992cc9464c3239920c9c64d329193c9b03330c1fffcca24c626d194ccaa65932b195cca865b32c1968cb865d330197ccbc66133119949984dcfff998ccc866633419acce066a33699b0cdc66733e99bccf667e33a99f0cfe6813411a00d0a684344135c65817d3431a27ffe6873419a28d166ea3469a30d226e73729a40dc86e83731bb0d2c6e93769a53ffe6973759bb8de26f23779bd0de06f53799bd8df26fa37e9bf0df06ff37d9c00e0270937f1c0ce0a69326c8cd031e338fff8cdce0c70a3399c08e087083839c2ce1e70e3881c44e1a7123899c54e2e71419cfffc67e71638d99a4e3271a38c1c78e3e71c38e9c80e447233921c94e4c72d3941c9ce567293981cc4d244de1a3060bffe72a3971cb0e6473839a9cbce6673439d1ce4e6e73b39e1cf4e8273e39f9d00e86748fff9d08e887453a39d18e9274a3a71d34e9e74c3ab1d44eaa7503a99d48eae7543ac9d60eb675a3ae1a649b63480c97ffceba75e3b09d7cec47633b21d98ece7653b49da0ed476b3b61db4edc76f3b81dc7ffe7733bb1dd0ee47783bd9df0eee77a3be9df8f0077f3bc9e04f047843c19e14f107873c31e24f1878b34a938867418634c1377ffe78d19d9e48f1e78e3c81e44f267953cb1e60f287993cd9e5cf3a79a3ce0d289bffff3cf1e84d347a03d11e98f467a43d29ea4f547ac3d41eb8f4e7ab3d81eb4f5e7b23d89eccf6a69c2708cf430869dfff8cf0d367b73dc1ef0f6c69f3dd1ee4f7a7bb3df1f04f7e7c03e19f08f907c6fff9a9cd407c43470c00f947c53e39f30f9a7ce3e59f3cfa27d03e91f4cfaa7d43eb1f5cfb27df3ec1f70d4a4e31a60634fb5fff3549f6cfba7e13f01f88fc67e43f31fa0fce7ea3f69facfd27e53f61fbcfee7f0fff9fb8fea7f23389fe0fe87fb3f89fd8ff27fc3fd1ff50008053ff20110028023ffa0250168074019ab09c83410c820190144e0fffa03101e80d407204102681240a204503081540b206902e81940da07bffe4e540e208104282240fa0d104882341ba0d506c82541ca0f507089e450228514689d44fa29514486135413a069c19333a7ffd04c8a8269229114c829453a2a515c8b045522c915a8b3458a2ad1588b745b133bffe84942522d0d4c8b845d22d51728bc45ea2fd17c8c045da3191848c1461a31d1928c8462a3290766aa2780d3c323fff267858907483c466232d19a8d0467a34919c8d1469a3551ae8d446b236d1b08de0cb93b10968ddfffa0a11b88e346fa3811c28da47123911ce8e6472a3a11d28eb47623a91e08ef47920f8d1e4d118e8593ffe330476a3c51e684147aa3d11f68f847ba3d91f28fa47ea3f11fc902483a3fd20084efffa404662904484242520a90c483242921a916485a43921e910489a44522491548ba4692449194261aac9cc3490ce1a7923683f48e7ffd23e91441524752409214922479246926494a49525092a493a4b3ffe6ba421a13525692f49724d5260932498a4d126c938499a4e526e93a49e24f527694349fa4f928284f35793bc6c0194fffa17d2801a74a425192889454a4a52929c9474a6252d29e94d4a8a54d2a09544a97ffd0a01874aaa5652ba9564ada5692b895e4afa5812ca9614ac25912c49684b3a58d2d29664b525ad0a26ae2798d7c34dfff4b725b4d4296f4b825c92ec9734b8a5d12ea9774bda5e12f297a4bea5f13009844bf25ffffe6a34c1a61530c9894c1261d31098a4c6262d31a98f4c7264132ea564c92645328a584cc2178d624f41a18629327fff4caa6653368274cd267933899d4cfa6853409a44d1a68934c9a54d3a6a5354852fffa6a13589ae4d826bd3629b44daa6c93669b64dba6e93729b84de27113769c34df271938a9c74159af8a0434b0cafffd0809c84e4a72939a9cc4e7272d39e9d04e9a75d3a4a5752d29bd4b6a5952e29afffe8424e8a7653b49db52ea97d4c2a5e53029914c6a65533299d4d8a62538a9b54e0a6e539aa013b085436792f06ba1a4fffa7746a685353929d54e8a7653c29e94f2a8153baa194f8a82541aa6150aa8454afffd5103404ef2a1d058a7b5462a2951aa8b544aa39520a8f54b2a5d532a9b54d2a75522a9c54fa7b51186d12820d84351fff553277d53c9e04ee2a91542aa05512a8d54aaab5562ab5554aae557aac1566ab24d6a7bbffeab44f82ad5562ab755caae1574ab6560aaed57eac25602b0d58aac4607ab1d58cacc4f7a180d5a4ed1a10620d76ac8fffab2d0aaaca566ab395a8ad0564ab3d5aaad756b2b655b0ada571ab755b7fff35ea1895b8ade56fab895d4ae4575ab855c0aec576aba55dcaf157937755e8aef6ef2bc15e69f14449af09e435e0d2fffd3a8af64f0abd55eeaf857fa78d5f2afe50c2be9604c115802c0582ac26581b13bffe9f44f9a7c960c9e25822c2160eb055852c25628b0b61d2c556a4c4f61dac31820b136322c3d3ea88836993e06c61aafffa7046aa6c032826fd62c9bd572ac6162eb1b5942c65824c2761eaca5bbede16fa7ffc69a6b34fb27ed408b1a35faca9656b2c6152c75662b3061cb871be6df56f0304dc12c6359ea81d1146d22788d883529c24eb7ffd3fc9f84f2a7913f29f7501a801402a055012821414a06507286542ea09fffa86d43aa0b4fd27a13aa9c04d5a65930296c4aba50925a918481a3b91b28c4457b8c98f8b2d516a238dac5031b206ac9ea9ec3597ffd418a0d590acb965eb1c632acd5664b3459f3151c3ae0870f391dbe46d42777ffd420a2c5172ccd672b3659c2cfd680b376122d51c62e20703b7ddbc4c1471a30f1682a1a4329ac09ec33e0c2a123ffe846422a1110ae85842ca16d0cc867434218d0d486443c21b10ec87543a21cd11ffff434a17108e82d40ea020fe67de3e49ed0f3e78a3ba9d80e967363909c30deee3561f2d0946087936094146a219650f7ffd438a425a22905686b455ab2dad84ac67634b1a18f0e0a70fb925c8ce4b719fffd464a1f507ad213ccb495abad4d852b7c61fb1ad8a6e4a71b3885c1adf66f1b05dcb8c795a328bd1226d02738d98359fff43594190f4b556282d296b4b5f63eb1ed978cb865bb889c16e4c7443921cbae5b27cfffd0dac405ac20b96b6c1d5beb0ad8aac7a6353979c9ce37712383dbf0de560b3a15974b67519a1ecd845011a90667ffe8715102c8163cb0d5ae2d1d696b595aeada16deb5e5b02d89754b6c5c02df96d2a4343bfffd6feb6d5c0ae096d4b635a6aced644b0e57e2b9d5a4abd5542a4d4fca69730b1f9722a224371ad09ee3450c61343ffeb6e27dad3169cc325c19b556c2b8660c30b18fec4164030a18d8c666473237ffe50826aac7d6e46725c22e1d70ab50617310d972c1964132058dac51622b0c1836e606482e9948888b36e13fc6ca1adfffa84512a85a5092d95710c5262b31698b8c576e82e4db9cdcd6e6372db94dc96e47ffd0f8a2142b28d9728bbd670b23d928cbe7462f41cbee4d71c388dc18df96f233d9b9ed0b5d4291512c6d72858dac364bd1446fffd120bd4621324d94ac5864ab11d944f357073a1dd14f317983cbde5cf2dfffa201714c845d4a0bd922ccc651b3dd9c4e8665db989c9ee39712b841bf4de66e8bcd9a18bd65242250db04fe1b486c03346c45b87ffd758bab6492eb5932ba764bb0b594cca766932f59a0ccf652333599cb24fff8625776b7633b2e2d760d0e67cb3919a6cc0654325990ac6f62db119862c1c71d34817a4a3143f1b14a0e3540cdfffd768bae64da1f59c6cab672b2a99a2ce86fdb98dd96e8b764ba25d8eec6762bb13ffe87f6383cc9712b9765633519ced0d6733a3597ee6472838edc4ce116fe379dba4ecd6912ef148c89236c94306ce1ae5252c446d5fff4fe2e59764c71661b269ccae7973c39ddcece7573a39cdce4e717387ffc6a0a2579ba8d1732bb167c3b31a26d28748af61ccee5271eb8a1c26dfe6f4b751cf8ce95df291d12e6db2848db03626c651afffd4469fd5ba32a595ecae5bab3059aad6767eb3599f6cea691b585a42d5f525fffd4486a24ffae497aed2568833f19d6cd766132b5930c836373165888c2f60d3a3dac0b7151ba20cd8e50a1ac067cdbabaffffaf01492bbf6433311d4ccc573d3a8dd44ea17503a7dd3ce9d74e3a6dd35fff36528e1e68bd35caae31a22eca69333b1d24e7d734394dc7ce2970a37fdbd4dd57523589782a4c4499b689a83680d7ae37ffe50e67d33f9960d24753baeda52eb97473addd6ceb575a3acdd64eb17583abd789fff68abccd9da4bd6803361d9cd2a752ba41cf6e66728b8f1c4ee126feb7a1ba6eba6b2ae3d47288436594346b21a0fffb58d784d276b235a9ad0ec8767bbe5df0eb877b3bd5de8ef37793bc5de0eef7777ffd9b2d0179c33b973cd0f6963b45d78ea974a39fdcd4e5572038adc2ce016f6375ddeed6c5e3293d1326de2698db836bfff35aaf657b4bc35e2b369a06d026a034fd9fed3d69e34eda74d3969c34dda6cd35591aecfffebc96b319e9730d2b68a34119decdc663b2c993ac88639b179892c3460fbbe9a86bd551321bcd6c4fa1a2062cd706c3fffa89d9e2bb5696b509ad6d946b4b4f9adad906c7b639b1ad8c6c5b629b126e0fff9add428d6f5cd3505a60d1768333cd9bccc965a327d914c75630312d86cc2177db64976ea3a4409b20a1e3560cc28a16e7fff5bd2ddde4ed71792bb41e46f22790bc81e3ef1e78ebc71e36f1a78cbc61795fff514bce97bcb9c77e3449da4ebd7543a4dcfce6972a38fdc54e1570037adbacf266c8ade147888536614446b419dfff86cda10a506ccac99b82d966c9b6f9b7adbc6ddb6e9b72db86dbb6d9b6adb46d9fffc342d9550ab5b973ad446973459a0acf066db319962c9c643b1c98bac48619b079d7cdbf5eda9391306df27e0db4369fff51521c176cd9b7a8bd41e9ef247a6bd31e96f4a7a4bd21e8ef467a2bd11e86f42526aee7ffef3979420cddfcd1876a3afdd54e9574039adcace41716385dc04ded6ec3d39b2ebdc515a1c8d724fd1a386394a2bc8fffaf1d796c09604301d80cc05602300d804c016002ffd7fcbfd5fe2fed7f5fff51f2f7579abb85cdae396f2b645a7ace964ab1057dab995a2abc553aa494faa6879db701814a5244d1b849d236f0db346da33fff68d3ba5da6ee77733b95dc8ee37713b85dc0edf76f3b75db8edb76d3b65b84d457a93cf1e53fff77fb4bddaaec0755ba59d02e6c72bb909c5ae18701b7b9bb2ee868eae7d3ce83033b92f860a14cfffaf39a8ea136c2360db04d816c035fdafcd7d6be35edaf4d796bc35ddaecd756ba371147ad9afffb5c1744d46698b471a0ecf266eb321966c9e644b1d18bec4a61ab081e7ad855e628590ba6a42750cc82f2ba14f4fffddd4f1377ebc45e20f0f7873c35e18f0b7853c25e10f077833c15e08f03529af81ea8f3f7957ffde00eeb76b3b05d58e9774139b5cb0e437173865c08def6ed3c49a64ba34f520c4cf04bf1830535817fff78a3df5ef8f7b7bd3de5ef0f777bb3dd5ee8f737b93dc5ee0f6f7b73db5ed9fff5f0bd4de7cf2b78abc05dd8ed77613ab5d30e837373965c88e2f70d3815be0ddb7bfb715818a5444d9b88a243700dbae83ffed5c6adb569ab2d586abb559aaad546a9b549aa2d506a7b539a9ad4c6a5b529b86be26ce3619ae5fff6a434cda3cd0967a337d994cb5650322d8ecc6162630dd844f166aeae913d683233c930060e14efffb61db60daf6d73661b58dab6d536a5b50da76d33695b48da36d13685b40d9f6cf371bffed9d6c435cdabcd4969a347da14cf5670332d96cca164631dd8c4c4d61c308de80dad5efa8ed1046c92880d5c33dfff29494a0a4e5262929490a465222909480a3e51e28e9470a3651a28c9460a2e516fff944ca004eb26b130495849724111b48b044321710648083ef1ed0f1476039b1c33df9b8ec0d52aa270dc652a1b886e3ffef557b4bda1ecef667b2bd91ec6f627b0bd81ebef5e7aebd71eb6f5a7acbd61eaef80fffbd59e82f2c78bbc09ddaed8761bab9d32e84737b969c8ae3070db819be2ddc7b536c57c6a3f4431b34a2835b0d17ffd7f0bf75fb2fd57e8bf35f92fc57e0bef5f72fb57d8beb5f52fa57d0be75f32f9581dfff5f22f3d774ba55c82ded6ccb5159e2c9d624afd5742b4d57caa954a29fd4d4f6b6d92fe548088736714546b81a3
open Friedland.Binary.PivotSteps
def mask := geometric 3969 4131
def z0 : State := (groupRows 3969 51 (row 9 21 21 P) 81 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3969 mask 115 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3969 mask 115 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3969 mask 118 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3969 mask 118 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3969 mask 122 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3969 mask 122 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3969 mask 126 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3969 mask 126 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3969 mask 130 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3969 mask 130 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3969 mask 135 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3969 mask 135 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3969 mask 140 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3969 mask 140 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3969 mask 146 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3969 mask 146 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3969 mask 153 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3969 mask 153 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3969 mask 161 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3969 mask 161 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3969 mask 171 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3969 mask 171 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 3969 mask 182 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 3969 mask 182 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 3969 mask 195 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 3969 mask 195 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 3969 mask 212 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 3969 mask 212 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 3969 mask 235 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 3969 mask 235 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 3969 mask 266 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 3969 mask 266 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 3969 mask 312 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 3969 mask 312 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 3969 mask 392 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 3969 mask 392 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 3969 mask 580 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 3969 mask 580 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3969 mask 240 z19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 21 21 81 P 4131 ops=true :=
  PivotSteps.verify_of_pass 9 21 21 81 P 4131 ops (by decide) (by decide)
    (PivotSteps.append 3969 mask 115 4016 z0 z1 step0 (PivotSteps.append 3969 mask 118 3898 z1 z2 step1 (PivotSteps.append 3969 mask 122 3776 z2 z3 step2 (PivotSteps.append 3969 mask 126 3650 z3 z4 step3 (PivotSteps.append 3969 mask 130 3520 z4 z5 step4 (PivotSteps.append 3969 mask 135 3385 z5 z6 step5 (PivotSteps.append 3969 mask 140 3245 z6 z7 step6 (PivotSteps.append 3969 mask 146 3099 z7 z8 step7 (PivotSteps.append 3969 mask 153 2946 z8 z9 step8 (PivotSteps.append 3969 mask 161 2785 z9 z10 step9 (PivotSteps.append 3969 mask 171 2614 z10 z11 step10 (PivotSteps.append 3969 mask 182 2432 z11 z12 step11 (PivotSteps.append 3969 mask 195 2237 z12 z13 step12 (PivotSteps.append 3969 mask 212 2025 z13 z14 step13 (PivotSteps.append 3969 mask 235 1790 z14 z15 step14 (PivotSteps.append 3969 mask 266 1524 z15 z16 step15 (PivotSteps.append 3969 mask 312 1212 z16 z17 step16 (PivotSteps.append 3969 mask 392 820 z17 z18 step17 (PivotSteps.append 3969 mask 580 240 z18 z19 step18 lastStep)))))))))))))))))))
end Friedland.Binary.Ex3969

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness5200 : BoundedSquare 13 20 :=
  LiftTwo.bounded 13 20 Ex5200.P 5406 Ex5200.ops (by decide) (by decide) Ex5200.check

theorem witness4800 : BoundedSquare 12 20 :=
  LiftTwo.bounded 12 20 Ex4800.P 4992 Ex4800.ops (by decide) (by decide) Ex4800.check

theorem witness3969 : BoundedSquare 9 21 :=
  LiftTwo.bounded 9 21 Ex3969.P 4131 Ex3969.ops (by decide) (by decide) Ex3969.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness5200
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness4800
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3969
