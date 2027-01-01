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
namespace Friedland.Binary.Ex5292
def P : Array Point := #[(3459,807918,1589546),(3647,882003,84902),(1061,2024727,1072221),(1991,849209,1925677),(3211,1740328,636093),(3965,999497,750884),(2390,1869948,1904451),(895,1058406,292079),(1155,293069,1585037),(389,1296814,1676469),(1027,2070433,1907877),(2182,2061051,1478854),(3319,1262281,1891980),(602,650427,207122),(2990,154650,1885001),(3484,1434419,692474),(1934,1174015,211186),(1450,910525,663113),(2503,1343066,1914723),(838,2027121,1158727),(1954,928396,1814687),(2136,546292,130610),(3298,1926161,1150706),(3752,29448,195606),(2948,1761799,836394),(2910,1729826,1646365),(2737,1311278,2397),(2507,1035108,1736575),(3554,698636,511519),(2992,682003,1475646),(3566,132088,400697),(3757,1190157,464947),(978,1684737,2029079),(584,1684390,1138733),(1835,191294,168708),(4069,671204,1835192),(2081,2092899,1956295),(2005,228711,632180),(2258,610462,1481767),(512,1148067,697829),(3337,1934098,1133057),(833,2021316,1676521),(2471,1147625,1232323),(1179,933210,192167),(2443,1673392,807197),(1299,1207228,507736),(1190,385601,397183),(3365,391601,69149),(2510,2057935,1377115),(1066,999358,144883),(368,1423388,1588811),(534,1838721,313630),(3783,81038,1766768),(329,1883606,1466587),(3781,1739296,1133721),(2800,820608,1757131),(2889,1100112,578047),(2138,1702109,493883),(3480,451310,1877033),(2784,1236903,1730703),(3891,879595,1215709),(1128,944900,1033174),(2705,1344688,2089305),(2869,1922966,2060369),(3250,749455,172749),(1329,1285100,241906),(1993,1231185,1321515),(1374,1772257,399254),(996,33993,1534045),(1111,245649,1479191),(904,780267,1666362),(699,697379,893662),(3342,130428,210990),(3208,306936,1793742),(2858,458802,94863),(3347,1203485,1330028),(3728,1964025,1120295),(2467,1427299,155183),(110,260978,1331692),(773,1271584,1740817),(2360,251020,820426),(375,776240,1748699),(4017,243367,76320),(2481,45376,408087),(3937,2035689,387915),(2942,259827,1005026),(863,1524956,1679288),(251,1964967,1424695),(94,1141345,892588),(2542,212862,1753015),(1065,146810,463113),(295,1356702,631372),(1435,914503,378155),(251,1056203,979646),(162,1250920,211648),(2865,2072480,820566),(817,545539,751945),(3705,1534273,986115),(3434,1892270,1926197),(2334,355310,1463177),(2756,426592,2027000),(3144,121742,1653916)]
def ops : ℕ := 0x1000c0020080028028008007003002401600c006fffc01c011009803c020016009005002e01800d005403201b00e807003e01e0100084044025013008c04802701480b7ffe02801600ac05e02a01880d006402e01980c006e03501c80e807003b01b00f807803d0207ffc084041023810c07e0440228128090046024813409c04c02781400aa051029012c0a605402e815c0ac05902d016c0be061fff81600b806002f018c0c4064032819c0cc06903501b00da06803701bc0d607003901cc0edfff03a01c40ea07703c01e40f407c03e81ec0fc08303f820810a08404382001100810448228116086046023811a0900478247ffe09204b824c12a09904b025013009a04d827413e09e050827014c0a00548288155fff053828c1480a805282ac15a0ac05702c415e0b205b02d01600b505982dc1740b905e02e01760bf05e82f81840c0062030c1820c6062fffc1900c7064833019a0ca06803381960cf06883481a60d406a83581b00da06cfffc1b80db070035c1bc0dd070838c1be0e507103981d20e4075839c1da0e807503b01dc0f007883cc1e40f507a03bc1ec0f807b83e41f5fff07e03ec1fa10007f83f8206101081041020a1070830420218109085043421e114fff842c22210e088044822611608a846023211708e047823612108d047423e122091849024a129093048024e12809684bc25612e0957ffc26013309604d426813109d04f027013209b04e427a13b09f850827c1410a1fffc2881400a3851828a14c0a4852029414e0a805482a614b0aa05442aa1560ab85682ba15b0ac06e43761ba0de06f83841bd0df85703861c00e0fffc3881c50e4071c38c1cd0e4873c3941ce0e587403981d20ea07543a7fff0e887603ac1d70ec87683bc1db0ef87703c01dd0f087a83c61e40f287883d21ed0f307a03dc1eb0f787b03e01e70f907cc3e2159ffffffc3ea1f40fb87e43ec1f80fd87e83f82030ff07f44041ff100080440c208102ffffffe204105081c41220b106084841a2101088838428217107884c42a21810b087843421c10e8864436222110887c446220112057844a227fff889845622811508a446022e11608bc45a23111a08c846c23311a88f0474239fff890446e23b12008f447023f121090c47c244122891848e249125092c49024d126093c49c25012889544a425312a09584b616012cfffc4ae25c12c09684bc25d12f89804c226313109944c826613389a84d026b136fffc4d226e13609c04de27113989d44ec28013b89c84e827913c09e84fa27b13e09fc4fc2821428a045062871440a18508289145059451e28cfff8a345162921470a4c52029114b8a5452829614d8a6053829a14e8a6453c2a01508a7fffe2a21528a8c54c2a41558a9c5522ae1578ab05502ad1598aa85642b61588ac056e2b515a0ae05762b915d0af457e162fff8af85802bc1608b105862c71628b085922c61640b305a02ce1688b345962d31690b285aa2cffff8b585b42d716c8b605a82db16e0b745bc2e31708b885c02df1720ba45ca2e71740b985d42ec1778bac5da2f1177058c5e5fff17a0bcc5ea2f817b0be45ee2fa17d8bf86002fd17f8bf06023041810c2460bfff1838c0c61830a1858c3461e30e18b0c4862031118d8dd86283721ba0de06e637b1bb8dd46f237a1bf0e086fa37c1c00e0462a15ffff8e0c6fe3841c58e1470c3881c38e2471438c1c78e387203921c98e5071a3911cafffc7303971cc8e747363961ce0e6873c3a01cf8e847463a51d30e8874e3ab1d20ea47503ac1d50eb475c3b11d90ec076a3b318b859bffe3b61d78ed076e3be1dc0ee47743bc1df8eec78c3c01de8f047843c31e20f1c78bfff1e40f3479e3c91e58f2879c3cc1e98f447a43d01ea8f5c7b03dd1ec8f507ac3da1ef0f7c7b63dc1f00fa07c43e11f18f906301691f4fffc7ca3ed1f38f987d63f11f50fb87d83f31f78fc07e83f21fa8fdc7ec3fb1fc8fe87f83f8fff8ff47fc3ff200100c808406200900880e405205103881240c205903c81040d2091044826414208105483041618985a0834417fff906483641c20f108483e41d211108084642421310a084e429215909485dfff21690a886042c21890d886442f21990d087443921b90d487843b21e90e088243e21f9100884443223111c8884482229124632167225112fffe44e226113489e45022891488a645422a91588ae45d22c11648b445c22d91788c245f2321183ffe46223191948cc469234119c8d646e23811a88da46c23891bc8e647823911e48ee47423b12048f647c18305348ea47a23e91ffffe47e2401208906484243121490e488245122c918493244923491c48f2489243ffe49224a925093649d24c127093249e24d128093e4a225292909424a6254128c9584ab257129c95a4af25892c863c16dfff92d09604ba25b12d49664b725c12ec9784c025e92e497e4be26213089864c52651323ffe4c626393249a24cb267133099a4cf26c14aca5852d29814c8a6252e29a14cca7053529b14e4a6e53a29794f8a824d419005aca89fff29e94eca7853f2a0150ca845452a3151ca945482a49538a9654c2a6953caa25502ab154fffe5522aa1554ab65572ad1560ab85592af9584aba5622af1580ac65642b29598ace5692b415acad456d2b6135c63e16afff95c8adc5732b815bcae85752bc15c4aec57c2bc95f4afc5772bd15ecb065802c17ffcafe5812c21614b0e5862c49620b1658a2c61634b2a58e2c79648b225902cb1650b2e5932cc1668b3659c2ce9664b424d219185bbffe5a02cf167cb445a42d19694b4e5a92d41698b545ad2d616b8b625b02d596bcb645b32da16e3ffe5b52dd16dcb6c5bb2df16e4b7a5c12df9700b785c22e4170cb8c5c42e2971cb925ca2e59738b9a5cc2e7936864216c2681744ba9fff2e8174cba45d52eb1760bae5d92ed9778bb85dd2ed177cbc05e22f0fffcbc64de2f39790bd25e52f41798bd65ea2f697b8be05f12f617bcbe65f22fa97e4be85f62fb97e0bf65fd2fd17f0c004d919105cfffe5fe3009810bfe6033039808c0c6093029828c10610306182cc1a60f3091838c27fff30a185cc2a61130c1864c2c61e30d1874c4461b30e1880c3e6213121894c4c62731418a8c6062e31198a4c566323169374648170fff98b0c5e63131a18ccc6e63531c1908c7463b31b18f8c7263c31f98f4c826403227ffcc866453231924c8e64b3241928c9a64c3279940c9c6513291958cb265332a195ccaa65832e9968cb665c32f1990cbe4db19405bccc6660330999bffe665334999ccd066a33599b0cda67033899c8cdc67333799d8cf667933afffcce867733c19f8d0067c33e9a04d0467f3421a0cd126863439a28d0a6883459a34d206e53499a38dc86ea34b137064c174fff8c94dcc6913739ba4dd86eb3741bb4de26ee3791bbcde06f337a9bdcde86f637d0ca4df1fff37d9be4df86fd37f1bfce007063809c08e0a7043819c20e0e7093869c38e1e70a3881c44e1870b38a9c48d284df19505c49aa71338a7ffce3071638c9c70e2e71a38d9c7ce3a7203909ca0e4471e3921c94e464e03939c98e53fff3951cb0e5a72f3959cc0e647333989cb8e6873639d9cd4e7473739e9ce0e7273c3a19cf8e7e740346134c6341613a3fffce8c7423a09d24e8a74a3a41d10e9874b3a69d3cea074e3a89d4cea47543aa9d5bffe7583ad9d68ec67593ab9d78eba75c3b01d7cec47613b21d94ece7663b49da0ed676f3b51db0ee076e3b89dd0d244e419585cbffe76d3b91dcceec7783bc9de8eee77d3ba9decef877f3c01df8f027853c11e20f0c784fff9e28f067873c49e30f2a78b3c69e38f207913c79e48f287933cc9e58f347973cc1e80f3e79c3cd9e88f4279d34a938864e17afff9e78f487a33d39e94f507a63d49eacf5a7ae3d61ea8f5e7b43db9ec4f6a7b03d91eccf6c7b8fff9ee4f747bb3de1ef8f7e7bd3e19f04f807c63e21f08f8a7c83e39f24f947cc3e69f38fa27d03e59f50d324e119685d7ffe7d63e79f4cfaa7d73e91f68fb07db3ec9f7cfb87de3f09f74fc07e23f19f94fce7e83f49fa8fc87ebfff9fb4fcc7ec3f71fbcfe47f73f89fd8fe67f03fa1fe0fea7f93fd1ff0ff67ff3fea00500080233d130461014f3ff200fffe805403a025008806404202d01a816405204d01c80f4062049020815408fffd02e81440c206503481e410207103a81f411a085044824412a099050829413a0ad05482c416a0c105c83141a20c8d304e319605efffe69a417a0cd06a83641ba0e507a83841d20ed07c84341e210107e84444ea10513ffff34e228508484c42322811468a4453229513c8a2454229d1528aa455a2b91608ad45622cd15e8b4458a2d516484734f139465c17c45ba2d9171fff45da2e51748bc45f22f51808c146122fd1868c5462231d18c8ca4647ffd1928cb467233119a8d0467a34d1a48d4468a3591ae8d546d23811b68dd46f23711b28e746fa3611c28e2472a128d364e619985f51c68e4474fffd1d08ea47323b11d68ee476a3bd1e08f247aa3d91e28f347a23dd1f08f9fffa3ed1f88fd47d24091fc8ff480240520a904484240d20c907484a43921490c486a43d22290b488244922684534e939c66817efffa45122c91548ba46123691d48f246523491f49024712429254912499248923494fffd24e92849524b126292b496a4bd26492e49824d126a93349c24dd26c93949d24f127694249f24f527e9444a02124d2e4ee19a85ffffe9434a0a51528c9474a4a54129094b4a5254529894e4a7a5352a49534aa25652affff4ae25612ac95a4aaa56d2ba95e4afa5852c49634b025912ca9664b3a5a92d89684b4a5ad2da96f4b725c52e484b34f93b066c1814b87ffd2e69764bba5d52f49744bca5e12f697c4bea5f93069814c0261530497f4c2261fffe9894c4261931898d4c5264131e98e4c5a6493269914ca26593309954cba66533899b4cd267d33c9a14cea134d4a4ed19b860bffe9a34d326813449a44d4269534e9aa4d4a6ad3589ad4d726c135e9b24d8a6e13669b7fffa6d13729b54dd26ed36c9bd4df26f137e9c14e1a7093889c54e3272538e9cb4e427453949cd4e7273139e84e35393c4672180fffa75d3a49d04e9a1513aa9d84eca7693ac9db4ee27753be9de4f127853ce9e04f1fffd09e9e64f227953d09e94f5a7a93d89ee4f7a7c93da9f04fa27c53e69f94fb27dd3ea9fa4fc27ed404a03502a140d524ef19d0617ffe4f042aa81140c9fc503a8294aca0852c29694b6a5752ca9714bea5d53029894d04f34297ffd4c2a65531a9914cca5e535a9c14cea6953529b14e4a6d538a9bd4e8a6e539a9d94eaa7853ca9dd41285135513c867818353da9ebffea7d19c29f94f8a7f5412a11502a835402a1550ca87544aa2151aa8a545fffc67ca8c5472a3d522a9054a2a4952ea9354aaa6552ca9854e2a6953ca9b54eaa91542aa354faaa5540aa2507214cd504f419d86190c3fff552aa99554aa75542ab9558aaf555aac1562aad5592acd568ab555baae156dfff42faaed572aba55eaaf157cac155fab01584ac6561ab1558eacb5622b21592acc5652b3559cad0568ab4941885735793d467a184fffab4d5aaad8567ab595a8ad756d2b715b2add56dab7d5c0ae15712b795ccae3572aba3ffeaea5722ba55daae7578abb95d6af05762bbd5e6af65792bdd5f4af457aabed5f2afc57fac015f0afe505a158d4c4fa1a08623ffe33f57eac05604b03582ac1160cb0f5842c1d612b0b586ac3161cb0a5882c45625fff589ac5162c31c58cac5562eb1858d2c7563eb1b58e2c81648b2158f2c8d64cb25593aca1644b295962cb543286235713e0680187fffa835654b2b597acb9662b325982cd566cb3459c2ccd66eb3959dace9678b3e59efffd420b3f5a02d09682b435a2ad25688b465a3ad21698b4f5a72d2d694b4d5a82d456a4b565abad556a8b58507a18cd5a4f61a30637ffeb5b5ad2d4d6bab625ae2d656bcb5f5b22d856c0b635b3ad996d0b6a5b5ad956d2b6c5b72db56e1fff5b7adc56e4b735ba2de56eab785bb2ddd6f4b7d5be2e096fcb7b5c22e01702b835c2ae1d3fa848347935863a1645c32193ffeb8c5bfae25714b8b5c7ae39710b935c92e55720b915cbae59728b9b5ccfffd0c0b9e5cc2e7173ab9f5d02e85734ba25d1ae9174aba75d32ea1754ba95d5aeb9758bb15d6aebd766bb2508a178d564ff1a48643ffec105da2ec181ec12608b04d82ac1460bb06d832c1660c3069838c1e60eb08183ffff6113085848c26611b09584ec2961430ad854c2c617b0b585cc32619b0c5860c3461b30dd86ac3861caed542e86735613ec684189358286d875fff61f30ed87ac4362130f1882c3f622b111880c46623b125894c4b6261acbffec4d62428758a4c4e627b1418a2c5362b31518aac5862d31798b2c5762db1718c0c5d62fb1858c6bbd50c2194d664f91a5864bffe504358aed98c8bb763131958ccc68633b1a58dac6a637b1b18d6c70638b1b98e5fff27b9ae1788bbf63bb1d18f0c7563cb1d98f6c7363e31f58fec7a63f3211904c80641b21d90ac816432ee143486c35b13f468818b50e322d914c88fffb22591ec8c648b235924c90649b239928c9764ab26192cc9964e2879937fff64d327593ec9e650b28d940ca26523295952ca76543299956cac657b2a995acae65832cd962bbb510a1a4d6a4fc1a186293fccb2fffa88196acb465b32dd970cb965d32f1982cbb65eb2fd97ccc4661330198ccc550ffffd98e9ff6643329992cc3667332d99accc668333d9a2cd366a33499accd566cb3699aecdb66e2f0144a86b35b93f868a18c66f337fffecdd67033619c2ce367133959c8ce6674b39d9d0ceb67533b59e2cec6777ffd9decf367833d19e4cf967ab3d99f0cf767e33ed9facfa67f33fda02d02680340da08d076843415a0cbbc511a1b8d685031a50645445fff5df2f21a16d0a684b431a1ad106873445a24d15687b451a2ed1b689b461a33fff5122f05784d1d68d3479a2cd1c68fb489a40d24690b48da4ad2769334a1a52d2d69534ada58d2e6982f1d44c86d35d941469819343334c9a67fff69b34d5a5ed3b69c34e5a78d3769d34f9a7ad3f6a13501a88d416a1b51fffe86f6a53525a98d486a6b52da9cd4f6a8b541aaad536a93559aa8d576ad357dac0d616b13595ac6bc951821a8d785021a68653ffebd05eb3599ab2d686b235a5aecd6b6b3b5b1ae8d6a6b6b5b9af4dca6bab721b93fff5e9af49aeedcd6e5b731b9edce6e8374dbaedd16e93751bacdd96eab779bb0dda6efb789bb6ddd6bcaf4544e87135d140469018ffff9259380d346f03785bc6de56f23799bd0de96f5379dbd6dec6f737bdbe0df36f6fffd450d806fab7c9be8df624bb7e1beedfa6fcb7edbf8e016feb809bfee077003811bfce03702b825af0bd4516a1a0d7e5061a70657ffed7b6be35f9b12e08705382dc18e0e706b83dc26e12708b841c2ce1770e3851c31fff6beb639b04e156ac3865c3ce1a710b875c3ee227103891c46e28712b899c4ee2971538b1c56e316c5af5545487035f14586ba1a45ebfffdc5ebda71cb8c9c5ae34719b8b9c6ae3671d38ddc78e3871f38f5c84e3b71ffffd7b6e407222ee5c86e46720b921c92e477253935c96e507273931ca2e4f72a394dca4e5572cb95db18be9517a1d8d845071a8065fffed8d72b396dadee5872f3971cbabd9730397dcc8e62730b9a1cc6e65733b9a5cd4bd8fffb999cd8d716c539b9cdae6b738b9c1ceae7373bb9d1ce4e7673cb9f1cf0e7b73f39e9cfae7f6c8af81458873360942069e19642c7ffd774bc36b83a01d0ae817413a19d14e88743ba25d16e8c741ba45d1ae8e747af750eae94fffaf85d24e956b93a41d2ce9a749ba5dd38e9f74f3a61d3aea174dba81d44ea6751ba91b0ebc55092164d464ea19885e3ffed5b7543a9d7f4ea5754baadd5eeb0758baa9d66eb57593ad1d6ceb775c3ae5d79fff5efbaedd74ebd6ae3afdd8cec0760bb25d84ebe7643b11d8aec77653b31d9aecb7673b3dda8ed26ca2fa1468874367945c6bc1a5fffb641daaed17683b4ddb4ed976b3b5ddb6edd76f3b71dbeee0770bb91dc4ee5771bb9fffed937753baddccee8777bbcdde0eee7793bc5de8ef677abbe1df8ef777dbbe9e08ef9781bc25b24be651721dcd7a50a1a88661afef056c0fffdb06f077c0be09e38f877c23c19f06f867c4be29f18f857cbbe21f1cd966cc3e2fffef8f7c6be45a62f987cb3e69f32f9d7cdbe71f3ef9e7d0be81f46fa67d7c4edf44f0c6c22f1942685a35093a065e176fffbab1dfa8897d6bc3df5cfa47d83eb1f62fb27d5bed1f6efb37dabee1f6cfbb7eafffd0f0f187dcbf01f82f197e2bf09f86ead7e33f21f88fc77eb3f2df9afba7d2be4227513c7ec3c6db1ebfb514a228da25181af869bffed976ccbbf9f92fcc7ee3f39f94fd07e7bf65fbcfdb7ebbf69fbefe07eebf89fc7fff6cf3669fcafe1814bc75fd70147f5414e07d02c7ffc009fdafe47e9bef9f52f948a8459a0d0f1a6cfaf9548288c36814246c21a87f7bc7bffe51a6d0bfa1fe0fec7f9bfc5fecfee7fabfc9ff0ff47fbc05e00300083efffdb40ff978fbff60064aa804401a00900b7fd402600b007806463e01513f807c4fa01b1648073c81b68bfd521222cda45191b0069d798bcefffbbb0d410127924056030f2580b406603501d80e406e03d15289ec07e046be73602fafffef228103c2de4d024810c0be081027815c08a321151816c596061140815459e062f216c2af2942885b35113a4660177fffa1e546ada381740ca06903381abc8e06d037822410608714f81fc54e2ab1798b42917ffef2942e4115b4b048823410a09705482bc15a0ab0478aa45aa2f51418ac4bce63b16b82cbcb5b50bea518a1f0d8850b1a906657bcbedfffbc0207303878440f2098f0d82741360b51568bdc18a2fb17c97a45fa63cbfcfffaf89e5cf28828bc2a09305882ec1720b706982fc5b22ff1938b74c822af1429a4c6020d4f426d12fb946c87b36194306a619afffbc44d8b05e774c1820c2d9583fc19a287063835c60631d1948d24bd65ed3339991b4fffedb379841b5e8f06e84145c20d90838a341ce3053348c2cd2232331f8adcbe266f1a38403cbdb4ebec51921f4d8c50d1aa066de62f337a2c1ca0df0708a241fa32ffff8cc41c61091838d2cd1e37334a8d4cdca70dfff7994219e6b081787422a113169849c5162b31958c24dce33334e99ccc922b52fa9c3c6a2128f446dab00548888f36b14746c81abfffb575b6d095825424a3250968dc42aa37b1cd8e74d8e37d3228cb4cd66bd35d9ae7ffe10b0876c34221abd1a784bc6aa3751d08de48427113718f34d2e66d3218e8cbde6c11fb84d3d19b72c00521a220daa51c1b186a9491fff84dc51e1331cf8ddc2a23c50bf8f1c7923a73748f44d3271535f9b0ce26737fff850434542b09c853c5b63831f78e9479e4191e99c64dd66c534d99c4c8e4432f99cf48da178f4a6dc2ff948c88d36a146c6c41a9854bc06159fff6a2c2ae1170ad8b7c5c637f1c08d34dda6ef38b9ce4e3673f3b19d841d5b4d09e7a442fa337fff85742f630d1ab8e24e8271f3789b2cd426773268ae4bf27671eb857bbfda8cb8d4ea206ccc44a917804dfffe87e5ee3c9e1190b079a46ba3591c28e1cc463cb30f9874c3661930b9854c26611fff43d2f8de6cf498e2c2621631f8906c88a76539d9c74de66c934f99d4c964ed2fb98848de180f576dbaffd49488e36c147c6cc1ad6d4bce23ad1eafffc66a35af438d8423644b3a39da4ee676d3ca9e4cf2278f3c69e2b6ebfff1f97a74399e211ed8eac83a4472389dace8a72137a9b34d466793279894bf6797275869bd65b48bef51d21fcd9050f1ab0677fff09f5e5a8de1830b285ac76a35f1d88ebc8564291d4909484649f20f926c932496a47fffc2d179b07693cc3161a523b913484e3f91ec8ecc71e36519d8c445ce2bd1499dd4942186f5b6d6afc146688136494406ae19efffc1dd470f4c83c430a13b0a183a431e18d0ca86243321a90d686ac3a61fb0e787dfffd476f4d874437a1930b685342420f906782940f60510137ff3fa5fa8fbf7d53e5674922787e3d61b76c02524a240dae51e1b286b3ffef4b914489219721691536aa4572299bdcfe27713b79facf3e7e73f29f8cfc27dffff6d647e9eb50ea8f7c8b24732179274f367773a69c8cdf26cf35299ecca26272fe9fcc9e21fcf4f6de301149689136c94806ce1ae78a7ffde54f5e859c7721771f18fec8ea47923d934499e4cd265932498e4c52619303c4bffef51867bcae4f50da92948fa45d2198ff47ca3bb1c88d9c67a3131748afc52a7e926b87fbd75b56bf251ca200d8e50e1aa86718070db8687ffe3ff20686bc812407202900c80243127c90e4a925472a2950ca8253ffff5f8c3b62010c893bc9aa4a723f918486e4111f38ef472636919f8c545d62c114b9fb4a9a1b0f396df301549889336d14846d01af4497ffdea8f3a83dc2de4651ee903cf327f53cea06502e743409a04501e80d405a027ffd104f167ae43724b1282875cff24db3d29decea272737e9b4cd5267f32a98acc0281d2ac8813d4db80c075272254db85231b506c7fff0ec92a49561e125a928cf9e4813d09f24f8e7c53e19f04f7e7bd3dd9ee4f6e7b5101918c907fff0d992b49c28153fb93dcf467793a79c94df66d135399f4ca66292ff9f2ca961dcf3b6c42f3d42c85d35213ac664179848c295ebffff85143921bf108883c41a20b104881c45e22d11588a444e2251118883cfbfff10a879c38a19b0b8851c23a0f3064827c0ea04b0107fdbf99fa2fbc7d3be4a82324388ebd91b5ebf351ea210d965121ac8683ffebf6789c2ea1e325792e509a82140fa11d036843420a0fd07a83b41ca0dd06a833fff5fa3d861c1118953c9fe8253f79f44f4e77d3a59ca4dfe6d53559a04cae62d301a12c96e1e4f156deb0294a289836f94986da1b4fffbcf24d327d922c9be7fb43ba1150e6871437a1b50d6869433a1950c686142fa177ffe43b24779bc9c6553424a09cffa7d33d49dfcea672b3809b5cd5a68332c98bcc0a87b28088d3d89b88c0b5292264dc05271b706d7ffea006b9ca1a50b28486eca5e45b29594a4a4e5252919484a3e51d28d9464a2e515fff877b66e554a01940c9b24b3242917c86a40b1f08edc71a36319c8c3c5ca2bb1489f34a5a236f606dfb01949a89436d94886d21b0fffbd55e7ef7d7a83d8decaf797bc3dddeecf757ba3dcdee4f717b83dbdedcf6d7b67ffdeccf527a0bcb1e2ef02776bb61d86eae74cba11cdee5a722b8c1c36e066f8b77275529987a3de9b82c08527a258dba5241b586cbffed9c884cb1648d2c39224b065812bf95f4af65792bb95d4ae65712b795b4ad6568dc388cfffe55129b93f49ca4bb248919c87a4131f48efc72a36b1a08c5c5da2c314ca13cb1221ef566ceaf9145687235c940068e18e87b43d7fff10c885c43a23d132898c4c225f12e896c4b225712a894c4a224f126892fffe23910d87c438e19d0b9852423e0f506582840ee04d0117fe3f9dfa4fbd7d43e4e8752ab89a3dedb84c09528225cdbc5251b606cffff29c9574ac255f428a3dd1ea8f3478a3bd1da8eb474a39d1ca8e3470a37d1ba8dbfff941cb0a4dd298a1e50ae82d4019f64f5e7853ad9cc4e0e6dd3599a24cbe635305a3fcab6266f7e6e2b0314a689a37094a06de1b687d7ffe8d50f779ed19e8cd465a32518e8c5461a30517e8bd45da2e516e8b5459a2c44dbfff47e7a043e687f42aa0ad0027d73d69e0ceb272f3829b6cd6268732e98ccc128d32b1890bda1b62bf851fa218d9a5141ad8689ef9fffa54d2a226b47ca52d2929474a2a50d28293f49ea4ed27293749aa4cd26292ffff7b552028d711fa20d0b282f4029f6cf627873ae9ccce126df35a9a2ccc2637306a534b1a26ef7f6e330354a889b37114a46e01b7fffc48e50f2da94d4b625af2d696acb525a72d2968cb4259f2ce966cb325972ca964c4e3fff2c79594a7651127392f492646921f90547d63c11cb8db46863191778b145368812db8913da5b60bf751f2214d985131ad0687fff2f19784bbe5dd2ed9764bae5d52e99744b9e5cd2e59724b8e5c52e19704b7e5bdfff96e4b2256729e944c9d24bf24a91ac8824171f68f0c73236f1a28c6c5e22c714ea554bca272f806e3b0394aa89c37194a86e21b8872d15a8ab454fffd14a8a3450a27d13a89b44ca25d12a893448a23d11a88b444a21d29ffff47da34438687d429a0a4ffe7d53d59e04eae72d3819b64d5e68532d98c4c0e8a72d98903d9db5cbf551e220cd945111ac067ffff495a4a524e925491a48523e91d48da46522e915489a44521e90d485a42520e9054abfffd2068d9457a2150b68314039f74f667893af9cd4e166e135b9a34cc6639307a4b4b76248f6b6d92fe548088736714546b81a3
open Friedland.Binary.PivotSteps
def mask := geometric 5292 5508
def z0 : State := (groupRows 5292 54 (row 12 21 21 P) 102 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 5292 mask 64 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 5292 mask 64 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 5292 mask 65 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 5292 mask 65 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 5292 mask 66 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 5292 mask 66 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 5292 mask 66 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 5292 mask 66 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 5292 mask 67 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 5292 mask 67 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 5292 mask 68 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 5292 mask 68 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 5292 mask 69 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 5292 mask 69 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 5292 mask 70 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 5292 mask 70 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 5292 mask 71 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 5292 mask 71 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 5292 mask 72 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 5292 mask 72 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 5292 mask 73 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 5292 mask 73 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 5292 mask 74 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 5292 mask 74 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 5292 mask 75 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 5292 mask 75 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 5292 mask 77 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 5292 mask 77 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 5292 mask 78 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 5292 mask 78 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 5292 mask 79 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 5292 mask 79 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 5292 mask 81 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 5292 mask 81 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 5292 mask 82 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 5292 mask 82 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 5292 mask 84 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 5292 mask 84 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 5292 mask 86 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 5292 mask 86 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 5292 mask 87 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 5292 mask 87 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 5292 mask 89 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 5292 mask 89 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 5292 mask 91 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 5292 mask 91 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 5292 mask 94 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 5292 mask 94 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 5292 mask 96 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 5292 mask 96 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 5292 mask 99 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 5292 mask 99 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 5292 mask 102 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 5292 mask 102 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 5292 mask 105 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 5292 mask 105 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 5292 mask 108 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 5292 mask 108 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 5292 mask 112 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 5292 mask 112 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 5292 mask 116 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 5292 mask 116 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 5292 mask 120 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 5292 mask 120 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 5292 mask 126 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 5292 mask 126 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 5292 mask 132 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 5292 mask 132 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 5292 mask 138 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 5292 mask 138 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 5292 mask 146 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 5292 mask 146 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 5292 mask 156 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 5292 mask 156 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 5292 mask 167 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 5292 mask 167 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 5292 mask 182 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 5292 mask 182 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 5292 mask 201 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 5292 mask 201 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 5292 mask 226 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 5292 mask 226 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 5292 mask 265 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 5292 mask 265 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 5292 mask 330 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 5292 mask 330 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 5292 mask 477 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 5292 mask 477 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 5292 mask 264 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 5292 mask 264 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 5292 mask 1 z45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 21 21 102 P 5497 ops=true :=
  PivotSteps.verify_of_pass 12 21 21 102 P 5497 ops (by decide) (by decide)
    (PivotSteps.append 5292 mask 64 5433 z0 z1 step0 (PivotSteps.append 5292 mask 65 5368 z1 z2 step1 (PivotSteps.append 5292 mask 66 5302 z2 z3 step2 (PivotSteps.append 5292 mask 66 5236 z3 z4 step3 (PivotSteps.append 5292 mask 67 5169 z4 z5 step4 (PivotSteps.append 5292 mask 68 5101 z5 z6 step5 (PivotSteps.append 5292 mask 69 5032 z6 z7 step6 (PivotSteps.append 5292 mask 70 4962 z7 z8 step7 (PivotSteps.append 5292 mask 71 4891 z8 z9 step8 (PivotSteps.append 5292 mask 72 4819 z9 z10 step9 (PivotSteps.append 5292 mask 73 4746 z10 z11 step10 (PivotSteps.append 5292 mask 74 4672 z11 z12 step11 (PivotSteps.append 5292 mask 75 4597 z12 z13 step12 (PivotSteps.append 5292 mask 77 4520 z13 z14 step13 (PivotSteps.append 5292 mask 78 4442 z14 z15 step14 (PivotSteps.append 5292 mask 79 4363 z15 z16 step15 (PivotSteps.append 5292 mask 81 4282 z16 z17 step16 (PivotSteps.append 5292 mask 82 4200 z17 z18 step17 (PivotSteps.append 5292 mask 84 4116 z18 z19 step18 (PivotSteps.append 5292 mask 86 4030 z19 z20 step19 (PivotSteps.append 5292 mask 87 3943 z20 z21 step20 (PivotSteps.append 5292 mask 89 3854 z21 z22 step21 (PivotSteps.append 5292 mask 91 3763 z22 z23 step22 (PivotSteps.append 5292 mask 94 3669 z23 z24 step23 (PivotSteps.append 5292 mask 96 3573 z24 z25 step24 (PivotSteps.append 5292 mask 99 3474 z25 z26 step25 (PivotSteps.append 5292 mask 102 3372 z26 z27 step26 (PivotSteps.append 5292 mask 105 3267 z27 z28 step27 (PivotSteps.append 5292 mask 108 3159 z28 z29 step28 (PivotSteps.append 5292 mask 112 3047 z29 z30 step29 (PivotSteps.append 5292 mask 116 2931 z30 z31 step30 (PivotSteps.append 5292 mask 120 2811 z31 z32 step31 (PivotSteps.append 5292 mask 126 2685 z32 z33 step32 (PivotSteps.append 5292 mask 132 2553 z33 z34 step33 (PivotSteps.append 5292 mask 138 2415 z34 z35 step34 (PivotSteps.append 5292 mask 146 2269 z35 z36 step35 (PivotSteps.append 5292 mask 156 2113 z36 z37 step36 (PivotSteps.append 5292 mask 167 1946 z37 z38 step37 (PivotSteps.append 5292 mask 182 1764 z38 z39 step38 (PivotSteps.append 5292 mask 201 1563 z39 z40 step39 (PivotSteps.append 5292 mask 226 1337 z40 z41 step40 (PivotSteps.append 5292 mask 265 1072 z41 z42 step41 (PivotSteps.append 5292 mask 330 742 z42 z43 step42 (PivotSteps.append 5292 mask 477 265 z43 z44 step43 (PivotSteps.append 5292 mask 264 1 z44 z45 step44 lastStep)))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex5292

namespace Friedland.Binary.Ex4400
def P : Array Point := #[(1730,403959,794773),(1824,441002,42451),(531,1012364,536111),(996,424605,962839),(1606,870164,318047),(1983,499749,375442),(1195,934974,952226),(448,529203,146040),(578,146535,792519),(195,648407,838235),(514,1035217,953939),(1091,1030526,739427),(1660,631141,945990),(301,325214,103561),(1495,77325,942501),(1742,717210,346237),(967,587008,105593),(725,455263,331557),(1252,671533,957362),(419,1013561,579364),(977,464198,907344),(1068,273146,65305),(1649,963081,575353),(1876,14724,97803),(1474,880900,418197),(1455,864913,823183),(1369,655639,1199),(1254,517554,868288),(1777,349318,255760),(1496,341002,737823),(1783,66044,200349),(1879,595079,232474),(489,842369,1014540),(292,842195,569367),(918,95647,84354),(2035,335602,917596),(1041,1046450,978148),(1003,114356,316090),(1129,305231,740884),(256,574034,348915),(1669,967049,566529),(417,1010658,838261),(1236,573813,616162),(590,466605,96084),(1222,836696,403599),(650,603614,253868),(595,192801,198592),(1683,195801,34575),(1255,1028968,688558),(533,499679,72442),(184,711694,794406),(267,919361,156815),(1892,40519,883384),(165,941803,733294),(1891,869648,566861),(1400,410304,878566),(1445,550056,289024),(1069,851055,246942),(1740,225655,938517),(1392,618452,865352),(1946,439798,607855),(564,472450,516587),(1353,672344,1044653),(1435,961483,1030185),(1625,374728,86375),(665,642550,120953),(997,615593,660758),(687,886129,199627),(498,16997,767023),(556,122825,739596),(452,390134,833181),(350,348690,446831),(1671,65214,105495),(1604,153468,896871),(1429,229401,47432),(1674,601743,665014),(1864,982013,560148),(1234,713650,77592),(55,130489,665846),(387,635792,870409),(1180,125510,410213),(188,388120,874350),(2009,121684,38160),(1241,22688,204044),(1969,1017845,193958),(1471,129914,502513),(432,762478,839644),(126,982484,712348),(47,570673,446294),(1271,106431,876508)]
def ops : ℕ := 0x3ffffff0017fffffe003000801000c00500380240140080067ffc01600d007003c02201200a005402001300b005c03601800c806803801e00f808403a020012809004402301500a7ffe02c01580b804e03001300a005e02d01880cc06a03201c00d007803601bfffc07203a01e80f807603f0200104086046021011008e045024012409604a026814009c04c02781480a205702981500aa056fff81680b605902c01700ba05f02f01800c406103181940ce06803501b40cc069fff81b00d606403701cc0e006f03a01c40f207603901e80ea07703c01ec0fa07e041021810007f04281f01100830408210113fff045023810e08b046023411e090049024412609704a026012a09604c8268137fff04e827013c09f05082881400a4054029414e0a3055029815a0a905582b015c0b005902c415e0b305a02d816e0ba05c82d4171fff05e030017c0bd05d83041840c305f83181900c4064831418e0ca065833019a0d3067fffc1a20ce06a83401a40d806b035c1b40db06a03641bc0dd06e03801c20e4071037c1c60e607583941d40ed076039c1d1fff07703cc1de0f007903d81d20f107b83d01ea0f807d03e41f60fc07f7ffc2060ff08004101fa1020808414210106085042420e10b086043821e10d089044422611008b046022a11c08b846823611d08f047fffe1190900484246124091049425812609384a026612e09504c025a13209884e025e1340c97ffc26a1370c804d83261910cb06503301970cc865433419b0ce067433c19f0d006883421a50d186a02521a60d2069c353fff0d506b43581ae0d986bc3561b40d886c03641b50db06dc3741b80dc86f7ffe1bb0e106f037c1bf0e0070438e1c30e287103961c60e507243901cc0e7073c39a1d00e987443a41d40ea84e7ffe1d90eb87603ac1dd0ee076c3be1e00ef07683c41e10f2078c3d01e50f387a43cdfff0f507b03d61ef0f687c43dc1f00f987c83ea1f40fb07dc3f01f90fd07f03fe1fd10087f84001fb101881040e20209d8827ffe205105081841620c106882042020e107884842621110a085842a21a10c8874430217fff887043621e110088844221f1120894446228114889c44c22b11508b845a22f11608c046223211988d846a13afff88d046e23811c88f047623a11f08f448423f120090c488245120891848e248fff892449624c126894449424e128094849e25312a895c4a825612c09644b825a12e896c4bc260131897c4c2262132899027bfff13389984d026a13489ac4da26c13a09c04dc26f13909cc4f427113b89e04ea27613c89f7ffe27f13d8a004f82821408a1850a27e1418a1c5082891450a3051028d1488a5851628e14a0a5451e29014c050852e29a14dfffc53229e14f8a8454429c1530a745402a81518a9c5542a91570aafffe2ac1568ac455e2b015a0acc5742b215a8ad856e2b815e0af45722c115f8b085802c415f0b145862c61920b1c6422c809f7ffc5923201910c8c64a3261958c9c6523281960ca865e32e1988cd065a33019c7ffc66433319a8cfc66c33919e0cec66e33d19f0d086743401a08d0c6883471a30d1469034a1a70d2469e34b1a80d34594140fff8d306a43541a88d4c6ac3581ab8d546b235a1ad8d706bc3601af8d846c8362fff8d8c6ba3651b60d986ce36b1b68da86d236e1bb0de06d03701b78dd46e23721b98ddc6e837b1bc8de86f837e1be8b342863821bf8e0c701fff1c08e107103851c30e287183891c38e3871638f1c68e407283931c8fffc72a3971cc8e607243961cd0e6c73839d1cf8e787423a21d00e907463a51d48e9c74c3a81d50eac7603ac1658507ffe2d01d68ed475c3b21d78ec47663b41db0ee476e3bc1dd8ee877a3b81df8ef85a43c0fff8f087863c11e20f1478e3c61e50f407923c81e58f3079c3cd1e88f3c7a43d31ea8f507b03d71ec8f587b42d40a20b387b63dcfff8f787ba3df1f08f887c03e31f20f987ca3eb1f38fa07d23ea1f60b447da3ee1f7fffc7e43f01f88fd07ec3f31fb8fd47f03f91fd8fe87fc3fc2020ff47fe4012001008806407204901459813c2037ffc814408205903481e40c208104481c412209906482841520b106082e41a20efffc83642220e107c846420212107884242521310a085242a21390b085643021690cc85c43121b90bc86443521b0b5828bfff21f10e887843821d90e487a44022190fc884446222111c88a448224910489844ffff913489444e22891508aa452228115c8a645822c916c8ac45a22e11748c0461231118c96446823292c08c8467169851bffe4b125a12dc9664b925a92ec96c4ba25e92e09824be25e130097e4c326213149844c6264fffc9944c8266131c99a4cb267134099e4d526893489ac4d826a134c9b24d726d13709ba4de26d937c8cc2d50a4fffc9c04e327213889c24e527313a09d44ec27393ac9d24ed27793c09e24f327713d09e44f527b13dfffe4f827c93e89f64fc27f93f89fa5052801404a065022821420a125062859428a1c50c283912c57612b287944bffe50d2881444a2651428e1454a2e51628c1468a365192901478a44521fff947ca4851d292948ca4e52829794a4a5452b2961498a5c53129914b4a6653429c14dca6a53029b14e4a7853d2348b6828ffff0a714eca7e53e29d1504a805422a19510a8c5492a39520a8a54a2a7152ca99fff0a41534aa054f2aa1544aaa5522a99558aae5582ad1574ab655e2ae1564ac055f2b09590ac65622b395a0aca46d16b852cad25662b5fffcad856a2b695c0adc5752b915c4ae656f2ba15d8aee5782bc95ebffe57e2bd9600af85832bf95f4b045812c21614b0e5862c41634b145892c7162cb185902ca163cb225922cb16548d42d90a7964cb2e598fff966cb3859a2cc967cb3c5a02ce9684b445a32d2169cb505a92d316abffe5ab2d296b8b585af2d816b4b625b22d996d8b6a5b92da16dcb7a5ba2dc16ecb785be2df9708b805c32e091d05b014afff9714b8c5c82e49728b985cb2e39734b9c5d22e79740ba65d12ec9754ba85d8fff9758bb65d72ee1784bb45dd2ef177cbc05e22f2978cbc85e932017a0bd45e72f31908bd8645322190cbd65ed2358b702abfff3231904c8e64a3259920c9a64c3279924ca064e3291954ca665132a1960cb7fff32b9958cb265c32d1974cc265e330197ccd26623319990cca66b333199ccd066a33619c0cda66f33919b8be046e1738564ce7fff33b19c4ce867733a99e4cf067a33d99f4cfc67f3401a04cf86833421a08d0bfff3441a18d0e6893459a34d206913451a30d2468e3479a50d2a69334b1a5cd3069934d1a6cd4469c34f97c48ea2db0a67ffcd3a6a034f1a8cd426a93529a90d4c6aa3541aacd4e6ac3569ac4d5e6ae35a9ac3ffe6b43591accd6c6b735d9af0d7a6b835c9af8d806ba35f9b14d846c13619b10d906c63659b28d926cc2f991dc5bc14dfff9b1cd9a6d136717d0d9e6d03691b50daa6d336b1b68db06d936b9b70db66e0fff97c8dba6df36f1b8cdca6e13711b90dce6e63741bb4dd46eb3761bb8dde6f03749bc4de46f337a1bd4dfc5ee23b0b902a9fff16f97dcdec6f837b9be4df66fc37d1bfcdfa7013801c08e067043831c14e0e2e82fafffce1270c3841c38e1470b38a9c50e1a70f3899c58e227123881c5ce3071a38d9c74e3272038f1c70bec46c16e857ce3e727fff9c8c2ae7213921c94e447263949ca0e5472b3961cb8e5a72f3981cc7ffe1563991cd4e6673639a1cdce7073d39d9ce4e7473c3a11cf8e7e7403a09d0ce8a7463a21d1ce9074c3a497ec8f02e90ad1813ffe74d3a51d3cea074b3a91d54ea27533ac1d38eae75a3ab1d6ceb275d3ae7ffcc0a75e3b01d7cec47683b09d90eca7633b49d98ed47673b59dbcedc76d3b61dc4ee07743b91dcceec7752fc91f05ca158fff9de4ef07773c09e00ef47823c21e18f127833c39e30fa07d53c51f48fa87d93e9fffcfa27d63ee1f5cfb67d83ee9f78fb47df3f01f84fc67e73f31f88fca7e43f41fa4fd47eb3f79fb0f1060623c8b982b9fff23d1fb8fe07f13f99fb4fe47f63fa1fd4ff07f73fc9fecff87fe3ff9fe9003fff4019ff500c45e400201100a802403a02101a809405202d01c80c407a04902081140a205902a81340b9e14bf847d176857bffe78d40c206503881e40da06903a81f411a0810428254122089058827416a0abffe78b41320a5060828415a0b906283541a20d905e832419a0e507083741d20ed07883d41f210108283f3c717e08f62ea0adfffd0868444212115090846423a12509484b426a13d0a084c427214d0a485142a215d0ac85542c7ffd0b285a42ea1710b686142f217d0c0862431a1990d0865433a1910d486943721bd0d677b2f7917c59e13f43617ebffe873438a1b50e487543ba1e10e087443b21ed0f487943ea1f1100881fff97f50fe87e441220d108885443a22111688a443223911288f446223512089344a224512489644aa260f2e6072400bac2bbfff44ba26513489b44e227513c8a1450227d1528a345222951508a6451229d155fff45622bd15a8ae45822c51568b345922e51688b745e22d91708bb45d22d517c8c046222f517e8c24609e50c1047e17705808fe796461fffd18c8c746423151948c946623391968cd467a3451a48d34682354903fff46b235cf2a8d446d23611b68d947023751b88de470a37d1c48e347323a11d68e5473a3b51d48ef3cc98249042ec0b0fffc2c42ef474a3b91d88f0478a3c91e88f8479a3e91ea8f747ca3ed1f88f64807ffc2d02f047ea3fd2028fe482a40920c90348224292109604b0a4252c49644b1a5952cc9684b3a5a921879830512205e216d3cda5b52d696cfffa5bd2dc9694b825c92e29764ba25cd2f29784baa5e92f89773cf25efffe97d4bf25fd3009814c426093069874c2a6193149894c6a62d30898e4c826313229934ca2434f3e60c2418bc82c677c4c97ffcf3a9964c7a65533099b4cca65d33899d4cd26793409a44d2a6853589a63d07ffd33e77d4d1268d34e9a84d4a6a935e9ae4d826ad35a9b24d9a6c536a9b64dc26e53769b44859e70c1c48517a859536e9bafffa6f137a9be4e0a7013889c34e126fd38c9c54e6a72138e9cb4e52733ffe9cf4e4a74539c9d04e9274d3a89d54eb27613b89d74ed27753b29db4f0a7793be9e04f1a7913c49073cd183490c2f60b31e87ffe91148827993ca9e74f5a7a93d09e94f6a7b13de9f24f8a7b93e89f04f9fffcf5091448927dd3f09f54fb27ed3f89fa4fca7f53fea0150027f9406a02502a81140ca08503a82522a7a430592105e8164308282d41bfff5052845418a0f5072849420a1350a285542ca1950ba861438a2450d7ffcc24a1e50ea87d446a2050da88544ea22512a8a144ca29515a8b1454a2e516a8c9460a3151b244cf4660f2450bcc2d5fff48da461466a3451c28bd46aa3751d28e5476a3d51e28f947ea405212905487fff48ea459488a48523292548aa475252931496a4d527294149ea5152929514b0a5352ba9554aca5a4929e94c2248b17c05afffe29252ca9714b6a5e52fa9754c6a61532a9894c8a6e53429a54cca6d535a9abffea6c533a9c14eaa6f5388a4d4e4a7a53b29dd4f6a7853ca9f1502a7d53f29fd504a805422a195069263d7184c91a2fb0b77ffd50ea935462a3951ea8d5482a49522a9554a2a5952eaa054c2a65542a9a551fffd548aa75512a9550aaa6554abc1556af155b2bcd5e4af457b2be15eeaf557cabf55f4afc580aad12387a630b12245f2169495fffd5f6929583ac115fcb0257fac01610b06582ac29612b0b587ac31624b0dfffa49161cb104872c4562cb1458dac55626b1a58c2c7d632b2058e2c8563cb1d5912c9964ab2355aa49cf4461424e0be82f9fff5542c9164ea9b594aca9650b2c4972cbd660b31596accd66cb325972cdd66892cfffacd5670a9d556ace5674b3b59e2cf967ab425a0ad11692b405a2ad1d686b465a52d2d690ab74941ea8c3248c17e05b0bfdfff487a45d538b4c5a6ad3969eb515a82d596a4b555aa2d5d6b0b5a5acad712546185aefffd25ab5b5af2a796beb605b12d8d6c2b645b2ad996d0b6a5b72dad6d2b705b62db55649193c797fc8e42e20a97ffd510b715b924c96e6b6f5bbadd16f2b785be2dd96f4b7f5baadf96fab805c0fffd272b825c1ae15512b845c42e1970eb895c62e3571cb8a5c92e2d726b905ca2e4572cb995cbaae52707a930e12745fa17dfffaae1730b9a5cdae7173ab9f5d0ae8972ab9e5d02ea174eba95d22e9574cbaa5d5fffd574bad5d92eb175ebae5d8aed1772bb05d9aee1776bba5de2ef577cbbf5e12f05786bc555da4c0f5661a2478bf82deaaa5e3aab3ffeaae5e22f1979abc05e42f29792bd05e72f3d7a8bd25e62f457a6abe55e2f57ffebda5ec2f594c0bd75eeaf657b6be15ef2f717d2be35f02f917c4be55f3af997d6aaf48d1e40c004701700543ffebb55f418b17d4bf05f8afb17dabf55fb2fb97f0bf46412fdd7f2c965fd2ffbffe6155fe2fed7fac01604b001818c025db2ffd814c10609b205906c0b640321190cc85643b07959094c3de18b493e30f0bffffd57a934601b225910c8a647322d918c8f64a3235930c9764cb27192ac9a6547ffd274ac064eb279944c0d650327d936ca1654b28d956cae65532f595eca664932b195acb260e2b052667af30d92405fe170658b07fffe30c56e32c1966cb565a32dd96ccbc65d32f997ecc06613315994cc3fffab0998cc20663b31054acc16673321992ccb66833459a4cd366a33619aacd966b38419b4c21561a534f7c62e24f0c382fc9204917ffd7e446f66eb08d9aecdb60eb3719c8cde66fb3959cccf071338959ce94e24724fbffec22674303d848ce2674b3a99e4cef67633ad9dce4c679b3c5c24cf671233b584aab048f1e44c024711708547ffe61d3d6ab259f0cf967d33f59fec2667e33eda00d02680b411c76d21713b3f8f61fff6139809a06ac4682b41da1ad066863429a22d0e688343da24d19689b459c26e2869030a559493b3d898809223010b8a4c527bfff602b451a2ac0868bb461822d1a691b479a44d246933859c28e11692a4ffffe93561430c1a36c0e693b4a1a54d2c70cb8a5a52d2f726b939c54e3a70abed1c70d2e6242b312807b230f9248600172fffb054604d2b5f7b4b5a68abf69c34dda76d3569b34e5a78e397163f29c78e3d186fffd596c2c69930ada74d3e6a134f5a7ee18716b505f90e3e7eeb945f6ae1c7e4b981a8cc3256824f0f586212498c0c2e6c3161a311da92d436a03521a96d4cfffb93da9ae407293951f70eb080d3f71fbdfff61ab52986ed4f6093541aa2d526ae3575c56e5073139d9c7efe27e73ee9c2f004758b585888add4a91ef4c644a2189060bffea8a56f3579a9ce2e717b57dc60d6072ab985cb0fe0732bf31cc6fb67f8bfc3ffed626b1aac5ac8a8b6b435a5acae5373a3ad1caeff6802b90dfbefcb7dbb86dfe6e666b3b1155c29513df98bc9423110c09f0bffed7073cb5c5ae4e756c2b9e1acce9d74e3a7a00ce9f7fa4061fe501b80cfffdaecd7d3c935d1b0ed737213905cace77759b99200f0087fabf85f9afb970d4075d44d99625ab8129e7c031812806201806bc3019aeffff539b619af2d847223629cd2e88745c07a01301c816c10a08302e6aa2b3daf6c496cc399fffed886cdbb21d40e8c8184082014ff87f23f41f78edc821bbc1b1ac0453a2390ea85c421a0a90229fff31124bd854d6a6c4b0d9cd6e7a73f39edf50e7d7d33e95f48fa37d13e85f41fff30f24d9870c4a74035d5b5ae89750bb1608902c80fc02dfeefe37e7beeddb2fa7776b6698b0adf4a81f10c624a418a06115a4c3373e3acbffeeb675ab119cd0d6b75c40be081048822c1620af05682ac1515c5fff735313db80c14751baddd88ed8776411a0650218063fe5fcafd17debea60b2f286d6316d59a9413da988c92a3050bafffdaf891f3d9b671b16d8c7363a29d48e8f7663b2dd74ec97823b1dd8cf017801f07ffed90490b555e56d916d03aeddb6eca75cba95d1ae827373969c8ce3270f4125e06d9e62cab392847b6312925860c176fffb5595a2c3a6abb675af4d7e6a9b689b42d8e6cfb695b5cda76d7b705baadd4fffab5989adb06dc3691b24d836b7356da8ed3368fb42d9eece3667b2ed94ec9381a3b75b84c4e571a54cf866332518c4c307fff6263b79db4da6766bb815a6ee176fc036109033823c2060bb07f83f41f60f9fff56aba998b4dc375e3b89ddcece781416e0950368114039ff4fe67e93ef9f5508579537598a0ae44aa9f14c684a518a8615831fff616b179b1ee8e6cbbaa1cfeeef778bbc9e36f1a78cbc61e2ef1678abc5182dfff62936a985cf2c6da3c19de6ee47683af9d56e90741b9bdcb6e47719b87e100f1e6ebb1755a89443da18909283040ba2551b6adabfffba5dd2cdb174a3a4dd24e917553b3de5ced37aa3d4dea4f517a87ffd286dc66ec368de52f1d783bbd1dcced27603ab1d30e847383971c90e347104209eacdb261dab992ac7c631b129862c18631afffd8aac3c6ad364ddd0ea775fc16a10d05c84bc25a063094849c24a123090fff9899834c5c6db3c31e68dc48443c820c104c81c4092020ffc7f43f51f80fac84cbd71bb4c545742560f906382540c60311fff6e2bc21e12dc97873c160e8ef582f41c60e106f83741b60d906b83541a60d0dd9773bbdbffedb37853c8e12b087796c17e097037811c03dff6fe77e9befdf570727aab71d87aab34919e4cc06473171854daded8262ffffdafedbe6dcb781bbedde6eeb771bb6dee6f6b7b1bd6dea6f4b7a1881fff6f13731b78da86ca3601ad8d586a234c1a38d0867a3381998cb86523242138ef86fa31915b09453dc18a09303080bc7ffd290c176cb3729e16f10858426e1350ad84c42ae1550a9854429e14d0a58527ffd28cc616dd37bdeaef3184ec20e0eb061826c0d604b0117febfa5faafc17d6c2bde1edcb60cab952b67cb31d92ac63618bfffb0f9e38f2f77d3c8a1130c4856430a1830c085fc2fa17b0bc85dc2ea1730b8fffbb51df8c397923d6615d09e84541da0c504e81cc09a024ffe7f53f59f84fae8633cc9be2c625762570f9863c2560c70319fff3bf2a7de70f3779b36dde90ee37a33d15e88f437a13d05e80f3f79f3cf5e79fff6e42b15eb477f799bc7de1aef7772bb45d7aea974aba05cdae59722b8c5c3b0737a3b7c98c0ae74ab9f1cc6e4a718b861fffec56620b1f18a2c63632b1e18eec7663ab1d18e6c72638b1c18dec6e636b1b3ffec66629b10d85ec1b603afcd7bebcb5dbae8d71eb7b5b3ad4d67eb2b58bac0e074f4a6e6b1e55d29593e498e49523190c4fffd58cde17ba3bedee4ef97b83dbdedcf6d7b63daded4f697b43d9deccf657b22badbe1fff7ac3d31e60f25788bbf5dd2ed5760bab5d32e85738b975c92e35710c2c5ee6de762bab1d26e7a730b921c5ee1676e7b73bffede46f1b799beae08703b819c0ae04701b809c02e006ffb7f9bfadfcfffb7cdbcadd16deb6a5b2ad816b6b565a8ad3168eb4259eace1666b2e594ac91861bd6dc14c7a5752568f9463a2550c68315fff7a6bd79ec0f5f85944062010ff87f43f61f90fb87d43e61f10f787b43d61e9fff79abdc5e42f49862c2d614308d83cc1960a303d814c056002fed7ecbf15f631057aeb8258faaed4ae9f34c7a4ad18e8635ba7fff878b74187f0ee876c3b21d70ea874c3a21cf0e6872c3921c70e2870c381c19fff8823109ba50c885a4282119078832414207902880a4001fd8fd87e23ec21e0f616fc31a15b494a3dd18a893430a0bd31effff12d896382e205129894449e24d125892448e245121890447e23d11d88e7ffd8d510687937da1950b6851423a0f506682940fa0550168013fb9fb4fc67d944a9eeae0d63f2bb92bc7ce31f12b863c18efffb7e9e72f887a5be19f0af847c1be09f02f807bfbdf9efaf7c7bdbde9ef2f787077ffdeecf627a73ce9e4cf1277f3ba9dacec27573a69d0ce7272f3929c6ce22864be25bf2c6956ca524f7262924c8c242f3fff7cf3e75f38f9b7cd3e65f30f977cb3e55f28f937c93e45f20f8f7c73e35f19fff7c53dddec6f4f79dbc9de26eff775bb5dd86eaf74dba1dce6e5f725b8ddc4712e7cfb83d8feaef4af9f3cc7e4af18f863db7f0de86ec373fff0da86cc3621af0d686ac3521a70d2868c34219f0ce866c332257fff881c3bdb770c7859c27e117077831c13e077027809bffdfd6fd77e1bebe1b6f876fbb19d5ae9473db989c92e3070bbfffe23511988c445e22d11588a444e225111888443e21d10d886442e21510988444bffff107879c37e1970b7851c23e0f7067829c0fe057017801bfbdfb6fc77d9c46df16dfb635ab6d2967bb315926c61617b
open Friedland.Binary.PivotSteps
def mask := geometric 4400 4590
def z0 : State := (groupRows 4400 51 (row 11 20 20 P) 90 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 4400 mask 94 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 4400 mask 94 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 4400 mask 96 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 4400 mask 96 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 4400 mask 98 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 4400 mask 98 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 4400 mask 100 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 4400 mask 100 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 4400 mask 102 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 4400 mask 102 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 4400 mask 105 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 4400 mask 105 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 4400 mask 108 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 4400 mask 108 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 4400 mask 111 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 4400 mask 111 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 4400 mask 114 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 4400 mask 114 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 4400 mask 117 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 4400 mask 117 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 4400 mask 121 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 4400 mask 121 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 4400 mask 126 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 4400 mask 126 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 4400 mask 131 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 4400 mask 131 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 4400 mask 136 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 4400 mask 136 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 4400 mask 142 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 4400 mask 142 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 4400 mask 149 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 4400 mask 149 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 4400 mask 157 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 4400 mask 157 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 4400 mask 167 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 4400 mask 167 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 4400 mask 178 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 4400 mask 178 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 4400 mask 193 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 4400 mask 193 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 4400 mask 211 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 4400 mask 211 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 4400 mask 236 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 4400 mask 236 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 4400 mask 271 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 4400 mask 271 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 4400 mask 326 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 4400 mask 326 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 4400 mask 433 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 4400 mask 433 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 4400 mask 560 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 4400 mask 560 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 4400 mask 1 z26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 20 20 90 P 4583 ops=true :=
  PivotSteps.verify_of_pass 11 20 20 90 P 4583 ops (by decide) (by decide)
    (PivotSteps.append 4400 mask 94 4489 z0 z1 step0 (PivotSteps.append 4400 mask 96 4393 z1 z2 step1 (PivotSteps.append 4400 mask 98 4295 z2 z3 step2 (PivotSteps.append 4400 mask 100 4195 z3 z4 step3 (PivotSteps.append 4400 mask 102 4093 z4 z5 step4 (PivotSteps.append 4400 mask 105 3988 z5 z6 step5 (PivotSteps.append 4400 mask 108 3880 z6 z7 step6 (PivotSteps.append 4400 mask 111 3769 z7 z8 step7 (PivotSteps.append 4400 mask 114 3655 z8 z9 step8 (PivotSteps.append 4400 mask 117 3538 z9 z10 step9 (PivotSteps.append 4400 mask 121 3417 z10 z11 step10 (PivotSteps.append 4400 mask 126 3291 z11 z12 step11 (PivotSteps.append 4400 mask 131 3160 z12 z13 step12 (PivotSteps.append 4400 mask 136 3024 z13 z14 step13 (PivotSteps.append 4400 mask 142 2882 z14 z15 step14 (PivotSteps.append 4400 mask 149 2733 z15 z16 step15 (PivotSteps.append 4400 mask 157 2576 z16 z17 step16 (PivotSteps.append 4400 mask 167 2409 z17 z18 step17 (PivotSteps.append 4400 mask 178 2231 z18 z19 step18 (PivotSteps.append 4400 mask 193 2038 z19 z20 step19 (PivotSteps.append 4400 mask 211 1827 z20 z21 step20 (PivotSteps.append 4400 mask 236 1591 z21 z22 step21 (PivotSteps.append 4400 mask 271 1320 z22 z23 step22 (PivotSteps.append 4400 mask 326 994 z23 z24 step23 (PivotSteps.append 4400 mask 433 561 z24 z25 step24 (PivotSteps.append 4400 mask 560 1 z25 z26 step25 lastStep))))))))))))))))))))))))))
end Friedland.Binary.Ex4400

namespace Friedland.Binary.Ex4212
def P : Array Point := #[(6918,100990,198694),(7293,110251,10613),(2122,253091,134028),(3981,106152,240710),(6421,217541,79512),(7929,124938,93861),(4780,233744,238057),(1790,132301,36510),(2309,36634,198130),(777,162102,209559),(2053,258805,238485),(4363,257632,184857),(6638,157786,236498),(1204,81304,25891),(5979,19332,235626),(6968,179303,86560),(3868,146752,26399),(2899,113816,82890),(5005,167884,239341),(1676,253391,144841),(3908,116050,226836),(4271,68287,16327),(6595,240771,143839),(7504,3681,24451),(5896,220225,104550),(5819,216229,205796),(5474,163910,300),(5013,129389,217072),(7108,87330,63940),(5983,85251,184456),(7131,16511,50088),(7513,148770,58119),(1955,210593,253635),(1168,210549,142342),(3670,23912,21089),(8137,83901,229399),(4162,261613,244537),(4009,28589,79023),(4516,76308,185221),(1023,143509,87229),(6673,241763,141633),(1665,252665,209566),(4942,143454,154041),(2357,116652,24021),(4885,209174,100900),(2598,150904,63467),(2379,48201,49648),(6730,48951,8644),(5020,257242,172140),(2131,124920,18111),(736,177924,198602),(1067,229841,39204),(7565,10130,220846),(658,235451,183324),(7562,217412,141716),(5600,102576,219642),(5778,137514,72256),(4275,212764,61736),(6959,56414,234630),(5567,154613,216338),(7781,109950,151964),(2255,118113,129147),(5409,168086,261164),(5737,240371,257547),(6499,93682,21594),(2657,160638,30239),(3985,153899,165190),(2747,221533,49907),(1991,4250,191756),(2221,30707,184899),(1807,97534,208296),(1397,87173,111708),(6684,16304,26374),(6416,38367,224218),(5716,57351,11858),(6694,150436,166254),(7455,245504,140037),(4933,178413,19398),(219,32623,166462),(1545,158948,217603),(4719,31378,102554),(750,97030,218588),(8033,30421,9540),(4961,5672,51011),(7873,254462,48490),(5883,32479,125629),(1726,190620,209911),(501,245621,178087),(187,142669,111574),(5084,26608,219127)]
def ops : ℕ := 0x2ffffffc001fff000800c00a004003002401000a006002c01a012003803c01c011008004c02801600a807402e01900d806003401cfff808003e01e0108088046025013009005002701480ac05402c0177ffc05a03001780cc06203401900d407003601c80dc07603c01d00f407e03e0210104086040022012408c045024011c09604cfff813809a04a02801440a405302781500be05c02a81600ac05702c816fffe05a02e81800bc06603101900ce06303401840d206503581a80da06f03701c40d807203981c00e807603a81dc0f007a03cfffc0fa07c03f820c0f608104382000fc084041021810a0880448234115fff047022c12208f048023012409704a024c12a09604c827c13609804e827814009a04e02901460a105102981540a70540294153fff05582b015c0ad05982bc1620b005902d816a0b705a02e41740bc05c02f8183fff05d83081860bf06003141880c7063032017a0c9065033c1960ce06683441a00cc069835c1ba0d206c03541b20d606dfffc1b40df06e03781c00e207183841ca0e607403901d60ea0767ffc1dc0ef07803b428e14607885102901450a4853829414c0a5853429e1510a985482ac1500aa05602aa1570ac85682b60f30ae0577ffe15e0b085802be1640b505942c416c0b3058c2ce1680b485ac2da16e0b905c42dffff0b805cc2ea1740bb85e42ec1780bd85f02fa17e0bd060430417f0c006143061840c30620312187073863431418b0c77ffc31818f0c8864832a1930ca06583201970cc066433419b0ce0677ffe19e0d0068433e1a20d1869c3501aa0d2069434c1a90d586b035c1af0da06b43601b10d986dc3641b50db03cbffe1b80dc86ec3741bf0de06f83801c20de87043861c60e2072438e1c50e67ffc3941ce0e5873c3901d20e687403a61d10ea07543b21d60ed87683b01d70ee07743bc1df0f007a43c81e20f087941ea1e3fff87983ce1e80f507ac3dc1ed0f807c43de1ec0fa07d43ee1f20fb07cc3f01fafff87f03fa1fe0fc87ec3fe2011000808406205102082040e206105082441620c106883841e21010908444280f7fff884c43221c10b085c42a21a10d887843e21d1100884444224112888fffe22b11388a045c22611488c045822f11508c846223411988d446e23914408ec5162361448a2851c28c1478a3452223a07b7ffc5242931480a5852829514c8a6053a29714d0a705422a314f0a6c53e2a01520a8bffe2a51530aa454e2ad1540aa85562af1560ac05622ae15b0acc56a2b81590ad057c2b715c8ae85782bd11e83e45762c0160fffc57e2c21620b145902c61668b0c5982c71650b405922cbfff8b3859e2d21688b545a62d416b0b5c5b22db16c0b745b42dc16f0b7c5c22e21700b8c5cc2e41738b945d02ec17509041fbfff1758ba45dc2ef1780bb45e82f11798bc85ea2f717c0bd85f42f917e7ffc5fa2fb17f8c1c60230017f0c0c6043041828c2060c30a1878c3061230b1870c4061a3131890c4462831618a8c5c4800fcfff8c6463031b18d0c7063a32018f0c8463e3231930c8864a3241938ca7ffe32a1940cb065c32b1980cb46643331988cd065e33619b8ce066a33919d8cf067c33a19e8d006823431a10cfc68c23807a0d146883481a57ffc68e3491a58d3069a34f1a90d386a03511ad8d506a63551ab7ffc6ba35e1ab8d646b03601af8d686c23641b10d9c6c63651b30da46d036a1b58db46d83731b78dc86e036e12103fbffe3741ba8dd86f037f1be0de86fa3791bb8dec7983d41e68f3c79c3d11c28f4bffe3d51eb8f407a63d61ec0f687b23dc1ed8f747ca3de1f00f8c7be3e71f10f847c83e61f40fa87da3e91c2091c2063eb1f60fbfffe3f21f80fcc7dc3f11fa8fdc7e83f61fe8fe87f23f81ff0fec8003fc200fffc7fe402202900c80e409203101081440b207102081840f208104482440d20c104c82841520b0e004780f820bfffc83641c20c908083441d20f108484641f211109884842521390a8853fff21410b085a42e21790c086643121910d485643421c90e086c43b21b90f887443f22110f487844022191106fc24307ffffc882448222911c894449225913488c44c22711488aa451229913c8a0458fff91588a845722e116c8b445d22f91648ca45e23011908c6462230919c8d046623591a88d846e23691a48de3861228407ffe47023891cc8e847523911d88f247723e11f88f647823d11fc90447d242920c901fff242120490c487244122491448e249923c916494246124891a49824b925892a49924d926893849f1c48920209fff252928893a49e251929094c4aa25392b49504a925612c09664ab25712bc9624b425b92dbffe4b225e12e497c4ba25c12ec9844bd25f930c9804c526213289824c9265944499051225a8dc445a0e92881457ffe51428c9458a2e518289947ca3451b28e1480a3a52228f1487ffe5252919490a505292939498a5a52b29794d0a5852e29814a8a6453129b14cca7253529c14f4a6e53b29d131870223e07d7ffca7c53c2a21500a7e5412a19514a845472a31524a9e54b2a41528a9bfff2a61544a9c5502aa9548ab45572aa1558aa65592b09570ab65582af9580aba55e2b11598ac85632b6159c99a38b125841cad056d2b57ffcad256b2b815b8aca56f2b995c8ae85712bb95d8aea578fff95e8af65792be15f4b0057e2bf9604b0e5862c11610b065882c29630b1258b2c51644b1a58f2c71648b204cc1c389102005932ca165bffe5972ca9668b3059c2cf966cb3259d2d01678b445a12d2969fffe5a42d316a0b525a32d596a8b5a5ac2d716bcb605b32d896c8b685b52db16dcb725ba2dc16ecb7a5bc2678e2049a109fff96f8b7e5c12e0170cb845c72e29718b885c82e49728b9e5cb2e61737ffe5d12e99738ba05d22ea9760ba85db2eb9758bb45dc2ee9764bbe5e12f01778bca5e22f197b4bcc5e72f41344718249082fffcbd25eb2f517b8bde5ec2f817c8be25f32fb17d0bf05f72fd17d4bf9fff2fc97ecbfc5ff3001810bfa601301981cc046053031830cac65532a1828cb265732c1970cb465b32e98349a038f1290438cc1fff32f1984cbe6623319990cca66633419a8cce66b33699b8cd266c337fffcce067333899d0ce467533b19e8cee68033d99e4cf067c34099f4cfc67f3419a08d0c6853441a10c124ce1c50918205fff3439a24d1468c3469a2cd1c68f3489a40d2469334b1a50d2a69734d1a6fffe69834c9a70d3c69f34e9a8cd406a13511a90d4c6a73529aa8d566a83549ab0d5a6af3599ab8d6060e2690e38494106fff9ad4d646b135d9ad8d686b835d1afcd6e6be35c9af4d786c03619b07ffe6c23629b10d8c6c83639b30d926d03651b34d9c6d13659b4cd9e6d736a1b48daa6d836b1b68db66dc308136c72e253087fffcc1e6d936f9b74dc06de3711b8cdc86e13729ba4dcc6ea3739bacddc608376fffcdd06ef3761bc0de26f237c1bccdec6f737a9bd0df26fa37e9bf0df66fe3809bfce0470338298449a638d12a0440e00704fff9c24c247073831c20e1470e3881c2ce1871138a1c34e1e712fff984ce2a71b38b9c4ce2c71838e1c68e3a71e38c9c7ce407223909c8ce4a7243931ca4e5872a3981c9cc2a4d51cb095422272efff9cd0e6272d3959cc8e6672f39a9cd8e7073739c9ce8e7673c39efffce7e74039f1d04e887423a19d1ce8a7493a31d2ce947483a61d48e9a74e3a81d44ea67593cc1d5cea861426a0e40498108fff9d54f3c7993cd9e68f387a33d09e7cf487a63d01e88f4e79d3d29eb0f53fff3d41eacf547ad3d71ec0f5e7b13d99ec8f687b73da9ee0f6c7bc3dc9ee8f7a7bf3dd9f00f8475830b13687302560897ffc7327be3e21f04f8a7c33e31f1cf907ca3e49f2cf9c7d13e61f34f9ffff3e81f5cfa63823e91f54fb27d63ef1f60fa87dc3ed1f6cfba7df3f01f88fc27ed3f19f90fca7e63ab185c9ba39a12c8457ffe7e73f51fa4fd07ec3f59fc0fde7ee3f89fccfec7f23fd1fd0fee7f9fff9fe0ff67f53ff1ff10008023fea004ffe804401a01d00c808402a02501680d406203d01480e4089d68c304de1ce896c22ffff40c204102681240b205102a81740d207103281b40ea08503c81f410208d0488254117ffd04e826414a0a105482c41720b506083141920cd05e82b41a20e106c83541ba0e8e9e60b2638e0c47e0fb41e20f7ffe83b41ca0fd084841420210d07c845424211108c849425212fffe84c426a11d09e85042921390a685142a21550ae85942b21610b485e42e21750c486442fa1a10c675c30f937c736257089fffd0cc861433a1950c086a434a1c50da86e43a21c90de86b43821cd0ebfff43b21e90ee87943e21e10fe87b43f220510087d4452209106885442221910e88c44422351288893b118809b83a112e8464c3c899445fffd11c88f44aa25913089a44ba37d1b88dd470a3811c48e4312fffd1cc8de44da38d1ca8e8473a3a51d88eb47723a91e48f0478a3b51e68f5477a3d11ec8f744e9d6cc484e01ce0960229fff27098891f28f847d23f51f690247e23f91fe900480a415210906481fffc9ca621483a41121290a487a43121a90e488a441224913485a45122c91748c247122a91948d2278ec86232710e784b4116450246d23c91dfffa48523e922490248d250927492a49924892c494a4a913892efffa4ad25a92f49824c926293349a24d526c93849ba4e927893b49ca50127a93e49fa50513e763314138c74025c08c2241285fff454250d2889454a3a51929294a4a4253529694f4a8254929c94c4537ffd2a68914a8a5552a89564ac255d2b295b4ad258d2b895d4af25952be9624b425812c28a93b3189c9cc3a212f04692cc967fffa5912d296b4b6a5a92d896e4b7a5c12e29724bc25d12ea973fffa5d92f297a4bda5dd30097c4bf25f530497f4c0a6113069854c3262131298b4c6262931a9874539d94c4c4e41cf89802388aafffa63d31c9914c9264d3289904cba6553329964cd26813369984ce7ffd15e99e4cea6893489a34cfa6a534a9a74d0a6993549a84d5a6b135a9ae4d7a6c93629b34dba2acece6292750e984c411e3b426e536dfff4da26e936a9b84dea70d3769be4dfa70138a9c14e226f138dfff3b527313849c74e427453929ca4e5a73539e9d34e727413a49d44eaa8813d4a22513276515c76b31893b4748265090fffd3b09db510a895446a24513a8ad458a2851728b545ea2a514a8c1467fff4eea7ad462a3451b28c9474a3551c28dd472a3c51da8f5482a3e52128fd48ca43520291d3ac8ac3b698a89d03a81320483ffe49042da91148aa4d5242925498a4e525294149ea4b528a9494a6a54fffa2c14aaa5652c295d4b249152d29714baa5b52f29854c8a5f53029894d0a66532a9a54ce9da4599dbcc564e71d1897c237fff531a9b94d4a6b53629bd4e0a73538a9b54eea7253a29d94f0a7553cfffd4f4a7b53e29f54fea7e5402a0d504a815422a1550ea88545aa19512a8c5452a3551ea8e4ef22c8ed262c2780ea44d01244f1fffd524a9054c2a45526a9754e2a5152ca9554eaa65534aa154daa7bffeaa054fa785548aa2551aa9d54aaa9555aa99554aac5542ab955aab1557aac1564ab455aa7b516a77031693a474a26108efffd566ab755caae1576ab655e2ae93c4abf55f2af5580ac15612b255889effffab0d58aac75632b21594acc566ab4159eacb5692b395a2ad4569ab555acad956d2b613d88b13b618b89d83ab133848cebbfff4eba7715aeadf56e2b6d5bcae1572ab815c6add5722b995d0aec4f91db95dffff4f82b9d5d4ae9576abb95e0af1575abe15e4af557b2bdd5faafa580abf15f29df4509d80c384d81c88940219fff57fac015f69f457f2c0d60ab06586ac11604b0b5872c2961eb11589fffd3ecb0c5882c4960eb1458b2c5562eb1958c2c6963ab1c58f2c8163eb21591ac896c8b254f722d0ee86352778eb04d2125fffacbd6ccb655b4acc16ceb6a5b5adb16dcb685b82dc96e2b6d5b7add96e7fff59a2dd16f0b775bcaded6fab7c5bd2e056fcb7f5c22e01706b855c42e09716b8659727e117077731813c475a26a0932c91712b26fffaca1718b8a5c72e3d722b8d5c92e4172ab935ca2e6972eb275962e6fffeb9c5cc2e595c4b9d5d02e7973eba15d12e8d74aba45d52e9d74cbac5d4aca53c08a23af18689ac392127042bffebad5d81dc9750bae5d9aec5764baf5dbaed9770bb45daaef177cbb9fff9dc5776bba5e1aefd780bc15e12f19790bc45e2af1d794bcb5e62f2579abce5e82f4d6629f14569dd8c644ee1d50998245fff599acc97a2bd45eb2f5d7a4bd85eaaf697b6bdf5ecaf717babde5f27ffd66cb355f2af817ccbe75f52f897c6bf75f5afa17d8be95f6afc97dcbef5f82fc57e8b384fe22e4f106442790ef04f01345faafe3ffe50059cafed7ecbf95feaff97f4c005fe2ffd80cc01602301fffeb3c6013021814c09250b02d806c126063039820c0f606b055826ca860cb05182cc1159d27f517a779323140877c27a09b27993d1fff60d1865838c1860eb06d83ec22610b08d840c26615b079848a10319a7ffffec2861530b185ac2761730bd860c3161930d1866c3561bb0d9878ccf61eaca93c88a33af986c9ae393127842fffe3ae45f2d01884c4561fb0f9954c4e654b2ad89ec5065db2b59bccb045dfffd8a23946562ced95ccaf658b2c9966cbd65ab2d19beccd65c32e9978cbf670b14968ea0145b1de8c6e4f31d789ac24e9f54fbfffd872cc165f310198ecc2621b30198ccc3662b311994ccc6672803ffe9f962a314d9a2c4166833499a6cd466e33559accd96f63381be2ce26ff338d8aab4450122fceea63427a0ec04d8128fffb11cc6ccd7612b3919b0b37672b3999cece8674b3a99e0ceb678b840c71fff5a0b15d9dcc5867933cd9e8cf667ab3dd9f0cf967d3401a06def67db45d9fac605a127f917477b31c93d476226d094b1598c2c736813411a0ccfc683b417ffed27684b421a1ee0172c37fde61fff62cb4298b6d0d6223449a16d0c6f73465a28e1368abcc5eaaf427093cc9cb2d286312d514248cc3c5191ca063bf13d84dfffeb085a33459a36d1868f3469a38d1f6f93855c28f467113d11e86f78fffb439a4cb2b690ac25a54d2d69034a5a58df0695b4b9a72d2f70037b5a62e2569931d16a4a0e4651e18c844fe1dd09d82648cefffb4d9be6d3a6fa388db00df6699b891c4cdf57aa38d1eacf797b37ffda70d3e45234eda7ed306a534f5c04e1671438a5ef4f6779a3d15e66f7b71c352d8e4b53507a32cf0e64327f8eec4ee1336a7b0e9a79fff579b535a98d51715b5b9aa0d6f71b3df1f3ef687c53e2da84b456ae318dabcd81fffb581aa4d70716385df18f7e7b4bd5de90f367ce38ddaeac3857a26c10d87282f212806b821806a7ffcef89f362d3475a48c5c6a0354da9cd5d6aab559ac2d67702b80dc11fff3bc27e98c8c75713b57dae2d62708b8d5f3cf8e7bebd61eb2f4779ab819c30d92632ad594268d03c59920a083c013e04e1690c68702396fffee5c72f31d9c72d5472d3dadf1efb27d13ec1f3afae5abfffdc54c7b6b9b119c0ee3a725ba05c78fa07c83dfded8f5b7a4bcddf5ee5d6b2b219686a034619df4c764f71d989bc257fff6b32795180d746b1b5e5c34e3e73038edcdeea5730b9b5cd8e6b735233fffed574f3b50dd88d786b939c1cf8e6e72fb919c80e2e70cb829bf0fa375035d98ccb4c50222f0efe63c27c0ed04e012cfffb511182c796a2b60dac8d686a0b609b0ed866c43611b0ad8d6ca364fffe8c463bb62db38d8a6bd35b5ab4d4969bb495a26d01677b375996cb97ad39f9b4cc7a5aaa84519a789322940477a27909afffd8f0e7d73fb631ce2e825a4ba0dd00f6d7ec3e85ed4fb57ea3f4dfa5fff5a5b92190eda47313a11d1ce727483ec5f48f927c03db9eb8f4a79c3f65d44db663e2d6142a8d13c61924a0a3c113e84e5895fff62eb221aeee4a6bfb925c7ae91747ba49d6eeb675abad1d66eb26247ffd8fcd9062f3b15b30ea1749ba19ce8e64723b905c5ee1d705b7e5faaeba6dbb211694a064611df8c744f61d909b8254a146ccb647ffee5370e3655ca0e4c7273935ca4ec6739b9dddd4ee97747ffd40ada86dc3625d90eb97523a51d10e767333951c84e3070f3831bf4fd677636598d2b5a50b2348f1c64a2830f084fc13a3c6fffd902c6a6a435edd14e4f732becdfb4fb47f4bfa1f1afe67f2bf93ffe7806263215b34eaa7673695fb8ebc7dc3e99f28f827b83d79e98f3a7f5bbc9b74c805ae28611a8790326142078828009e7ffdb4eea6753b6add58ea37e53a55f6cfc77e33f15f88fc37e13f05f80db9744ba5bffed977543afdfcefdb763beddf4af937c0bdbdebaf4b79cbf21dd6da9635acb53d28a53b098749b23951288435ab6d6c644fffdad2da26ceb701b7edbe6deb6f1b76dcc6e5b729b92dc86377ffdb84dae6d03639af8d6a6ac3519a68d2268833f99d8cda66432d9fdce986e9323969ca074631e08c7c4fa1db09c825dfff5053125afcdac754baba000fed7f63ff5fd4ffb7fd3fe5ff0ff77fb7ffd410c8b6cf3735ddaecb7f7bf5df96fb97d3be45f06f717afbd35e76fff756b6b5896b5950da35cf2664f2858f1c50613ffffb1b1d70ec974d3af9fbb0127fe404201f00e806c03201700a804c023ffee7874e319dd80eef7ff3fc1fbcfcc7dd3ea1f2af847b93d81e9cf3c80a3b31b9ec8c5b028711b079432814307902840a07ffd124b1b7693b45da0d9b7703a15dbcedd76e3b6ddb4ed976c3b5ddadfff6d52cf5de0893766baedd56e97743b9d5cc6e5171fb8b5c36e096fbbf25dbedd06452d6d42e8d33c7992ca0e3c313f84efffec82637b2918fac8d647b28193ec9e64eb271936c9a64cb26192ec96fffb2418fec7162fb135876c2960bb0157e6be15e7aef5756b995c3add5f2cee26d7b2856baa1946a9e44c9a5091e28a0427bfff59f3705e10e9b7833a65e08f037813c05e00eff77f3bf5df8efb77d2d7db9dfff7773b91d94ec1757ba75d16e79733b955c86e3170fb835bf7001783b71d906b3f4fda2dcee662f2758e9c4c611f6d8b6c3ffedc46e1b719ba6de46f1b789bc2de06efb779bbaddc6edb76bffedd16e2b6cdb42d8f6beb5adab2d4769ab48da22cff676b36d992cb7808bbc5bccca25af28691ac792327142878c28209f7ffddcaef477b3bd6005049824411e08d045822410e08504182040fe07dfff767bc15d7aee1809c015fe6fe17e7bef5f56f997c3bdd5ec6f5179fc135de6de5652ad8543a8d93ca9944a1a3c91428505b6bfff81db6c98db03881bc0da06b034819c0ca063030817c0ba05b02c6f47ffe098c706da405a008ff27f03f39f78faa7cc3e19ee8f627a83cfa074ef76eb32496a0a0c4641e10c804fc1dc09d0260ca3fffc1c60e0de782541b60d906b83541a60d106783341960c90638317ffd92904e81e37520310067fa3f89fa0fbe7d63e69f10f767b23d49e8106e784b7a594cb6250f2368f2c6522870f2850c142fffb761da6f1a771bc61e2ef1678abc51e26f12788bc41e1ef0e786bc31bd5fff7853be1dcced47613ac1d3ce8c73d39a1cace447193881c1cdfc80bbc6dbaec935a7a82d18e78331f93ec76e273097fffde5cf2d7963cade54f297943c9de4cf257923c8de44f217903c7de3dfff78e3c2ddf2ee776abb0dd62e9f746b9edcd2e57722b8cdc42e0f6fec1c9e5edeb653ad8d43e8db3cb994ca1e3cb143850db4702a814c0a3fff026812c092047022810c08203f01e80ec07203701a837fffe0970396cfc056006ff17efbf35f76fa97cbbe15ee6f617a7bcf604ef196eab24569aa094629e04c7a4f91da89c425bfff830417e0bd05d82e416e0b505982c415e0ad05582a414e0a505182841cffff04f81ec0ae0330077fabf8dfa2fbf7d6be6df12f777b2bd4de8306178eb76592ab51506a324f0a64127e8ee44ea131
open Friedland.Binary.PivotSteps
def mask := geometric 4212 4410
def z0 : State := (groupRows 4212 49 (row 13 18 18 P) 90 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 4212 mask 102 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 4212 mask 102 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 4212 mask 105 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 4212 mask 105 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 4212 mask 107 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 4212 mask 107 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 4212 mask 110 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 4212 mask 110 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 4212 mask 113 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 4212 mask 113 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 4212 mask 116 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 4212 mask 116 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 4212 mask 120 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 4212 mask 120 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 4212 mask 124 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 4212 mask 124 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 4212 mask 128 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 4212 mask 128 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 4212 mask 133 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 4212 mask 133 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 4212 mask 139 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 4212 mask 139 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 4212 mask 145 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 4212 mask 145 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 4212 mask 152 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 4212 mask 152 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 4212 mask 161 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 4212 mask 161 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 4212 mask 170 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 4212 mask 170 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 4212 mask 182 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 4212 mask 182 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 4212 mask 197 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 4212 mask 197 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 4212 mask 215 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 4212 mask 215 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 4212 mask 240 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 4212 mask 240 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 4212 mask 275 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 4212 mask 275 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 4212 mask 331 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 4212 mask 331 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 4212 mask 438 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 4212 mask 438 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 4212 mask 589 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 4212 mask 589 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 4212 mask 1 z23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 18 18 90 P 4393 ops=true :=
  PivotSteps.verify_of_pass 13 18 18 90 P 4393 ops (by decide) (by decide)
    (PivotSteps.append 4212 mask 102 4291 z0 z1 step0 (PivotSteps.append 4212 mask 105 4186 z1 z2 step1 (PivotSteps.append 4212 mask 107 4079 z2 z3 step2 (PivotSteps.append 4212 mask 110 3969 z3 z4 step3 (PivotSteps.append 4212 mask 113 3856 z4 z5 step4 (PivotSteps.append 4212 mask 116 3740 z5 z6 step5 (PivotSteps.append 4212 mask 120 3620 z6 z7 step6 (PivotSteps.append 4212 mask 124 3496 z7 z8 step7 (PivotSteps.append 4212 mask 128 3368 z8 z9 step8 (PivotSteps.append 4212 mask 133 3235 z9 z10 step9 (PivotSteps.append 4212 mask 139 3096 z10 z11 step10 (PivotSteps.append 4212 mask 145 2951 z11 z12 step11 (PivotSteps.append 4212 mask 152 2799 z12 z13 step12 (PivotSteps.append 4212 mask 161 2638 z13 z14 step13 (PivotSteps.append 4212 mask 170 2468 z14 z15 step14 (PivotSteps.append 4212 mask 182 2286 z15 z16 step15 (PivotSteps.append 4212 mask 197 2089 z16 z17 step16 (PivotSteps.append 4212 mask 215 1874 z17 z18 step17 (PivotSteps.append 4212 mask 240 1634 z18 z19 step18 (PivotSteps.append 4212 mask 275 1359 z19 z20 step19 (PivotSteps.append 4212 mask 331 1028 z20 z21 step20 (PivotSteps.append 4212 mask 438 590 z21 z22 step21 (PivotSteps.append 4212 mask 589 1 z22 z23 step22 lastStep)))))))))))))))))))))))
end Friedland.Binary.Ex4212

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness5292 : BoundedSquare 12 21 :=
  LiftTwo.bounded 12 21 Ex5292.P 5497 Ex5292.ops (by decide) (by decide) Ex5292.check

theorem witness4400 : BoundedSquare 11 20 :=
  LiftTwo.bounded 11 20 Ex4400.P 4583 Ex4400.ops (by decide) (by decide) Ex4400.check

theorem witness4212 : BoundedSquare 13 18 :=
  LiftTwo.bounded 13 18 Ex4212.P 4393 Ex4212.ops (by decide) (by decide) Ex4212.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness5292
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness4400
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness4212
