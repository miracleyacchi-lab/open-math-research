import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1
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
namespace Friedland.Binary.Ex7056
def P : Array Point := #[(69,28972578,18912211),(292,208961599,22342994),(434,43942427,233022940),(411,139838341,4480358),(392,225472776,121600937),(33,105563612,3908414),(131,99461422,202439333),(61,131451104,202826281),(254,196700325,75483159),(390,7938969,66990545),(231,125982167,72112968),(242,11673531,29390629),(334,82820238,214020292),(195,188812692,167719033),(404,227714219,49555919),(108,263922444,92455309),(49,165036995,77922606),(250,159231545,18660393),(15,155202913,44954970),(458,105656111,42849151),(428,173719662,68509055),(200,45727765,141567597),(222,45256688,255539188),(312,134818638,45136066),(391,60918029,176269889),(393,263624192,73259912),(2,3302181,174000615),(357,206835732,191015968),(229,53557268,79052303),(137,144852455,122058040),(370,246983821,188609611),(508,230932279,86436691),(118,147193488,133276502),(303,62324305,127176939),(53,108570027,30652820),(462,137914531,6344359),(163,92295059,83753186),(16,255676018,103765633),(12,227488578,92165293),(14,155100613,112989497),(333,94831312,213729119),(278,123247235,50476417),(5,244210503,69369315),(452,72284159,29195496),(196,176956629,68037153),(352,147101639,241543189),(111,163462381,195998747),(217,256923945,136933215),(372,195796872,262191186),(493,1532533,56127435),(271,102995901,259191484),(114,210360850,162577570),(507,230035529,115871653),(225,220247510,219322415),(503,256260916,261873131),(284,237882020,5588319),(120,251915723,60498378),(177,198777372,4795472),(119,137573154,106653533),(347,217201839,39315526),(113,34695129,9482764),(502,139231642,192960927),(236,208680967,257669401),(149,150688355,43010767),(473,55159530,119633231),(214,114377846,189141133),(429,254938326,135911371),(285,15065484,182046430),(329,129144785,114532021),(52,233541573,146217373),(96,97908087,223404042),(323,153008032,59216794),(371,148820938,262255040),(152,53643985,261884159),(62,252601392,169321525),(381,135484870,214160721),(171,110971230,186576304),(481,130171093,138673627),(365,218332384,121022792),(257,95775077,59913661),(464,111246235,140632111),(260,92899585,174082118),(425,425403,8241043),(344,144546801,106004628),(98,144984556,181167782),(156,167366675,154577473),(146,211109557,215657157),(301,164403957,86233766),(256,88889034,177120128),(259,122982845,169368777),(202,161022401,114433869),(302,7509477,15780009),(18,215974977,197958063),(246,61634131,80156426),(125,170556130,33737859),(436,47569786,259819568),(409,147842510,56943668),(207,156890022,235024436),(213,48528833,12734625),(341,231125307,82245034),(89,24589065,18985601),(188,214329322,230455708),(281,147915758,20520860),(360,213969247,83312602),(398,228512127,246202641),(346,219160738,252138320),(378,249899996,79961501),(192,68529973,199673599),(45,8713182,42468474),(492,225954157,111715391),(340,253287711,151650122),(261,180687537,67741864)]
def ops : ℕ := 0x7ffc002003001001000a006003802401000d005002c018013007803802001100a005402401600c006402e01bfff807403801f00f0068040024010809404402301300a405002a01380b005a02b01700bc06003201a00c406603701a80e007203d01d010006c03c01dfffc07e03e0208108088047023010c08a049024013009404d02581380a004f02901500a205302a81580ae05d02c7ffc0b205a02d817c0b805e03081800ca067031018c0c806603481b00d006a03681ac0e806e03801bc0e607503901c40ec07703c01ec0f407903e01f80fffff04081f41040830400218112084042823010e088045822811c08d048824811e090049825412809604b8263ffe09c04c826813c09b04e827c1440a005082901540a6053828c14a0a805482b41560ac05702bc1620b305802d01700b605902d41720ba05b82f017c0bf05efffc1760c0060830c1840c406303201980c5063832c1920ca066833819e0d006903441a80d306a83581ae0d906c03741b5fff06d83701c00de06f83841c40e407183941d00e6077039c1d60e907503bc1d80f007683c81e20f307a03d41ee0f807b03e41fa0fbfff83e81f80fe07f8408208105080041c202103083042421010a086043822010b0878444226117086844822a11908dfffc22c11408e046823011e08e847c2401220908490246125093049c25212809504b425812f09584c826613109a04d425c13009b04e027413909e04efffe13709e84fc27c1400a185102821420a305142901490a3853c29414c0a5853429c1520a805442a61560aa7ffc2aa1570ac85602b415d0af856c2b815e0b005842c81620b185942cc1690b7059c2d016c0b505ac2da16f0b805cc2e81710bd05c82ea1780bb05e7ffe17c0bd85f42ee1810bf060030417f0c186103121850c4062c31c18a0c6061c31a1860c786403261910cb064bffe1940ca865c3301990cd067033619d0d0068833c19f0d0868c34e1a60d206943501a90d886ac3581b40d686b83541af0d986c036c1b50dd06c8371fff0dd86e43781b70df06f437e1c30e207003841c50e0871838e1c80e487303961cd0e787283a41ce0e8074c3a9fff0ec07543a21d70eb07683bc1db0ec87703ba1df0f007883c21e30f287903d01e60f4879c3d41ed0f707ac3d81f00f787d03e41f10f987d43ee1ff0fcfffc3f01fa0fe07d83fa1fb10108004022030ff082040c20a102082c40e205104883c41a210108884842820cfff885842621510c085c43621910d087443821e10f888044a221113088844622411388a045422c11588a445a22f11708c046223411908cc46a23711b08e447423dfff88e047c23b11e090047e2451210918482244123890c49024a125893449824e129893c4a22501297ffc4a826012b095c4aa25812d09644b625e12e09744c426112f89904d026513189984d226b13689a84e826f13609b84e027313889c84ea27813b09dfffe27913d89e850827c13e8a1450e2861440a2451428b1470a3c5182901468a485222941498a585302971500a87ffe2a21518c446203121520c5462631718c0c5862831b18d0c6463831f1900c7463c3211918c8864e3241928c986503291950cb865a32f1960cc05363311998cd7ffe33a19a0ce466c33819b8cf066433d19d8cf868033f1a08d0c6843441a40d2868a3491a30d4069a34b1a60d3fffe3531a90d386a83551ab0d646a23581ab8d686b635e1af8d746b83601b08d906ca3621b48da06cc36c1b68d9c6d436b1b78ddc6dc2a71b87ffc6e23741bb0dd46e43791bd0dcc6f037b1be0e006fa37e1c38e047043831c30e2070a3891c20e2871838ffff8e3471638e1c80e447283921ca8e587263981cc8e7072e39d1cd0e787403a11cf8e907443a31d30ea074e3a91d28eb87563ad1d60ebc7543b01528ed07623b21d9fffc7723b51db0ee87703bb1de0ef477c3bf1e00f047863c61e20f0878a3cc1e38f207923ca1e58f3879ffff1e68f407a83d21e88f5c7ac3d51ec8f6c7b03dd1ed0f707bc3df1f00f847c43e41f30f947ce3e31f48fa07d43ec1f58fb47e03ee1f88a9bffe3f21f98fd07ee3f81fa8fd87f43f91fd8ff87f83fd200900880a3ff2019000808406204102881c4072069027ffe411206104082440f20a105482641620b906083a41c20c908c83441e20f906c840421212909084c42a21110b085042d21910a485643021790cc5504342177ffc87043121b10dc87243521d10ec88043d21f910887c44121e111488c447224112489444c222112c89bfff227113c8a045622911548a245922c11508b645a22991788ba45723011708c446323091988ca46423411a88ce46923691b08d646f23891b88f42abfff91c08e847323a91c88ec47f23b91f090247923f11e08fa482242122090c480241921c90a48a244922c91a4912471233ffe490249923c92449a24a925092c49824d926493a49c25212789424a3250129493e4a225392a495c4a625412b09544b125792ac9604b215612d0971fff25b92e496a4b625692e89764bc25e92fc97c4c026093109844c5263930c9904c626493289964cc266fffc99c4d026a13549ae4d226c13449ac4d926d13709b64dd26993789be4e027093889c64e5272139c9cc4e827493cc9d44ec27713bc9da4f02788aa49ebfff27913dc9f04f427b13e49f44fb27e13f4a044fe27f940ca025002841410a0a5062849434a1450b2861438a1e510fff9448a2651128a9450a2c51828c9470a2e51b28d1474a3e5212911490a4e5252901498a5052929814aca5852a29714bca6e52d29914d455bfff29d14c4a6853329b14f0a7a5382a094e4a8a53b2a194f8a805482a31508a885492a6151ca9a54f2a5152caa7fff2a81538aa25542a91554aac5572bc15e4ab055a2bd95e8afe57d2bf15f0b005812c29620b045842c19618b165872c51624b185952c69640b302b12ca09f8b1c596fff9670b2e59a2cd9664b3e5a02ce9678b4c5a32d0969cb485a22d416b4b606213121894c446272d298a455c6203147ffcc4c62d31598b0c4662e31518c0c5e63431898c8c6663831c98d4c7a63c31b18f8c7663731f9908c806413219910c8c58f13f96a7ffe6453241924c96647326993cc986503289948c9c65332a9928cb065432b9964cba65a32d9970cbc65f330fffccc05ae3341994cc66673321988cd866633499accd466d33799d0cdc67333a99c0ce267733b19eccf867834019e4cf467e33e99fcd066812d90abfffe6842d89a08b6c6863429a24d146883469a1cd1868b3489a3cd2069234a1a4cd2e69534c9a74d2c69834d9a80d3ffff2d99a68b5469c34f1a84d446a33521aa4d4a6ab3541ab4d4e6a63561ab8d5e6b03589ac8d666b435a9ad8d706ba35b9ae4d766bd36016dc555fff35f0a74d786c43611b0cd7e6c13639b20d8a6c93651b30d966ce3669b40d9e6d136a9b48da86d336b1b5cdb46dbfff9b60dbc29536c9b74dc06dc36f9b8cdc86e13731b94dd26e73741ba8dd66ec3769bc8de06ee3789bccdea6f637b9bbcde86f837c9bf0b682b337d7ffcb726ff37d9c04e0070237e9c10e067063829c1ce1270a3889c2ce1870d3879c20e1c7133891c40e28715fff9c78b6a71638c9c60e2e71b38e9c70e4471f3921c98e407213919c94e4e72d3941ca8e5672e3949cb0e5e7323981cc4e6673539a1cdce765b81587ffce7273839d1cf4e7873e3a11d0ce8c74139f9d00e887453a41d24e987473a71d28e967503a69d3cea27533aa7ffceaa7563ac9d60eae75d3ae1d6ceb47623af1d84ebe7633b01d90ecc7653b41d9ced676c3b49dbceda76a3b81dc4ee87763ba9dc8ee67792dd8acbffe7773bd1de0ef677f3c11df0efa7843c19e24efc7853c01e04f0c78b3c41e1cf1e78e3c81e30f2478d3c89e63ffe7953cb1e4cf287973cd1e7cf3279b3cf1e74f4079c3d09e94f487a23d19ea4f507aa3d39eacf587ad3d71ec0f627af3d99ec8f687b63dc96f056dfff2dd1ee8f6a7bf3dc1ef0f6e7bb3df1f14f7a7c03e09f0cf907c73e49f10f9a7c63e61f3cf967ce3e51f44fa5fff2de9f40faa7d43e99f5cfb07d63ec9f6cfba7da3ee1f80fc27df3f21f88fc67e83f29f98fce7ea3f61fa4fd67ed3f89fb8fe07f23fb1fbcb802b43f9fffcb7c7f83fa9fd0fee7f93fe1ff8ffa8043fda00500a7ff4002019010803401201d01480b404a03101e80efff971502480d408a04d02081440c205502e81940da06903881e40ea08104281f411208d05e826412209504e828415a0a505482c41820c506a5c115ba0cd05a83741a20dbffe83841ca0f507c83f41d20ed078842420a101086844424211508c84b425211d09284c428214d09a851427a1510aa85242ba167ffe85842b216d0ba86042d21710bc86242fa1850c6864432a1b90da87043321ad0e286c439a1c90e882e28f083bffe86f43aa1d90f087743ca1e90f687d43e21f90fe880444a20911088b446a21511e88c44722451148904492255127fff44a225913089a440a25d13289b452a27d15289e49aa4c526093349924d126c93849ba4ed27293a49e24f527e94049f250928294344e16fc575fff4a2a51128c9474a6252d29e94d4a925452a095a4a7254d2a89554ab25612b69594aba5752b89614b3a57d2c095efffa58d2c49684b4a5ad2de96c4b525b52dc9704b8a5d12e69754b925f12ee9764bc25e52f497f4bea5ed2fc9834c2a61d3109894c5228cb982b54c22633ffe98d4c7261931e9914c5a66d3269954c826493289984cba66532c99a4cfa68d3429a24d3268134e9a44d4fffd3509a54d526ad35a9ae4d9a6bd3589b04d8a6c93689b64dda6d537c9bf4de27013849b74dea7053869c54e227193909c74e4a7351545c215ca72bffe9cb4e6274139e9d34e8a7393ae9d84eca7713a49da4eda7753bc9e04efa7853ca9e24f3a7993c89e34f47ffd3d29ec4f5a7a93dc9ed4f7a7cd3e89f54fba7e53ec9fc4ff27e93f69f84fea809400a034ffa815402a095042819408a07507a8494208a42e18af3ffea0b508a829426a1450aa85d430a1950d286d42ca1c50ea879440a1f511a895444a215122899456a2c513a8b9465fff516a8bd460a33518a8dd468a3851b28e9476a3d51aa8e5478a3e51fa90548ea42520290d492a485282935498a4b525293949ea53453171c57bfff52929514aaa5152b295d4b0a5d52ca9694b6a5c531a9794bea65532299d4d8a7253329a54d0a6a535a9c14daa6efffa9c54e6a6f53aa9d94e8a7753c29e94f2a7f54029ed502a835412a1150aa86543aa25518a8e5442a2d514a8d547aa41524a93548a2a0b882bbfffaa51536a9554b2a7152ea9d551aa7953eaa0550aa91544aa6552aab154eaae555aadd554ab3554aaa155eaadfffaac1564ab855daac5574abc55caaf9580ac355fab0957aac1562ab1158cac8563ab25594acb5662b3559cad6567ab515b0ad5569ab6d15c5cd15ffffcb92ad756cab695baadc571ab795beae1573ab815caae25732ba15c8ae9575abc15e2af65792bcd5e8af857afffcb9cafc57babe55f4aff57dabf9600afd580ac09606b045832c3560ab0c583ac2d61cb10588ac3d624b1558a2c4d630b1758b2c816348ab2e78b03ffeb1c58cac7563cb1f58daca9644b21595ac8d650b295962cb565cb31597acd1660b3259cacd9666b4459aacdd670b3afffaced678b435a2ad1968eb485a4ad2d698b4d5aaad3d694b4e6213101882c43622311988ac47624312589ac4a625b13189cb50456174457dfff161314189ec52628b1518b0c5362ab159160c5762db1758bec5962e318d8c0c5e630b1898c8c6563331a18cffff161a29d8d2c6b63531b58dec6c63831c98dcc74639b1c58eac7963bb1e18f6c7a63e31f5900c8163f320d908c8264431fd90cc8b5a8a2bcba62c4577ad4bffec876462d51912c8d645321591cc93647b241928c9164ab25d930c9664d3265938c9b64eb285948c9efffaba96acb5364fb281944ca5653b2a995aca365332a1952cab657b2b1962cb265832d1966cb665bb2e196acb965d32fd978cbb65f2d651625d21637ffd6b6b6066032f5982cc6661330d98acc7665b325990cce6683311998ccf666b3459a4cd366a33559accd766c2d87ffeb6266cb3719becda66db3819bace266f33859c6ce4672b39d9d2ce867533ad9d8cef676b3c99dccf167ab3c19e6cf467b33dd6cc8b22e80b17ffe8b567d8b059f4cf967c33fd9fab5867e3401a06d01682b411a0cd0767f3425a10d0a685b435a18d0e688b443ffe2c745bad91a24d0f68a3455a2ed1368c3459a34d1968db481a3ed1c692b475a50d246913485a46d29693b4a9a56d2669634b9a5ab6545697505988c0fffb4bda60d3146134cda6ad3469b34c9a6ed3869cb4f1a76d3d6a034f9a7ed426a1b505a8ad466a2351da90d49fffa2cd188d4a6a5b531a9cd4f6a6b541aa2d526a9b551aaad576adb565ab4d5c6aeb561ac2d5e6b13581abed636b23595ad2d675b3a30cbae2cbfffb5b16c6d686b58a65adad6e6b335a9aded716b835d1aecd736bcb5ddaf4d7c6bdb5e1afad7f6bab611afcd80164ada1b04d81fffb615b06d866c3b621b12d8a6c5b631b20d926c7b64db1ad916ca3655b2ed966cc3679b32d9a6cdb671b42d9d6cfada51685ab14ffffc590da06d1368db48da76d83695b4cda96d5b6a1b62dac6d736c9b5adb86d9b6d9b68db76d7b6e5b6adbb6dd7ffc5badbd6de36f9b82dbf6e23709b86dc56e0371db94dc96e5b73db90dd06e6b739b98dd16e93751ba6dd66eab75dbb0dda6ecb7716d48c52ec8b3bffeb6b5b63785bb6ddd6ef3781bccddf6f1b795bc8de76f637a1bdadeb6f4b7a9bdcdf06f937cdbe2def6fa37d96ddfff5b6b7ddbeadf86fd37f1bf2dfb70037f5bfee03702b805c0ce047013829c0ee09704382dc20e0c707b845c24e0e709b835c2ab7146397605b2e14fffb859c2ee1970eb86dc30e1c70f38a9c44e1f7103885c46e257123899c4ee2b714b8a1c5ae2c71738c9c62e2f7187ffdc72e37719b8d1c76e3572038e9c70e3d71e3905c7ee3e721b91dc84e44724b915c96e487233931c9ae4f72a3929ca0e4e5b82304bb42ca728b957ffee5872bb959cb2e5a72eb971cb6e5e730b97dcc4e637303991ccae66734b9a1cd4e67735b9cdce0e74fffb9d5cece7173bb9e5cf0e7273e39e9cf6e7f73eb9f9d00e837a83a05eaae8c7a8bd51eaef537ae3d49eacf587ad3d65eb6f5e746add518c5db16d7ffd6e4b7d7422dcdebee8e747bd75ec0f617b1bd99ec8f697b63d89ecef717b6bdbdedcf707b9bdc9eeaf747bc7ffd64eb7b5bfba41d24f76748bdddef2f7b7bd3df1efaf807c13df9f06f857bfbe21f20f8a7c5be25f1ef927c63e35f1cf947c8ba4d6f88ca2ea8b63ffe2dc5bf2e01d28f967c9be55f2ef987d23e69f36f997ce3e95f42f9e7cfbea1f4cfa77d53ea5f56fac7d73eb7ffe2df5c2bec5f60b577da3a09f5efb37d93ed9f74fb57dbbee1f7afbb7e1bf05f80fc47e13f19f90fc57e6bf25f8efcb7e53f39d30b8146417745c25d6433adbd0d1fff74aba15f98fd17e7bf49fa0fd37ee3f5dfa8fd67ecbf75fbcfdf7f13f85fcafe07f43f99fc65e04677ffd70e8b674b3f9dd2efe97f23fa9fd6fef7f63fb9fdaff07f9bfc9ff2ff57fe3fe9ff10007ff3fedffeffd800c016004e9a5c1a324bc42cf74f400ffff0068023a6600f008804c02e01500c807c03a02301480ac07203101b80b406603501e80bc07e047024fffba6e042eab8104076045025813409e061028815c0b6055031819c0da06503481c40d607303b81bc0ea07d03d81fc0f208104174eaed11965de16da2e3ffeb5a14d4109d54ea8821c112099046826c1260a504e82841460a9047827c14e0ad05782cc1560bb05b82c7ffd19eb827510a79d5905e82e418e0d105a830417e0c506983641ae0db07083741ce0df07183541ca0e907583c41da0ef07983d3aa570c8dd2f50b8e102ead83dc1f20fdfff83fc21210d08a842c21e11308d845c22211f08e848424612508c849c25212b09684bc263ffeea384d428614109b851c2761450a5852429a14f0a9855c2a21590ad85542c61610ae85949824c30af93ec9921670b493142d9d60b8a46e17a05c0bb65c27ffdd390b774fc2fa1790b985fc2f618d0c4860c3021850c3862c31e1950c893343264cb26393e49fa56ffff5dd2e25d5ceaf865c33219f0cd86743561a50d0869c36e1b10d986fc3764cf27f86e4a0a5012b49344a064dd2698704a121c4ea05c42330bd22de758c3797170e186d7ffe1cd0e387243ba1d30ef872c3a21e30e7875c3d21d50f587b43de56d28895c4ad65732d0fffae321f4eb487cc3f21fb0fb87c43fa1ff100880c41620526c88349be4e326a968cb4e5792d295d440e50b26b936c9d25a91047592e351725eb1727ffd76abb788439b620f270941c4424eb28794549ce4e528693bca2651d28c9504a2e53d29d94e4a6e53529994c7ffe214b90888c4496bf28f745ca4e51b2919484a9654729f950ca925452a796c4b565ad2ec96bcaee54d2a99544abe5592aa889bae57768cd2f60b8bffe8bb88a3ad51bd10b75bbace21b2bd88dc45e55b2be9624aae5812bf9614b0e58b2c7960cb2e58d2c8964cb67ffe8d045fbae1d6cec488b447222b11888ccb6a5bf2db96e4b825bb2de9714b865c92e597acbba5c72ef976cb9e5e12f4978c475d74bbc47017b45cb2f2fffa27623cebd88fcbce5ed12297c4bde5f52f997e4c025f72fd980cbfa61330397fcc2e61b3089864c2a61ffff890446a2433104504c39d0f312988cc4e62931898acc5a62f31f98dcc6a63b3199934c72649325993cca265332a996ccae246ec85c7237cbde2f4fffa385d8d12d9963b1665f3309974cd66673319994cd266d3399a14d0266f34199c4d0e6773449a44d1668d349fffa389d8eecb894cd3668f34b9a84d3269534e9a7cd4a6a33559aa4de26a735699d4c7a6052e69654aba5252769abcd766bd148764af451c85ee174fffe258ecc897c4c66c33629b1cd726bf3609b2cd9e6d53649b34de66d33689b5cdb26db36f9b74dce6f75719b8c4bbfff13276544da6e137e9bd4df270137d9bfce0e7033829c3ce1a7093889c74e1671b3899c64e3e72b38a9ca4e5ab213978983b3d7708e32fa8b9e734e86fffc4ce7311359ccce7226939b9cf4e7674f39f9d0ce8e7493a99d2ce827453a69d855cf101881c41620dda313a89bc52a7633b39c5fffe76b3b29db4ed276f3ba9dc4ef67793bb9dccefe77d3c19e04f0b1398b9c43621713d3cc9e1c4f1d10b774349564493fff473c4e1dbf3cd766c53279f3ce9e8cf4a7a13d59e9cf52ae13d69ec4f66af1574c4ee286aed89fc5c62eb17bfff441bb39ca71458a5cf5e7bb3db9ed4f727bd3e09f455d67bf3e1ac6d63317d58fac8d6af1778d5c5e62831098f2ac94f8a292ee15f62394be22e6fffa351d76ebf8a6baf22a113b8a7cdca2a33e99f54fb27d73ed9f74fc67df5ad9f9d652b515acad4cfc2b8b5aefffbb891d0ee78a744fe2a5158771c5a27e53f49facfda7ef3f9ac9d5ca7f53f8ad556beb1d5b0ae3d6c6b2b579c7857367f9153761aee51a260517afffcbe0ee08b24f1e78b3fd9e24fee7fd404a03d016811406a05502681940ba06d03e82540ea08d042847413a10fffcbe741476b4596833415a10509284543ca13505e8073e79e5cea27273779adccfe647307975cb3e56729793de35ab894258aa3b9177c8f83020bdbffe8fc89cd05a852ee889ed09e85941ba1550f68575e0ae4d722bc3428ae6578ebfb8d7c6ce3d31eb90ec6c63c7ffe8e6775c55a87d166a0fd0fe887441acb5112881442abbd65eb655c6c79e3dac315e2af263ef1b58c3c53e22f21961aa174555dcabd047c981c5ee8dbfffbb997a51678abc5662d316a9d54ebe88d4459d5d12688f448abdd796b675e9af357a2bd75ffaff5816bf9fff8b62f4d1ab16b89245ba894eea8b851668bd458a25d802af95b4acc5132bcf601b0dd81ebd95cfadb566aafd90fb0ed16e2e2efc5ea23ecc102f8a16c5b5789fffa272f0e83145fa1851368b559bae55672b3345dc6fd73ab975d0ae9628b25b92cc88644b2538d45eafffd7af1b89f1d0be8b9460a32518e8c3433a3151968cd474abd5747255917adad7ab21b8f8c6e6303149888c95d8de8fb16f77eaf051fc5f2175a213ffe8bd469235d1748eb46b234d1b28e947523b11de8ed47d23fd208900481a4051fa90648c240922c90748a7ffd2168f246d22f914488643521390648163fd1f78f847a63c51db8ea473638d1bf8dc46c63551a38ce465631d6446c694758c0bba57da91c3030bf28631b9fffc6022e944fa34519ec09469a3bd872c47619b1058e3267635b1164c2c7392ecb1e5832c5965cb0e4a2377fff8de51da309491a4951e2afb5b8aea52428f95edb035886c49628cc06592c7b931c8ae3e71bb8c1c52e2272cd652a49c609dd8bd648417d05d1fff8c1d25292f63e2e346f693763cadbd962c6d63fb3759b6ca994fb3665372996a5ca56527291947ca36517289188fffc6e8b95495b01526293361eb1d5946ca766fb2859d2d1197cb38e5fb2cf656c97e44f1ef8dbc5fe28f10f94bb5352723aaeed5ed2430bf02ec5d9fffc50059259facf967ab8f5d5aea9752ba85d3ae9974aba45d1ae89742ba05cfae7973ab9c5cdae69732b98fff97dd7e0bd95df8a09722b785ae2d01648b085762b41568a9853e2981488a2850627c13a89b84ce26012c8948cbed9ca9611be7772eb123a60c17eae4bffe5f65deaf016ecbc95ba2f1d7b6bdc5d6af097b0be05f1afb97debf25faafcd7e8bf1606302d7f2c095fb7ffcbf6bf75eeaf1575cb965bd2d79684b265852bb95a4ab654d29f94c4a4651528393e49d64dd26793049664a565fed494ad8e13bfd8109153050be9ddffff744bb5dd4aed576c3b41de0ef1779bb51da6ed277bbbc9e04efe7823c7de00f0778c3c0de36f1978ebcd3ffef1e782bbd1db2ec27533a29cd8e5271b3869bfcde26e336a9b1cd726ab34e9a3cd02673332995cc9263b316b3696a8a574615e6ac0e48f98345ff1c0fffc7528f5479a3dd1fa90147fa40d20ec194acb055826c11655b2d5966d55603b6059c2dc16a7b6f5b76db91d6fffd0ca8354e48e1d2be92d46aa41514ad596dfb715b86d836a9b44d9cecaf63bb0fd82ebdd5d3adcd676aff982b7c526a38cf1a6052414bf22eea4f4711235485a4efffe93f4b1a505322c4d581ac0589ec814c9cc0d90730b914cc1e6df3099b8cdce6d73759b6fffa43a38f3c6a1ad1b69654a5a435a2e8d74ccb2ddab6d876fbcdddbe730d968ca764cb22d8fac6f630b14d88ad04dd369cf1c579e2f9522e60e17f2f85213065fffc49a284ea187645022f51878bec63e31d1868c6462e3151898d246363451a18d0467e33d19d8ce247bfff20c5ef476637eea48c8c5ca2b514389444321e10d485c427210106482440b2020ff47ec3ef1f40f847b466f2d574b38d4bc718209103000bc290ffff780afe2ced4a1a6559d6d154b5b3bda36d1968eb47da432d59dacece7633af9d6ceae7533a79d2ce8e74181ef37fffd396969625a65d9e6cbb71bb495b1edc7a0cb7fdac737b714cc3e5a72a1934c8c63f31c18c4c5462333b974fa8ec84de0cbfa47717705a143bfffbc8a3af3ffa1b51468694b7a5152f696d4b9a6752e29754bca6952ee99f4d0a7553369d14eba7353a69dbfff790547234b4d1a6a52fa949484a36514286f41da00cf967933ad9c8cdd66b333d990cc165d32cd958ca564f3a0bba653b23b0f385f12464c122f9a6afffe41b4d7a69d35a9dd4f1a8f548ec85645b22590ecb99a4cd1e68b3439a0ccfe67b33b99cccde66b333998fffc5728df4a7a7a53629875f0a4458368a74f3aeae822c539dbcdf598731196ccab64eb23d902c73632b15d892cd55a4ea4320e79db04923660b17dfffe383489a77da55e116aeb57dd3b31d6e5ba8dd4aea7754ce0684f41da11d08683f425a0dd0a689f415a25d127ffe41ef0aaf8d3cad2351fb3edad6df56e4b615c5b431732cf0671335198ccb5e55327191cc8063931918acc48689aead4f68ee3c8d81a9223090c097cffffa6cd3769b54f0a7ad48a9b7520b68d982bdf65eb66d97ed976cab64db22e616c6b62db12e6376ab8adda3ffec11a2ad1ba9f14dca60d28e915525ba85cd2e2f6fcb735b32d61694b3c598ac8d62ab0757cabad5baacf560b45776ca934775e6cbea490983c60315efffc5d5e125df8d1bc35e19457b3d5a66cf967bb4b5b9ee6f6e9b9d5ce6e71755b9b5cd7029733c095daf020f392fe7ffddf4edb8c8469ea71178bb6dd5ee77718b7edba2d9f6b3b4bd9fecc7647b15d83ebe75d7addd67eb07a28c08d49e428f135fda3c0bc82cdfffc76e9ef4bfb80dbaee016feb81e5c2e139fcb825c0ae0b9e2cfbe7db3eb9f4cf9e7cb3e39f0cf7e7bb3db9ecfffc76ad316b2a9d5baa9816ceb8ce05eeb573dd14e856ee19ddce0e69731396dca8e4d72338fdc70e31715388dcfcdc1aa5521079d304d24a615182fffcaec5752ba15ccae45712b815bcadc56d2b615acad45692b4159cacc5652b2158cac45612b0157cabc55d2ae1844bfc5e32e596bcb27fff2ad94fca46507275933c96649723d917c8864272058fbc7a63b71cd8dfc6c6347195e86aedf4c28d33a9d72e8872bb899d7d7fff1693be5806ef6a1cc56e2bfa2cb3f68aad356ecd18e933497a2dd24e92348fa46d22e913487a42d20e903ffef25169aff5e16baf908dc723bd73fbb8d4ef45da16cfd677b3859a6cc565bb2a5936c8d63fb1c58c6c55623b49d813a45c6a1e7ac174901840601fff5fe0b51e1d1b278851c63556b4cb95adb4616b7d28692b38d9bfd1b6937501a7fd3f69f74f9a7bd3d69e74f0c16790fffe35af3f141d4f2e3b1dfbac5dcb4a3a2fd0ce7e33c39c5cd4e6372e3955c9ce4772038e5c64e2b7123a82c0ad4ba42af115ff23c4bc22d1a7cdbb7ffef28b905c1ee3d71fb8d69bb465a6cb90e9ab4d3a68d33e99b4cba64d31e98b4c3a60d2fe97b4bba5cfffbc9addf708a95dd72e456d0b9f6a06ed3a4fd19e85f3f79dfce1e69f31796fca9e4df2378ffc71e31f15788fd35e05aa731c97a02f7d246613181fffdcdd173787c5ee2ed177a47dcf2ddd740bca5d66f25791bc85e3ef1d78dbc65e2ef15789bc45e1ef0d785bc23d0a36bfffc0c478e391194a9eb9beedd75dba0dc8ee236f5b6cdaf6d43685b34d936c63615afcd776b835a5ac4e7f6f2b5249093c558008f52f28b57fff1acba4af2a3571b08d7d31eda76d2be6dd0eeb77cabe4de76f8f7c6be2df12f877c2be0df02f7f7bebdedef17911b3fffe0663c11cc8c954fef2d774baf5d0ae4970ab785b52d7169cb405992c9162cb0857d2bb15bcad056134a57c8a944859e28c0147997985acf41fffc6663cb1e18f45236e1770cd41e9b750baa3d516a87541a9fd4f6a77539a9bd4d6a67531a97d4b6a57529fff893bc4aa611938e55c96eed1e2d4369cf4afa3bd0fe80f3cf9cbcd7e64f2ef95bc9fe48f20f8ebc67e2cf12faa4c0e54fa434f3e5ffa498c2c306aa05517fff546d42529aa85744bbae7fb513a87d5feafb54da8ad5deaeb573ab8d5beadb56bab4d59eacb563ab0a54fffea5f4c5a7ed37af97773d53ea2f4dfa53d1ae86f3ff9e3ce3e6af31f973cabe4ef23f903c73e32f15f893d5ee06aa87161793b051222601178af3d78dfff5ca2e4d7ccc155f2300980cc1b60c3081864c3161830bd85cc2d61630ad854c29614309d84cc256127ffd838c055f4af35760b955bcad75682b25584abb55a2ab554ca9f54c2a45514a8353e29d54dca6753029654a4eaf2f9d5518f23d1586692830c0c222c08f6b96fffd80947378b5ca2e4f77abd8dec2f5f7aebd6deb2f577aabd4dea2f4f7a6bd2de92f477a2bd0de83ffef2447a606d797217be7d4b2f2f778bafdd1ee4d70fb79db5ed7769bb41d99ec9762fb09d7debb75bfad1d61f4697b3aa24799e86c344921850608c35fffc72e28917c8cb3d124311ed89f486643721c90ec9464a124f927493649924b92549264912479234916489fff60cc87de531eb8e7c6ba32f17e8b1451a25510e879435a17509e841419a09502e8093fd9fb4fbe7d13e19ed5ac0b95d5064a8f4661b24a4c32309a55fffea6b253a6fd3eaa53532a96d59aacb548ab1d58aac3560aafd57aabb55caadd56aab3558aabd55aaab554fffd51ea631b6a7f538a98d4aaa4751ca8ad43aa0f500a7cd3ca9d74e4a6ed35a99f4c8a60d2ea9674aca52d27ad1be07aacf2527a3b0dd24e617183c79ddb5fff7966b0583d7b4bdbeb0f585addd6e6b6f5b5ad9d6c6b5f5adad5d6a6b4f5a5ad1d686b3f59dacdd667ffd843220bbcbb75d817b9d626aa3519a70d2a68e3439a00cf26723359990cba6563279920c8263a31998b0c4a6b7b03b56492abd2187092b30d8c2ffff1eabb2c95ad3f4e392bddf2ef77b2bf4ddfeeef7e6bf2df92fc77e2bf0df82fbf7debeedf72fb77dabecdf63fff19aaa6608a3dd1cebe85edaf3177ebb05d1ae5570eb795b5ad7569eb41599ac9562eb0957dabb55bead1561b5c17ebab44961e9ec3f497987c61ffffbc0e092a9da8fbe6607f631adfd8b6a97511b13d896c47621b0fd876c37619b0bd856c27611b07d836c1760956bfffde6aec57d2bf46b8758baa9d46e9c74aba39d0ee8073cb9c9cd6e6472eb959c9ee48720b8e9c66e2c712bb14c105526446f2f60fa43cbfe2efa7faf3b01bfffbb1e029dbd808c03e01b00b804bc9e00b003800bffdffaffb7fcbfddfeaff37f8bfbdfdafeb7f461cbcc2a9f827fffdf9efa77b8bcdde02ec9748b965c42de96d8b5e5a82d09668b2658c2c295f8aee5702b49588d8ae00e9f71ec76e2f311785ac14e54cffff7d5bea5fbefdcf2bbf6608efd583dc1e60ef075839c1c60df06d835c1a60cf065831c1860bf05d82dc163d27fff536c10e026fdb7d1bdade66efb761ba2dca6e1b6f1b6adae6d3b681b32d926c5b611afad766b7b5a1ac2eb8f07f54b8e93cc58449123010bca330bb2fffde73556ebed7eeb1f5f7afad7cebe35efaf6d7aebd35e7af2d78ebc35dfaeed76ebb35d7aead74eba1876f4b912e10363bfffd72eb2755ba91d3ae96747ba21d02e7a739b9b1ccae5e72bb941c92e4271db8d1c5ae2675f97f1a70c745d82bb1450964450356ffffe116fe180bc2161e70f1877c3b61d70e9873c3961c70e186fc3761b70d986bc3561a70d1867c3361970c9fffaa9611b05380ebf95f5af7579ebc15d9ae9572eb895bdadb56beb515a1acd564eb19585abf55deae1569ab15b01c3ed5b64baf4d61ea4b4c3a30dfffc82a4131b48e84819deb204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7da3eb1f48f9c7ca3e31f092dfffe43cefb8f7c74e36f19b8bfc58e28f12b887c3ce1af0bb84fc20e0cf04b817c04dfeefdb7dfbe8df0ef6bd7fe0faa9520779530692145fa1757fff0c5861c06617f04b841c2e616f0b5859c2c615f0ad855c2a614f0a5851c28613f09d84dc26612f095849c2461effff843c15e03efe77d7bddde7ef07767ba5dcbee276f7b6ddafed47687b35d93ec67617afdd77eb875a7ac5ec6f0c75539123ccd8469133018bce417242920c90247f23efffc8f247723a91cc8e246f23691ac8d2467232918c8c245f22e916c8b245722a914c8a24b3fff910c8163d31cd8d8c6562f315d8a0c4962130ed868c2d613307d830c11605300d7f8bf55f72f9d7c0bd9762f85daa6c8f5e5ac1d48697f45db243fffece704db377976c67669b33d996cc7661b2fd976cb7659b2bd956ca7651b27d936c97649b23d916c87641fff799489b055b1ed816b9b595aaed4969db4b5a3ed11681b3d59cecd9665b2f595eca1649b2158eec6962db135b3ac3f55ba4bcf4e61f24b8c3c30e92fedcb6e3860db7ffff6dbb6cdb5edab6d3b68db3ed9b6cbb64db1ed8b6c3b60dafed7b6bbb5cdaded6b6b3b58fffe17a445b35d8d6bfb5c5ac6d556a3b4e5a56d1d687b4059e6ce566bb325976cad64fb245906c75633b165896db761eaad325a7a530e925461a1857fff6adb55c226d4f6a5b51da86d3f69db4dda66d2f695b49da46d1f68db45da26d0f685b41da06cff67db3dd9e61ff6e7fffd9dec7f607ae7d65eabf527a77d2de8ff447a07cf5e73f367997cbde57f287927c85e3bf1a78b7c4ded5f08f537913bc5d80e8f72f38b5f71fb8edc6ffff717b8adc4ee2370fb86dc2ee13707b82dc0ee036ffb7edbeedf36f7b7adbcede36efb76dbaedd3fffb70daa6cdb639b00d726b23559a90d3a6963479a20d0267a33999b0cca65e32b9940c9264231d98d0c5a626371987cab54971e98c3c496187061951ba8d5467fff517a8b5456a29513a895446a2150fa875436a1950ba855426a11507a835416a09503a815406a0156caa854d3fff4fca70531295148ca38515287141ca004f927913ac9c84dd26b133c9904c125d12cc9584a524f1b38c145462410ef85f42360b902b8
open Friedland.Binary.PivotSteps
def mask := geometric 7056 7280
def z0 : State := (groupRows 7056 65 (row 9 28 28 P) 112 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7056 mask 14 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7056 mask 14 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7056 mask 14 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7056 mask 14 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7056 mask 14 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7056 mask 14 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7056 mask 14 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7056 mask 14 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7056 mask 14 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7056 mask 14 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7056 mask 14 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7056 mask 14 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7056 mask 14 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7056 mask 14 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7056 mask 14 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7056 mask 14 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7056 mask 14 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7056 mask 14 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7056 mask 14 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7056 mask 14 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7056 mask 14 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7056 mask 14 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7056 mask 14 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7056 mask 14 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7056 mask 14 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7056 mask 14 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7056 mask 14 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7056 mask 14 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7056 mask 14 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7056 mask 14 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7056 mask 14 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7056 mask 14 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7056 mask 15 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7056 mask 15 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7056 mask 15 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7056 mask 15 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7056 mask 15 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7056 mask 15 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7056 mask 15 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7056 mask 15 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7056 mask 15 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7056 mask 15 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7056 mask 15 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7056 mask 15 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7056 mask 15 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7056 mask 15 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7056 mask 15 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7056 mask 15 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7056 mask 15 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7056 mask 15 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7056 mask 15 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7056 mask 15 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7056 mask 15 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7056 mask 15 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7056 mask 15 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7056 mask 15 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7056 mask 15 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7056 mask 15 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7056 mask 15 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7056 mask 15 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7056 mask 15 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7056 mask 15 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7056 mask 15 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7056 mask 15 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7056 mask 15 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7056 mask 15 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7056 mask 15 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7056 mask 15 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7056 mask 15 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7056 mask 15 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7056 mask 15 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7056 mask 15 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7056 mask 15 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7056 mask 15 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7056 mask 15 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7056 mask 15 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7056 mask 15 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7056 mask 15 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7056 mask 15 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7056 mask 15 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7056 mask 15 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7056 mask 15 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7056 mask 15 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7056 mask 15 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7056 mask 15 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7056 mask 15 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7056 mask 15 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7056 mask 15 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7056 mask 15 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7056 mask 15 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7056 mask 15 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7056 mask 15 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7056 mask 16 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7056 mask 16 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7056 mask 16 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7056 mask 16 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7056 mask 16 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7056 mask 16 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7056 mask 16 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7056 mask 16 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7056 mask 16 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7056 mask 16 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7056 mask 16 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7056 mask 16 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7056 mask 16 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7056 mask 16 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7056 mask 16 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7056 mask 16 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7056 mask 16 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7056 mask 16 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7056 mask 16 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7056 mask 16 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7056 mask 16 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7056 mask 16 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7056 mask 16 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7056 mask 16 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7056 mask 16 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7056 mask 16 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7056 mask 16 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7056 mask 16 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7056 mask 16 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7056 mask 16 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7056 mask 16 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7056 mask 16 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7056 mask 16 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7056 mask 16 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7056 mask 16 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7056 mask 16 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7056 mask 16 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7056 mask 16 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7056 mask 16 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7056 mask 16 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7056 mask 16 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7056 mask 16 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7056 mask 16 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7056 mask 16 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7056 mask 16 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7056 mask 16 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7056 mask 16 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7056 mask 16 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7056 mask 17 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7056 mask 17 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7056 mask 17 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7056 mask 17 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7056 mask 17 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7056 mask 17 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7056 mask 17 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7056 mask 17 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7056 mask 17 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7056 mask 17 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7056 mask 17 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7056 mask 17 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7056 mask 17 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7056 mask 17 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7056 mask 17 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7056 mask 17 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7056 mask 17 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7056 mask 17 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7056 mask 17 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7056 mask 17 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7056 mask 17 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7056 mask 17 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7056 mask 17 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7056 mask 17 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7056 mask 17 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7056 mask 17 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7056 mask 17 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7056 mask 17 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7056 mask 17 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7056 mask 17 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7056 mask 17 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7056 mask 17 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7056 mask 17 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7056 mask 17 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7056 mask 17 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7056 mask 17 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7056 mask 17 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7056 mask 17 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7056 mask 17 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7056 mask 17 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7056 mask 17 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7056 mask 17 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7056 mask 18 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7056 mask 18 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7056 mask 18 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7056 mask 18 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7056 mask 18 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7056 mask 18 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7056 mask 18 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7056 mask 18 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7056 mask 18 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7056 mask 18 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7056 mask 18 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7056 mask 18 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7056 mask 18 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7056 mask 18 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7056 mask 18 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7056 mask 18 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7056 mask 18 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7056 mask 18 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7056 mask 18 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7056 mask 18 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7056 mask 18 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7056 mask 18 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7056 mask 18 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7056 mask 18 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7056 mask 18 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7056 mask 18 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7056 mask 18 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7056 mask 18 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7056 mask 18 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7056 mask 18 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7056 mask 18 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7056 mask 18 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7056 mask 18 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7056 mask 18 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7056 mask 19 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7056 mask 19 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7056 mask 19 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7056 mask 19 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7056 mask 19 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7056 mask 19 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7056 mask 19 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7056 mask 19 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7056 mask 19 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7056 mask 19 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7056 mask 19 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7056 mask 19 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7056 mask 19 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7056 mask 19 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7056 mask 19 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7056 mask 19 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7056 mask 19 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7056 mask 19 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7056 mask 19 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7056 mask 19 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7056 mask 19 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7056 mask 19 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7056 mask 19 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7056 mask 19 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7056 mask 19 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7056 mask 19 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7056 mask 19 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7056 mask 19 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7056 mask 19 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7056 mask 19 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7056 mask 20 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7056 mask 20 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7056 mask 20 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7056 mask 20 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7056 mask 20 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7056 mask 20 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7056 mask 20 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7056 mask 20 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7056 mask 20 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7056 mask 20 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7056 mask 20 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7056 mask 20 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7056 mask 20 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7056 mask 20 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7056 mask 20 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7056 mask 20 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7056 mask 20 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7056 mask 20 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7056 mask 20 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7056 mask 20 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7056 mask 20 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7056 mask 20 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7056 mask 20 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7056 mask 20 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7056 mask 21 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7056 mask 21 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7056 mask 21 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7056 mask 21 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7056 mask 21 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7056 mask 21 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7056 mask 21 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7056 mask 21 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7056 mask 21 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7056 mask 21 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7056 mask 21 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7056 mask 21 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7056 mask 21 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7056 mask 21 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7056 mask 21 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7056 mask 21 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7056 mask 21 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7056 mask 21 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7056 mask 21 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7056 mask 21 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7056 mask 21 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7056 mask 21 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7056 mask 22 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7056 mask 22 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7056 mask 22 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7056 mask 22 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7056 mask 22 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7056 mask 22 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7056 mask 22 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7056 mask 22 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7056 mask 22 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7056 mask 22 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7056 mask 22 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7056 mask 22 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7056 mask 22 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7056 mask 22 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7056 mask 22 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7056 mask 22 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7056 mask 22 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7056 mask 22 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7056 mask 22 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7056 mask 22 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7056 mask 23 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7056 mask 23 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7056 mask 23 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7056 mask 23 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7056 mask 23 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7056 mask 23 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7056 mask 23 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7056 mask 23 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7056 mask 23 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7056 mask 23 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7056 mask 23 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7056 mask 23 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7056 mask 23 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7056 mask 23 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 7056 mask 23 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 7056 mask 23 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 7056 mask 24 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 7056 mask 24 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 7056 mask 24 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 7056 mask 24 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 7056 mask 24 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 7056 mask 24 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 7056 mask 24 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 7056 mask 24 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 7056 mask 24 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 7056 mask 24 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 7056 mask 24 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 7056 mask 24 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 7056 mask 24 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 7056 mask 24 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 7056 mask 25 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 7056 mask 25 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 7056 mask 25 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 7056 mask 25 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 7056 mask 25 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 7056 mask 25 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 7056 mask 25 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 7056 mask 25 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 7056 mask 25 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 7056 mask 25 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 7056 mask 25 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 7056 mask 25 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 7056 mask 25 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 7056 mask 25 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 7056 mask 26 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 7056 mask 26 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 7056 mask 26 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 7056 mask 26 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 7056 mask 26 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 7056 mask 26 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 7056 mask 26 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 7056 mask 26 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 7056 mask 26 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 7056 mask 26 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 7056 mask 26 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 7056 mask 26 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 7056 mask 27 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 7056 mask 27 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 7056 mask 27 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 7056 mask 27 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 7056 mask 27 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 7056 mask 27 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 7056 mask 27 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 7056 mask 27 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 7056 mask 27 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 7056 mask 27 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 7056 mask 28 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 7056 mask 28 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 7056 mask 28 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 7056 mask 28 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 7056 mask 28 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 7056 mask 28 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 7056 mask 28 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 7056 mask 28 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 7056 mask 28 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 7056 mask 28 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 7056 mask 29 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 7056 mask 29 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 7056 mask 29 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 7056 mask 29 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 7056 mask 29 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 7056 mask 29 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 7056 mask 29 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 7056 mask 29 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 7056 mask 30 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 7056 mask 30 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 7056 mask 30 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 7056 mask 30 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 7056 mask 30 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 7056 mask 30 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 7056 mask 30 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 7056 mask 30 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 7056 mask 31 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 7056 mask 31 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 7056 mask 31 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 7056 mask 31 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 7056 mask 31 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 7056 mask 31 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 7056 mask 32 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 7056 mask 32 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 7056 mask 32 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 7056 mask 32 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 7056 mask 32 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 7056 mask 32 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 7056 mask 33 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 7056 mask 33 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 7056 mask 33 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 7056 mask 33 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 7056 mask 33 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 7056 mask 33 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 7056 mask 34 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 7056 mask 34 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 7056 mask 34 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 7056 mask 34 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 7056 mask 34 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 7056 mask 34 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 7056 mask 35 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 7056 mask 35 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 7056 mask 35 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 7056 mask 35 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 7056 mask 36 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 7056 mask 36 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 7056 mask 36 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 7056 mask 36 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 7056 mask 37 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 7056 mask 37 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 7056 mask 37 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 7056 mask 37 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 7056 mask 38 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 7056 mask 38 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 7056 mask 38 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 7056 mask 38 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 7056 mask 39 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 7056 mask 39 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 7056 mask 39 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 7056 mask 39 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 7056 mask 40 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 7056 mask 40 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 7056 mask 40 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 7056 mask 40 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 7056 mask 41 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 7056 mask 41 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 7056 mask 42 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 7056 mask 42 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 7056 mask 42 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 7056 mask 42 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 7056 mask 43 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 7056 mask 43 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 7056 mask 44 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 7056 mask 44 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 7056 mask 45 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 7056 mask 45 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 7056 mask 46 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 7056 mask 46 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 7056 mask 47 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 7056 mask 47 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 7056 mask 48 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 7056 mask 48 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 7056 mask 49 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 7056 mask 49 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 7056 mask 50 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 7056 mask 50 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 7056 mask 51 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 7056 mask 51 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 7056 mask 52 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 7056 mask 52 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 7056 mask 54 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 7056 mask 54 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 7056 mask 55 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 7056 mask 55 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 7056 mask 57 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 7056 mask 57 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 7056 mask 59 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 7056 mask 59 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 7056 mask 61 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 7056 mask 61 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 7056 mask 63 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 7056 mask 63 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 7056 mask 66 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 7056 mask 66 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 7056 mask 68 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 7056 mask 68 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 7056 mask 72 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 7056 mask 72 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 7056 mask 75 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 7056 mask 75 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 7056 mask 80 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 7056 mask 80 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 7056 mask 85 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 7056 mask 85 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 7056 mask 91 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 7056 mask 91 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 7056 mask 99 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 7056 mask 99 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 7056 mask 109 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 7056 mask 109 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 7056 mask 123 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 7056 mask 123 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 7056 mask 144 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 7056 mask 144 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 7056 mask 180 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 7056 mask 180 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 7056 mask 259 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 7056 mask 259 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 7056 mask 148 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 7056 mask 148 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7056 mask 1 z259 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 28 28 112 P 7280 ops=true :=
  PivotSteps.verify_of_pass 9 28 28 112 P 7280 ops (by decide) (by decide)
    (PivotSteps.append 7056 mask 14 7266 z0 z1 step0 (PivotSteps.append 7056 mask 14 7252 z1 z2 step1 (PivotSteps.append 7056 mask 14 7238 z2 z3 step2 (PivotSteps.append 7056 mask 14 7224 z3 z4 step3 (PivotSteps.append 7056 mask 14 7210 z4 z5 step4 (PivotSteps.append 7056 mask 14 7196 z5 z6 step5 (PivotSteps.append 7056 mask 14 7182 z6 z7 step6 (PivotSteps.append 7056 mask 14 7168 z7 z8 step7 (PivotSteps.append 7056 mask 14 7154 z8 z9 step8 (PivotSteps.append 7056 mask 14 7140 z9 z10 step9 (PivotSteps.append 7056 mask 14 7126 z10 z11 step10 (PivotSteps.append 7056 mask 14 7112 z11 z12 step11 (PivotSteps.append 7056 mask 14 7098 z12 z13 step12 (PivotSteps.append 7056 mask 14 7084 z13 z14 step13 (PivotSteps.append 7056 mask 14 7070 z14 z15 step14 (PivotSteps.append 7056 mask 14 7056 z15 z16 step15 (PivotSteps.append 7056 mask 15 7041 z16 z17 step16 (PivotSteps.append 7056 mask 15 7026 z17 z18 step17 (PivotSteps.append 7056 mask 15 7011 z18 z19 step18 (PivotSteps.append 7056 mask 15 6996 z19 z20 step19 (PivotSteps.append 7056 mask 15 6981 z20 z21 step20 (PivotSteps.append 7056 mask 15 6966 z21 z22 step21 (PivotSteps.append 7056 mask 15 6951 z22 z23 step22 (PivotSteps.append 7056 mask 15 6936 z23 z24 step23 (PivotSteps.append 7056 mask 15 6921 z24 z25 step24 (PivotSteps.append 7056 mask 15 6906 z25 z26 step25 (PivotSteps.append 7056 mask 15 6891 z26 z27 step26 (PivotSteps.append 7056 mask 15 6876 z27 z28 step27 (PivotSteps.append 7056 mask 15 6861 z28 z29 step28 (PivotSteps.append 7056 mask 15 6846 z29 z30 step29 (PivotSteps.append 7056 mask 15 6831 z30 z31 step30 (PivotSteps.append 7056 mask 15 6816 z31 z32 step31 (PivotSteps.append 7056 mask 15 6801 z32 z33 step32 (PivotSteps.append 7056 mask 15 6786 z33 z34 step33 (PivotSteps.append 7056 mask 15 6771 z34 z35 step34 (PivotSteps.append 7056 mask 15 6756 z35 z36 step35 (PivotSteps.append 7056 mask 15 6741 z36 z37 step36 (PivotSteps.append 7056 mask 15 6726 z37 z38 step37 (PivotSteps.append 7056 mask 15 6711 z38 z39 step38 (PivotSteps.append 7056 mask 15 6696 z39 z40 step39 (PivotSteps.append 7056 mask 15 6681 z40 z41 step40 (PivotSteps.append 7056 mask 15 6666 z41 z42 step41 (PivotSteps.append 7056 mask 15 6651 z42 z43 step42 (PivotSteps.append 7056 mask 15 6636 z43 z44 step43 (PivotSteps.append 7056 mask 15 6621 z44 z45 step44 (PivotSteps.append 7056 mask 15 6606 z45 z46 step45 (PivotSteps.append 7056 mask 16 6590 z46 z47 step46 (PivotSteps.append 7056 mask 16 6574 z47 z48 step47 (PivotSteps.append 7056 mask 16 6558 z48 z49 step48 (PivotSteps.append 7056 mask 16 6542 z49 z50 step49 (PivotSteps.append 7056 mask 16 6526 z50 z51 step50 (PivotSteps.append 7056 mask 16 6510 z51 z52 step51 (PivotSteps.append 7056 mask 16 6494 z52 z53 step52 (PivotSteps.append 7056 mask 16 6478 z53 z54 step53 (PivotSteps.append 7056 mask 16 6462 z54 z55 step54 (PivotSteps.append 7056 mask 16 6446 z55 z56 step55 (PivotSteps.append 7056 mask 16 6430 z56 z57 step56 (PivotSteps.append 7056 mask 16 6414 z57 z58 step57 (PivotSteps.append 7056 mask 16 6398 z58 z59 step58 (PivotSteps.append 7056 mask 16 6382 z59 z60 step59 (PivotSteps.append 7056 mask 16 6366 z60 z61 step60 (PivotSteps.append 7056 mask 16 6350 z61 z62 step61 (PivotSteps.append 7056 mask 16 6334 z62 z63 step62 (PivotSteps.append 7056 mask 16 6318 z63 z64 step63 (PivotSteps.append 7056 mask 16 6302 z64 z65 step64 (PivotSteps.append 7056 mask 16 6286 z65 z66 step65 (PivotSteps.append 7056 mask 16 6270 z66 z67 step66 (PivotSteps.append 7056 mask 16 6254 z67 z68 step67 (PivotSteps.append 7056 mask 16 6238 z68 z69 step68 (PivotSteps.append 7056 mask 16 6222 z69 z70 step69 (PivotSteps.append 7056 mask 17 6205 z70 z71 step70 (PivotSteps.append 7056 mask 17 6188 z71 z72 step71 (PivotSteps.append 7056 mask 17 6171 z72 z73 step72 (PivotSteps.append 7056 mask 17 6154 z73 z74 step73 (PivotSteps.append 7056 mask 17 6137 z74 z75 step74 (PivotSteps.append 7056 mask 17 6120 z75 z76 step75 (PivotSteps.append 7056 mask 17 6103 z76 z77 step76 (PivotSteps.append 7056 mask 17 6086 z77 z78 step77 (PivotSteps.append 7056 mask 17 6069 z78 z79 step78 (PivotSteps.append 7056 mask 17 6052 z79 z80 step79 (PivotSteps.append 7056 mask 17 6035 z80 z81 step80 (PivotSteps.append 7056 mask 17 6018 z81 z82 step81 (PivotSteps.append 7056 mask 17 6001 z82 z83 step82 (PivotSteps.append 7056 mask 17 5984 z83 z84 step83 (PivotSteps.append 7056 mask 17 5967 z84 z85 step84 (PivotSteps.append 7056 mask 17 5950 z85 z86 step85 (PivotSteps.append 7056 mask 17 5933 z86 z87 step86 (PivotSteps.append 7056 mask 17 5916 z87 z88 step87 (PivotSteps.append 7056 mask 17 5899 z88 z89 step88 (PivotSteps.append 7056 mask 17 5882 z89 z90 step89 (PivotSteps.append 7056 mask 17 5865 z90 z91 step90 (PivotSteps.append 7056 mask 18 5847 z91 z92 step91 (PivotSteps.append 7056 mask 18 5829 z92 z93 step92 (PivotSteps.append 7056 mask 18 5811 z93 z94 step93 (PivotSteps.append 7056 mask 18 5793 z94 z95 step94 (PivotSteps.append 7056 mask 18 5775 z95 z96 step95 (PivotSteps.append 7056 mask 18 5757 z96 z97 step96 (PivotSteps.append 7056 mask 18 5739 z97 z98 step97 (PivotSteps.append 7056 mask 18 5721 z98 z99 step98 (PivotSteps.append 7056 mask 18 5703 z99 z100 step99 (PivotSteps.append 7056 mask 18 5685 z100 z101 step100 (PivotSteps.append 7056 mask 18 5667 z101 z102 step101 (PivotSteps.append 7056 mask 18 5649 z102 z103 step102 (PivotSteps.append 7056 mask 18 5631 z103 z104 step103 (PivotSteps.append 7056 mask 18 5613 z104 z105 step104 (PivotSteps.append 7056 mask 18 5595 z105 z106 step105 (PivotSteps.append 7056 mask 18 5577 z106 z107 step106 (PivotSteps.append 7056 mask 18 5559 z107 z108 step107 (PivotSteps.append 7056 mask 19 5540 z108 z109 step108 (PivotSteps.append 7056 mask 19 5521 z109 z110 step109 (PivotSteps.append 7056 mask 19 5502 z110 z111 step110 (PivotSteps.append 7056 mask 19 5483 z111 z112 step111 (PivotSteps.append 7056 mask 19 5464 z112 z113 step112 (PivotSteps.append 7056 mask 19 5445 z113 z114 step113 (PivotSteps.append 7056 mask 19 5426 z114 z115 step114 (PivotSteps.append 7056 mask 19 5407 z115 z116 step115 (PivotSteps.append 7056 mask 19 5388 z116 z117 step116 (PivotSteps.append 7056 mask 19 5369 z117 z118 step117 (PivotSteps.append 7056 mask 19 5350 z118 z119 step118 (PivotSteps.append 7056 mask 19 5331 z119 z120 step119 (PivotSteps.append 7056 mask 19 5312 z120 z121 step120 (PivotSteps.append 7056 mask 19 5293 z121 z122 step121 (PivotSteps.append 7056 mask 19 5274 z122 z123 step122 (PivotSteps.append 7056 mask 20 5254 z123 z124 step123 (PivotSteps.append 7056 mask 20 5234 z124 z125 step124 (PivotSteps.append 7056 mask 20 5214 z125 z126 step125 (PivotSteps.append 7056 mask 20 5194 z126 z127 step126 (PivotSteps.append 7056 mask 20 5174 z127 z128 step127 (PivotSteps.append 7056 mask 20 5154 z128 z129 step128 (PivotSteps.append 7056 mask 20 5134 z129 z130 step129 (PivotSteps.append 7056 mask 20 5114 z130 z131 step130 (PivotSteps.append 7056 mask 20 5094 z131 z132 step131 (PivotSteps.append 7056 mask 20 5074 z132 z133 step132 (PivotSteps.append 7056 mask 20 5054 z133 z134 step133 (PivotSteps.append 7056 mask 20 5034 z134 z135 step134 (PivotSteps.append 7056 mask 21 5013 z135 z136 step135 (PivotSteps.append 7056 mask 21 4992 z136 z137 step136 (PivotSteps.append 7056 mask 21 4971 z137 z138 step137 (PivotSteps.append 7056 mask 21 4950 z138 z139 step138 (PivotSteps.append 7056 mask 21 4929 z139 z140 step139 (PivotSteps.append 7056 mask 21 4908 z140 z141 step140 (PivotSteps.append 7056 mask 21 4887 z141 z142 step141 (PivotSteps.append 7056 mask 21 4866 z142 z143 step142 (PivotSteps.append 7056 mask 21 4845 z143 z144 step143 (PivotSteps.append 7056 mask 21 4824 z144 z145 step144 (PivotSteps.append 7056 mask 21 4803 z145 z146 step145 (PivotSteps.append 7056 mask 22 4781 z146 z147 step146 (PivotSteps.append 7056 mask 22 4759 z147 z148 step147 (PivotSteps.append 7056 mask 22 4737 z148 z149 step148 (PivotSteps.append 7056 mask 22 4715 z149 z150 step149 (PivotSteps.append 7056 mask 22 4693 z150 z151 step150 (PivotSteps.append 7056 mask 22 4671 z151 z152 step151 (PivotSteps.append 7056 mask 22 4649 z152 z153 step152 (PivotSteps.append 7056 mask 22 4627 z153 z154 step153 (PivotSteps.append 7056 mask 22 4605 z154 z155 step154 (PivotSteps.append 7056 mask 22 4583 z155 z156 step155 (PivotSteps.append 7056 mask 23 4560 z156 z157 step156 (PivotSteps.append 7056 mask 23 4537 z157 z158 step157 (PivotSteps.append 7056 mask 23 4514 z158 z159 step158 (PivotSteps.append 7056 mask 23 4491 z159 z160 step159 (PivotSteps.append 7056 mask 23 4468 z160 z161 step160 (PivotSteps.append 7056 mask 23 4445 z161 z162 step161 (PivotSteps.append 7056 mask 23 4422 z162 z163 step162 (PivotSteps.append 7056 mask 23 4399 z163 z164 step163 (PivotSteps.append 7056 mask 24 4375 z164 z165 step164 (PivotSteps.append 7056 mask 24 4351 z165 z166 step165 (PivotSteps.append 7056 mask 24 4327 z166 z167 step166 (PivotSteps.append 7056 mask 24 4303 z167 z168 step167 (PivotSteps.append 7056 mask 24 4279 z168 z169 step168 (PivotSteps.append 7056 mask 24 4255 z169 z170 step169 (PivotSteps.append 7056 mask 24 4231 z170 z171 step170 (PivotSteps.append 7056 mask 25 4206 z171 z172 step171 (PivotSteps.append 7056 mask 25 4181 z172 z173 step172 (PivotSteps.append 7056 mask 25 4156 z173 z174 step173 (PivotSteps.append 7056 mask 25 4131 z174 z175 step174 (PivotSteps.append 7056 mask 25 4106 z175 z176 step175 (PivotSteps.append 7056 mask 25 4081 z176 z177 step176 (PivotSteps.append 7056 mask 25 4056 z177 z178 step177 (PivotSteps.append 7056 mask 26 4030 z178 z179 step178 (PivotSteps.append 7056 mask 26 4004 z179 z180 step179 (PivotSteps.append 7056 mask 26 3978 z180 z181 step180 (PivotSteps.append 7056 mask 26 3952 z181 z182 step181 (PivotSteps.append 7056 mask 26 3926 z182 z183 step182 (PivotSteps.append 7056 mask 26 3900 z183 z184 step183 (PivotSteps.append 7056 mask 27 3873 z184 z185 step184 (PivotSteps.append 7056 mask 27 3846 z185 z186 step185 (PivotSteps.append 7056 mask 27 3819 z186 z187 step186 (PivotSteps.append 7056 mask 27 3792 z187 z188 step187 (PivotSteps.append 7056 mask 27 3765 z188 z189 step188 (PivotSteps.append 7056 mask 28 3737 z189 z190 step189 (PivotSteps.append 7056 mask 28 3709 z190 z191 step190 (PivotSteps.append 7056 mask 28 3681 z191 z192 step191 (PivotSteps.append 7056 mask 28 3653 z192 z193 step192 (PivotSteps.append 7056 mask 28 3625 z193 z194 step193 (PivotSteps.append 7056 mask 29 3596 z194 z195 step194 (PivotSteps.append 7056 mask 29 3567 z195 z196 step195 (PivotSteps.append 7056 mask 29 3538 z196 z197 step196 (PivotSteps.append 7056 mask 29 3509 z197 z198 step197 (PivotSteps.append 7056 mask 30 3479 z198 z199 step198 (PivotSteps.append 7056 mask 30 3449 z199 z200 step199 (PivotSteps.append 7056 mask 30 3419 z200 z201 step200 (PivotSteps.append 7056 mask 30 3389 z201 z202 step201 (PivotSteps.append 7056 mask 31 3358 z202 z203 step202 (PivotSteps.append 7056 mask 31 3327 z203 z204 step203 (PivotSteps.append 7056 mask 31 3296 z204 z205 step204 (PivotSteps.append 7056 mask 32 3264 z205 z206 step205 (PivotSteps.append 7056 mask 32 3232 z206 z207 step206 (PivotSteps.append 7056 mask 32 3200 z207 z208 step207 (PivotSteps.append 7056 mask 33 3167 z208 z209 step208 (PivotSteps.append 7056 mask 33 3134 z209 z210 step209 (PivotSteps.append 7056 mask 33 3101 z210 z211 step210 (PivotSteps.append 7056 mask 34 3067 z211 z212 step211 (PivotSteps.append 7056 mask 34 3033 z212 z213 step212 (PivotSteps.append 7056 mask 34 2999 z213 z214 step213 (PivotSteps.append 7056 mask 35 2964 z214 z215 step214 (PivotSteps.append 7056 mask 35 2929 z215 z216 step215 (PivotSteps.append 7056 mask 36 2893 z216 z217 step216 (PivotSteps.append 7056 mask 36 2857 z217 z218 step217 (PivotSteps.append 7056 mask 37 2820 z218 z219 step218 (PivotSteps.append 7056 mask 37 2783 z219 z220 step219 (PivotSteps.append 7056 mask 38 2745 z220 z221 step220 (PivotSteps.append 7056 mask 38 2707 z221 z222 step221 (PivotSteps.append 7056 mask 39 2668 z222 z223 step222 (PivotSteps.append 7056 mask 39 2629 z223 z224 step223 (PivotSteps.append 7056 mask 40 2589 z224 z225 step224 (PivotSteps.append 7056 mask 40 2549 z225 z226 step225 (PivotSteps.append 7056 mask 41 2508 z226 z227 step226 (PivotSteps.append 7056 mask 42 2466 z227 z228 step227 (PivotSteps.append 7056 mask 42 2424 z228 z229 step228 (PivotSteps.append 7056 mask 43 2381 z229 z230 step229 (PivotSteps.append 7056 mask 44 2337 z230 z231 step230 (PivotSteps.append 7056 mask 45 2292 z231 z232 step231 (PivotSteps.append 7056 mask 46 2246 z232 z233 step232 (PivotSteps.append 7056 mask 47 2199 z233 z234 step233 (PivotSteps.append 7056 mask 48 2151 z234 z235 step234 (PivotSteps.append 7056 mask 49 2102 z235 z236 step235 (PivotSteps.append 7056 mask 50 2052 z236 z237 step236 (PivotSteps.append 7056 mask 51 2001 z237 z238 step237 (PivotSteps.append 7056 mask 52 1949 z238 z239 step238 (PivotSteps.append 7056 mask 54 1895 z239 z240 step239 (PivotSteps.append 7056 mask 55 1840 z240 z241 step240 (PivotSteps.append 7056 mask 57 1783 z241 z242 step241 (PivotSteps.append 7056 mask 59 1724 z242 z243 step242 (PivotSteps.append 7056 mask 61 1663 z243 z244 step243 (PivotSteps.append 7056 mask 63 1600 z244 z245 step244 (PivotSteps.append 7056 mask 66 1534 z245 z246 step245 (PivotSteps.append 7056 mask 68 1466 z246 z247 step246 (PivotSteps.append 7056 mask 72 1394 z247 z248 step247 (PivotSteps.append 7056 mask 75 1319 z248 z249 step248 (PivotSteps.append 7056 mask 80 1239 z249 z250 step249 (PivotSteps.append 7056 mask 85 1154 z250 z251 step250 (PivotSteps.append 7056 mask 91 1063 z251 z252 step251 (PivotSteps.append 7056 mask 99 964 z252 z253 step252 (PivotSteps.append 7056 mask 109 855 z253 z254 step253 (PivotSteps.append 7056 mask 123 732 z254 z255 step254 (PivotSteps.append 7056 mask 144 588 z255 z256 step255 (PivotSteps.append 7056 mask 180 408 z256 z257 step256 (PivotSteps.append 7056 mask 259 149 z257 z258 step257 (PivotSteps.append 7056 mask 148 1 z258 z259 step258 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7056

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness7056 : BoundedSquare 9 28 :=
  LiftTwo.bounded 9 28 Ex7056.P 7280 Ex7056.ops (by decide) (by decide) Ex7056.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact witness7056
