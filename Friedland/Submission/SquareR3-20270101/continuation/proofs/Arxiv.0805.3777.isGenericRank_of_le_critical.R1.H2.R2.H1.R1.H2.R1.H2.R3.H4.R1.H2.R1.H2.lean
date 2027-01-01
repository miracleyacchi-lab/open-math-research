import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H2_R1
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
namespace Friedland.Binary.Ex5508
def P : Array Point := #[(60688,160751,97862),(35014,36318,48797),(113582,177379,1687),(44346,131802,121562),(117742,158519,21186),(43782,145299,245468),(80826,183527,10721),(95446,99358,44411),(92207,248045,118495),(124686,190072,110779),(20599,44153,62394),(6729,29085,34715),(66358,228518,242177),(129891,154778,16601),(101478,180471,100576),(103494,195585,232591),(13327,240899,76331),(26865,176747,58800),(95120,207880,110561),(116599,22994,202528),(34962,238913,55022),(51976,73711,89565),(106105,11324,52294),(92904,232365,1382),(115262,107791,14363),(117416,99305,221724),(64450,36476,6156),(31030,111340,193000),(118806,223015,29373),(126356,156460,1016),(15891,200374,151703),(25910,234699,223399),(26615,86565,2164),(116979,21890,34914),(70749,240559,4579),(65642,22240,150203),(65109,140926,241416),(25976,110129,18041),(52185,50375,167436),(100257,24489,183724),(75996,38105,45235),(123171,159617,188649),(125610,10801,14202),(35389,145506,179104),(79480,223344,39140),(97669,70337,193170),(130402,150807,261611),(4488,31808,227715),(92468,105479,249279),(118770,62073,42400),(80102,132360,11281),(96469,95931,221687),(88359,136855,154733),(74087,203064,180281),(11370,227377,91016),(14414,226502,231135),(76565,95832,118306),(27530,105427,52107),(129247,248226,150585),(97741,4815,99338),(104776,159318,86170),(81,113659,29284),(27975,58119,116396),(35342,85121,213569),(11642,80519,165023),(37341,27020,135661),(102774,14461,6657),(49989,204662,146915),(105848,112365,130373),(45362,185978,203892),(32541,148381,193362),(8688,111414,169831),(30272,25107,252727),(99712,105095,133662),(48886,250569,225419),(73462,96826,36474),(87492,76100,44843),(90787,221060,229512),(33937,7701,13240),(123139,255659,212229),(22644,68934,248125),(21524,258518,31527),(79503,38882,3113),(6400,15968,118080),(27342,206197,101943),(38567,160314,3879),(126673,209371,92939),(37357,36870,126070),(73654,72805,35993),(126062,22699,195953),(72871,77598,182450),(15458,17196,110082),(59166,37361,184509),(73653,200323,208376),(50201,154187,232569),(105218,44324,173851),(93778,71869,202298),(78288,230754,159510),(64807,91455,26012),(121005,12704,72575),(69316,33645,45438),(104650,165068,215058),(11046,42527,204512),(103501,58303,225211),(1706,53188,46099),(62081,119721,155065),(73302,143002,101787),(10905,45364,143818)]
def ops : ℕ := 0x2006002000800a00300380200120100058038014011006004801a013fff805003601600a805c03201e007806803001c011807c03a0210100094048027014809804402a01400b005a02f01a00ac05c03301900c3ffe03101a80d807003901d00f006e03e01d80f40800430238104085fff01f8120088045023012809804b024813c09a05002701440ac05402901540a605702c01640b405c02d81740bc05f03081800c4064032819bffe063034819c0d006a03581b40d806f03701c00e607103901d00ea07603c7ffc0ee07a03c81ec0fc07d03e02000fe081042820c104084043021c112088045022c124090046823011c08f048824c12c09704a825013009904d7ffc13a09f04d82781400a304e02841480a205282981540a705402a4157fff05702b015e0ad05802c41640b405a82cc16c0b705c82e017a0ba05d82f017c0c105f83001840c606283101860c706483281960c8fff83341980ce06883481a60d5068033c1a80d706c03581b414406c836c28a148fff85182941470a4853029614e0a6853c2a01520a8854c2a81560aa855c2b61580ac85682ba15c0af85902c015e0b105942c216706f7ffc2c61690b305a02d416c0b585b42de1700b985b82e41710ba85d02ec17a0bc7ffc2ee1790bd85fc2fa1800be05f83021870c186083081860c2862431418c0c6862c31c1880c786403221960c9065432e1940c98373ffe1980cc866c33e19a0ce068433a1a00d1068c33c1a50d2069c3501a6fff86a83561a90d606b43601af0d886b83661b40d906d436e1b80db06f03721ba0de86f83801bf0dd87083821c50e1871038e1c80e307241ba1cd0e5fffc3981ca0e7073c3a21d00e987483ac1d40ea875c3b61d80ec87683bdfff0ee077c3c21dd0f007903c61e50f107983d01ea0f7079c3d61ed0f487b03de1f20f987d43e21f40f807d83f01f90fb87f43f80e10fd7ffc3f61ff0ff0808406200102880440820a103081c41020910588384182101078837ffe21410b8848422219109886042a21c10b086843622010f088843a28a1440a2451628d146087c51c2911478a405262210718a48528295fff8a7052c29914c0a7852e2a014e8a6853e29b1518a985442a1fff8a9054e2a51548aa05562aa1580ab455c2af1588ac85682ac1598ad856a2b815b8ae85722bb15e8af85802bc1608b0c5842c5113038bffe2bf1630b1058e2ca1648b2c5982c81670b345a22cf16a0b405ac2d7fff8b485a62d516c8b605b62da16e8b845be2de1720b805b82e51710b985ce2e91750b8c5d82ee1740bb45de2f41758bd85e42f0179888c1bffff17a8bc45f02f917d0bec5ee2fc17f0bfc6043011800bf46063041830c17ffe3071840c286163091860c3861a30f1880c4862231318a8c5062c31718d0c6063231b18e0c7463c3211900c7c6443241918ca844a0e4fff8c946503261938cb86523321958cb065a32f1980ccc66233519a0cf866e336fff8ce067a33919e0d0067633a19f8d0c6823441a28d186903421a58d2868e3491a98d346a034e1aa8d306a23541a78d486ac227074fffc6b035d1ad0d6c6ae35e1ac8d706ca3601b10d7c6c23691b18d906d5fff1b30dc46ce36b1b60f3079a3cf1e70f407a23d21ea0f4c7ac3d81ed8f547b43d91eb8f747be3dc1ef0f807c43e11f38f8c7cc3681120383ffe3e41140fa47ca3ec1f40fa87d63ee1f68fbc7e43f11f80fd07ea3f7fff88b47ec3f81fe0fcc7f23fa1fd8ff47fc4001ff9004804403202101480c407205102481a40c208902081641020710488284131b908b81d5fff20a906082c40f20b906483641d20e107c83442020f1088842423212109484dfff21390a485442821610ac85a43021a90bc86643721910d085c43621890e487043c21d10f488043f21d90f888a4442208dbc4560e72237ffc884448224910c89644c225114089a447227113c8a245222991548a845622bfffc8b245b22d11708bc45f23011608ba461231919c8c446a23291908d046923591988d846e23791c48da47423811c86e622f075fffc8ea47623b91cc8f047c23d11ec8fa47923f11fc9004812411214910486fff920c90e4842449228916490247123091a492247925092249324d125c92c49d24a926493049b24e129093c49f250128494a37511883b7ffe4a2251929894e4a825612a49604aa25712b49564af25992dc96a4b925b1440a23fff289144ca2a51a28a145ca3051c28c946ca3c51d292147ca40521291148ca4c5252949458a5052a29594b0a4e4ba1bb08c81dc52e297fffca5a53029a14c8a6253329b94d8a6a53829c94f0a7c53a29d94f7ffe53f2a01504a885422a1951ca925452a59520a8c54c2a71528a9e54d2a81544aa85532ab9548aba5552ac9558ab055a25f0de846c0f22ae7ffcab655e2b0957cac85682b1158cac05662b2959cad256f2b695b0ad656afff95c4adc5702ba15c8af05732ba95d8af257a2bd9600aee57d2bf15f0afe5812c19620b045852c31610b1258a2c392e06e8230076162fffe58c2c69638b2658f2cb1644b205922cb9668b285952cc1664b39fff2cd9674b3e5a12cf1688b545a02d3169cb465a52d216a0b565a92d616b8b5e5ad2d816c4b645b32da16d8b6e5b52dc16e897837811a03c0b7a5bb2df16fcb725c0fff96f0b825c32e11720b965c42e39718b8a5cafff9730b925cd2e71740ba25cf2e9174cba85d52eb1760bae5db2ef9768bb25dc2ee9778bc05e12f21788bcc5e32f297a0bce4b21b708a81cc5eafff97a4bd65ec2f797b8bda5f12f997c8be05f62fc97d0bf45f72fe7ffcbfa5fb2ff1808c0065932a9958cb065432b9968cb665c32e9980cbe66132f198ccc46673329990cd066b33319a4cd45ff25d8ddc4660ef3377ffccde67133699c8cd867033a19cccec67533b99e4cf067a33e19eccfa67e33f9a07ffe6833401a08d086853431a1cd1068a3449a30d1668e3481a34d2268f34b1a48d2669534a1a5cd3069a30092f46f22350789a64d3669c34e9a80d3ffff34f1a84d486a53519a98d446a83539aa4d546ab3567ffcd5c6af3589ad0d5a6b33581ad4d646b635e1ae0d726b735d1aecd7a6bf3601af8d826c53621b0cd8e6c2364180c97e37b11b83ccd8c6c93667ffcd946cf3659b40d9a6ce3689b4cda86d236a9b5cdb06d6fff9b64db66da36e9b70dbc6e13721b7cdc06e93719b88dd06e53731b9cdda6ec3751bacddc6f03791bc4de66f43779bd8c084c01be08e01e9fff37c1bdcdea6fa37d9bf0df26fd37f9bf8e007043819c18e027073811c17ffe7083859c34e147093861c40e1e70e3889c48e2671638a1c54e3071938d9c5ce3a71f3901c70e3471e3911c94e466052608df44720f5fff9c84e487263939ca0e5272a3959cc0e5872d3971cc4e5e7323999cdbffe73539f1cd0e6e73a39d9cf4e7074139f9d0ce807443a29d18e8e7423cc1e6cf3c79a3d21e64f3a7a03ce1e88f42748304131070023c07c1e7cf4e7a33d2fffcf5c7a83d49ea8f587ad3d59ec4f647af3d81eccf687b63da9edcf767b9fff9ef0f7c7bd3df9f00f747c33e31f10f847c13e39f38f9e7c83e29f2cf927cc3e69f44fa07d239c97d496236d1148397ffe7d63ec9f54fb67d73ea1f60fba7d33ef9f68fc07de3f11f84fc87e5fff9f8cfce7e63f41facfd47e93f61fbcfda7f03f91fccfe27f43fc1fd4fec7f93fb9fe8ffe7fc3ff1ff50047fb4009d38c144c61c108f81f48034027ffd00a806405a02500e808407a02902080d4062039022815409a053ffe81c40b206103281740d207903a81b40fa081042823413208904e82541420a905282c417a0b505683441720c0e9860f2658e1c4860ff418a0cbffe83541ba0e507083c42020f506683b41f20e9082842423a0fd087fff422211508c849426212909684d428214509e84e429215d0a685642c21550b285442da1750bc85c43021850c4749306132070824007e7ffd0c885f431a1950cc868433a1a50d6870436a1c50e4874439a3751b9fff43b21d51bc8e243ba3851be8e0471a3911ca8e8473a3991d28ec476a3ad1d48ee477a3c11e28f247aa3d11ec8793a998409983881220403ffe8f347ba3e51f08fa47ea3ed1f88fe47fa401202902481a41d20c90a4827ffd20a909486243d216908487244122290d489244d22891548b245d23091948da47923891f490a47524491a4411d44c1a4c91c289041fbfff491a48124a92449324a9252927495a4b525093049724c525893349924d5268938fffa4d925e93749ca4e927893d49fa50527693e4a125012889454a1a51928e94b4a5252129294d4a621e0ea460e2650e184840fefffa53929e9524a8a5512a09554aba54d2b49584ab25652b695d4b025712c7fff4af25852be9644b3259d2d29654b125a12da96a4b625b92d696f4b825c52ea9724bb25d12e69774bca5f90d475430913387142460817ffd2f097c4bd25fd2f697d4c226093029834c3a60130c9884c2a625317fff4c7a62931898d4c8265532698e4c926593349914ca267932e9984cea66d33299f4d0268934c9a14ce269134e8843a818589a438e125041bffe9a34d426a934a9ac4d4a6b53569af4d926d935c9b34d826e93689b1fffa6d53769b84dba7153789b94df26f537e9c04e1270538e9c34e4a72d39a9c64e627293909ce4e8a76139e9d64419d58c284d01c609202089d9fffa7413b49d44eda7713bca22510288d450a21512a89144ca29513a8bfffea2a518a8ad45aa3051728cd464a2c51a28dd470a3651d28f546aa3b51ca8f147ea4051f2905486a454eba1b8e9e60b2638e0c47e0fbfffa911484a46524292548ea4c525a935494a51527293d4a4a50529a953ffea5552ba9594b6a5c52c29754b2a5a52f29854c0a5f531298d4c8a66535a9a54d8a6a533a9a14caa6e536a7810fe75930a934471a249082a9bd4e0a72538a9cfffea7753aa9e14e8a7653e29e94f2a7b53eaa0d4fea7e5402a19503fff542aa11504a875442a29516a8d5462a2551ca90548aa3d524a95549aa5d528a9654caa6d3a48873a5181898437e11d03dbffea9a54eaa71530a9f54f2a8d548aa0552aa89554aa75542a85552aad5532ac155dfff555aab155eab3558aac9568ab555caaed56cab855baaf1574ac155faaf9580abd5612b1158a9dd4441d54c224cd1c48914203fff561ab2158cac7565ab31592aca566ab3d5a0ace5692b4d5a2ad456aab5bffead756dab655b0ada56e2b755bcae05712b7d5c6ae55722b995c2aea574ab9d5d6aed5762ba15dcaf64f0a218eb861826a0e40498108fff9d615e2af057c2bbd5e8af95792bd55f4afb57babf15fcaf35802bfceb5fff580ac09608afd5832c0d60eb09582ac2d618b0a587ac4161ab115872c4962cb1358a2c6963eb1558da7910f475d30c935472224d084ac73ffeb1d58c2c79644b255b3ac856c8b205b2ad996d0b6a5b4adb96d6b725b67ffd6dab795b7add16ecb705b8add56e6b775bc2df16fab7a5bfaded6fcb815c1ae01708b855c12c913ca8923b118789b439612904390de87c444fffd0fa88543da22911688d446223912889644ba24d13889544c7ffd13289d44821f90d885a42420d90488124001fb8fb87ca3dc1e99710b865c3ae25714b8c5c7ae2d6529e244d1d98c444de1cd0958224b8dfffae4971cb905cb2e45726b975ca2e6172ab995cd2e79736b9c5cefffd73eba25d02e85746ba55d32e9174eba95d42ead754bac5d82eb575cbb15d7aec9766bb45daaef5772b264f52278ec661f26d8e5c4a610f440fffd770bb65dd2edd778bbb5df2f0977ebc15e2af0d780bc85e22f2d78c8a05e52f31793fff5e6af1d7a0bce5edaf3d7aebd25e8af4d7a8bd65ed2f557b0bdc5f02f657bcbe1584271110073c2fc12d06e022c0747ffd7bebe25f2af757c6be85f22f9d7ccbea5f4afad7d8bf15f6afb97dffff5f92fc17e8bf75f9afe17ecbf55fd2fe57f8bfd5fdb011800bfe5ffb009802c05604b00d80ec066062cbd3e08a13b418909c039c12c0451814c0efffb02d810c10606b045828c0f609b05982ec1560c3065824c1a610fffd836c1d60e307983ec20611308d84ac2461330a584ec2a61430c9856c2d61630c5860c3461730cd6509eb4549d94c424dd1cc8954222c35fffb0d9874c37617b0e1876c3c61cb0f587cc41621b0fd884c406223117ffec46623b121896c496253139898c4d62831458a6c4f62931518aac5762c31718b4c5665432a58c0b304f6229cec862026e0e604a8110fffb2a9956cac65732b5962cb065a32d995ecb765932ed966cb5661b2e3ffecb965d32f197ccbd65fb30598ccc0661331198ecc56653321992ccd666332d99ccd0668b33d9a4c5e598a7b914c769312938473a25908ab34fffecd466bb3599b8cd566cb3759b4cde66c336d9bece0671b3859c5fff67333919d4ce5673b3a19dcce967b33ad9decec676b3c19e2cf467933e19e6cf767cb3e99facf562cacb93da8a83b3988c9be39b12b844fffecfc67fb3f9a00cfb680b409a06d04682b41da0cd08684b429a16d0cfffb435a1ed126873441a22d1368ab45da28d1668c3465a34d1e68eb495a36d1c6913481a3ed21691b17d6649ef4559db0c504e41d00970231fff6933491a58d2b69434a5a4ed2f696b4b9a54d33698b4d5a60d346997ffda6cd3769d34e1a78d3e69eb4e5a76d3f6a0b509a8ed436a2b501a8cd446a5b521a92d4c6a5353d8c2b334f8a2a8ede62b2738e8c4be11bfffb535a9cd506a93551aaad536ab3545aaed5a6ac3565ab6d5c6aeb585ac1fff6afb579ac4d636b23595accd676b4b5a1adcd6a6b635b5ad6d716b7b5c1aead726bdb5cdaecc6259b27c915c76a313138873c25a08b35d1af0d776be7ffdaf2d81631b5e9afcd846bfb5f5b0ad806c1b609b17fff6c7b1a5b0cd886c4b61db18d8d6c93629b26d906ca3655b2cd976cc3671b3ad996cd3679b52da56392cd53ee8ac3b918b89d43a61310479b4cda7fffb6b5b40da46d536b1bd8da86db36ddb5cdf06f6b7bdbdcdf16dc36e7ffedb06f937d9beadf36fa37e1beedf96fd37f1bfedfe6fdb801bfae02701b805c0ae046dd31996689f34569dacc4e4e31cf896c22ffff59f3825c10e06703b8318d0e0d705382dc26e0f7073841c2ce1470aacdfffee1263a385dc22e1970d3861c36e1c70f3875c3ee20710b889c46e247143895c4ce27715b6ed8ecb414fea2d8eea6312768ea44ca121fffb8b5c54e2c71738a5c64e2f71838c5c6ce3371a38d5c70e3771cb8e9c78e3b71ffffdc7ae3e720b909c80e45721b911c8ee467243925c94e4b726b931ca0e4f7273945b64c64595279914475e30d135872424e0857ffdca6e526c73951caae5672bb979cb0e5a72db971cbae6072cb991cc7fff7313985cbee696c8b995ccce6a733b9adcd8e6873839b5cdce6f738b9c9ce6e7673cb9d1ceedbe639aced3e88af3ba18c09d83a81320483ffee7573c39e9cf8e7b73eba01d04e7e74239fdd02e877433a0dd0ae897447ffdd16e8c746ba3dd20e937453a39d24e9174aba59d28e9774cba61d34e9b74eba71d3cea06deb1d5688a0045c1de0c684f01d609a0248e9f7517ffdd46ea4750ba95d4cea77543aa5d54eac7573ab5d66eab758fffdd64eb4757bac1d6ceb575c3addd7aec075e3ae5d7ceba762bb11d8cec77643b29d92ecc766b7218eeb404ff22e4eec6322770ea84cc122fffbafd8f0c79767bb2dd9ced3768bb41da8ed276abb65daced776ebb6bffec8463d3b6ddb0edc76fbb91dd4ee876f3ba5df4eeb7993bb1ddcf31799bcc1e6ef3479b3bc1b80c825a2a80517a77931a93c475a269092bb81dccf3979afffde76f3d79d366de7cf387a0bd0de78f447a33d01e8adbc7a4bbede85fff7a63bf1e8ef4d7a7bd21e94f4e7a5bd41ea4f537aa3d55eaef567ac3d65dc2d9f62dac5d3a688f3a5981c98637f11d83dfffedbf7adbd69ebaf5e7b03d71d76f5f7b13d85ecaf6a7b33d91ed2f6cfffbd9db86f6e7b43dadd84f6d7b93dcdee0f717b7bdd9ef2f747bbbde1ef4f7b7bebdf9ef8f006e4b1fd68c9fc45e1de8c6c4f21d709a824cf7f7c0fffdf00f847c13e0df0af8a7c33e25f10f8d7c5be3df20f8c7c73e49f27fff7c8be51f2af967cbbe69f36f987ce3e7df3af9e7d03e85f4cfa37d13e95f48fa877eb7058f8b394faa2c4eda6292728e844ba119fffbbb5f52faa7d3beb1f5cfad7d7bec5f60fb27d9bed1f6afb67dd3edde02fb87ddfffdf72fbf7df3f05f78fc07e1bf11f84fc57e4bf19f950747e3bf21f98fcb7e6bbbdb56c67591a77d136757309933c716247081fffd3f4fce7e83f49fa2fd47e9bf59faafd77ecbf75fb4fdb7ee3f61fc6fe25017ffdfbcfe47f33fa5fbefe77f53fadfcafec7f73fa1fdeff07f8bfb5fecff47fcbfddde2dc6641acfd3f68b73b998bc9d63a7131847d174ffb77ffffdff0ffa63dbff1ffaffe7ffc00200300780340220050094587ffd8faf02805402e021013806403a01b07580941de0ed079810c1ee0f907883ec21a01eefe6e53215694a0645f1df8c744f61d909b8255fff7f941ea0fd07f6e6421e101082840c20e111089846423e68d08a987fffe116dc780a423a12b091846c24e12509884a427e13509084f42721330a184dc28e141011787372d90cb424ffa2eceee6332778eac4ce123fffb19614509d853c05614b0a4855429a15b0ac85742be1570b0859c2c990f0b580d7ffe1630b485b42de1710bd85cc2f21830c085f42fe1850c5862431a18f0c380e3be1b68c6c59627a114876030e136072825008641021910cb864c32bfff0ce868c3421a50d386a435619f0d786c43661b7fff86b40761b50dc870439e1c30dd871c3921c50e69a2c3a21d931197f43961d71b8874c079e1edcf6442d0d4068bf3bd98dc9e63af135849d8db0effffb1b9d86ef28753f821db0f387943d21dd0f587b43ee1ef0fa644b22e033fff782c059d8300387e43e61fd10187c43f61ff105882440220d2fc883c42e03eef36d7b1ad64e9e344f9d6cc2e4d31c7892c20ec8a7fabbd22111098857ffe21f10c886c44a22d1bd887445e2231cb8dcb23bfff03e789c46223311e88dc46a24111c890c84a3751288de473638712397ec72a245042782374591ab38502a304efa63927a8ec44da129fffc111e191cf89244b23b911d8f2c4a62551bb8f0c7823bf1de8e347bbffef1282844b622112e8eec4c62571e78f147aa3df1f08f8c7923a11be8a64c863f912f828bc35b9ac8c5a3a81118077c31c13d076026c0947ffde0f13089944d226713589d447e27d13789e44da27713f89ec502289fff8a13c2e29b14f8a8c50627312788ac40e1e30df866c2ee153097842c6fe61d2278a74159e2adce647ad2540e8c33bf98ec9ee3b313784ae2a6f0a8a8406e2af1468a94553fff15d8af457e3831778e0474a38b1cefffc555e0714581045822871c28ac458a3991c88f347563a31d38ea47623d3300901c59207ef106e8325d690a0f4659e1cc864ff1dd89dc267041892c78ffff05282ac5860a71da8fa475e3eb1f28fcc7da3ef1fe8fdfffe049022802408e2e12018f6458e3e72008fc4812405205903481e41120997fc9762e505478a376d930b535082308f106442800ef04f0134fffc84e0af20a906c44e41d20b908485242b21690bc86e433218910486a087fff8b2c87243b21f912489a44b22f91448ae4472118ffc7b63b71c9914cd1247b17182dbc59ba4c905a5a82118878031e13e076827009648aa08d22c91145cffff23691748b646523191bc8e247532099a4cce66504f8bcfffe46b23991dc8f247d23f920c90260f3109a3c922649312980c9126272498c1c115e0cdc263f2ce93ec8b23b718a89cc3a212f046bfff1599262d31dc4f118ad492e49d303927c8d2495250929c93664b2515aa7ffe2b6ef5771c5ee4b725a92fc94a64525c995c98666f3369d04d2671d3b296dc5be0b0f1d6e9b2556a2a0d4649e14c824fd1dc89d4262dd98b34979e2ffff8a4498a48f263a2d51664d926d939cc0a8a92d998abc7ffff1826d8c5d24c1270932c99e4e531498ccc8e4fd442a244c1288145299349ba30905978cb751922b4d504a314f0263d27c8ed44e212d92c31c204b0279344c9e4e3fff93bd19288f2809ac4d6e6d14789abd2b3fff05a823b1aa5052a293fcc1662d2d898bcca266b34a99c519a8ab443a3b4dae5bb167830bc61bb4c965a9283919478632113f87742760993b9e031fff92aca0e4d53298ab4a068d946b948ccea67349da4e4e36934f20983490e329fff8314a1663132a944ccf294536994951de8cb453a20d26e6d92908b4c0a1dcada162eac653aa8913a6982498a38111e83e64c9fff9424b6a30f2a499dcd5a6b335e9a44d726d535a9becdf26f737a8bafffe51729b9534f527193b09cf4e3e48d36d9afcd3267b32d98dcc2695b37f96fc6160b8f1c6eab2516a0a0c4641e10c804fc1dc09d026114b8a3fffd19936396f4d866c13709c84d767253919d14f0a83d39fa0e7ffe30c8b3937c5ae4e928694a4b865c53809b7cd926973409974c726154a19d1cb8e29305e78d3759924b4e5052318f0463e27d0ed84e412efffc5e24b2ef6943c5da69d28899fd1fa8fb34f9a6cd4a8f348aa44d221e3d41d8c47ffe32b29593ecec67293c39d0d2ba93d293a3d519e8ad444a45cf5654717c8133be5b6ac71596a7a514a76130e936472a251086c9afffeddc8244a5e6dd3a49bf4f5a91f4af9ebcf668d14c1a4652c2969fff6ec412a5692a59da4dda7033ac9e34f6296f4a5a4852068df45da25d2fa8412dc8c4c18de44dde64d2d594248ce3c51918a043be13d04da551279fffc95a51d19895ac9da4eb29895dcaea5732b895bcada5c12eafffcb923192bc954ca72515278933495248523090f48323f51e88eb471297f3c4975c65a0d4f266f132796b4a164691e38c945061e109f827518afffc5fa32f18d8d0467e33d19d8ce466e3351998d5468a3511a78d37ffe34918b8bec5ba2b914a89c449a229102878437a1990ba854425a1094c0a0fcbb2353064790b775932b55508a334f126452808ef44f2135fffc0aa6e528c94b4a9e9271689a8d3f29673739b8d30a9ef4f6a7ad3d3fff421947c60605729d959ced672b3c7a61d2c693f48da3dd1a68af445a7c4e965dd1ab8333c8dbbec9b5aba84d19e78b323940c77e27b09bcecffff3b893d4aaa55b4db8bd4dd69b14c59db53569a94d3a6953469a1fffa1149f23012ab94ccede9f53889c9d3129654a0a4751f28d5458a23535a78b2ed8d64195e48de064e2d614288d03c61920a083c013e04e274f04e9d37ffe75316aa64ca6a7574eaa6bd3a29cf4e6a72d3929c74e2fffd08e0932bf8b64ee67934f99cbd37298d4b8a535252905470a2f51329d33dc977c6b60cef256f0b2756b2a154689e34c925051e089f4273fff94f4aba7351a1a77540272d399a90547ea3d51da8e546ea35519a8c7ffe34b2a19e44ba67b5382a82d3b69c34cfa5ed2ae933487a3ad18e8a3529a12cbc235d068794b795942b5d50ca354f2264d2848f1450213d81ec0f3fff03a81cc0e206f03681ac0d2067032818c0c205f02e816c0b20d305d825fffe053017802bfcdfc2fcf7debeadf32f877babd8dea2f3fa7dce0e58117f81dbbddb66c6f595a79d14675f30d935c72624f085cb5e541fff9584abe57b2d19564b3e59d2cd9664b2e5952c99644b1e58d2f19737ffe5832b194fca364f726992bc916467221907c7f63d71d98e3d3fe7b72d28c74131e10dc46402cf13f08b43b818b09d03a41300472a2ffff9c2463e70b4caa88cafa70f50ea86d432a1750aa84d422a0f506fffd0a63212c29ddd4867974fda75d36698f4b5a51d2468ff46da2dd126a1f3dd979c6be0d6f276f1b27d6b6a174699e3cc965071e189fc2774f3fffc1b67a12d3a8954d6751533a9954c6a6152fa9754b6a5952ba957ffe0c12e89e54f7aa49516a8253ca9c14cea5e52aa931486a3a518a8a153aa124bca36306e7953799944b5e50d2358f2464e2850f1850413eab8d5c3fff42a972d5b2ad7426ab4d5a2acf566ab2d592ac7562ab0d5825ebfff9efcf36a6d523a8ad40e9e34dfa66d2ee953497a42d1ce8c344fab7d09e5cf1a382fbc6dbaec935a7a82d18e78331f93ec76e273097d4eea4f5399df7ffea915479dd5516a89543aa15506a8153fa9f54f6a79fffab6cf8679f537a92d44ea034efa6ed32e9734a7a4ad20e8e345fa26d52677b2f78d9c1bde56de7651ad7d4368d73c9993ca163c714184ffffeda28b6cfd27e72b29f8cf327df3ee9f6cfb27d73ea9f4cfa27cf3e6fffd0b63272c56d1cf967a73c19d7ce767173799b3cd5668733198fcc36a9b3f797dc6de0e6f2f6f5b29d6c6a1f46d9e5cca650f1e58a1c28755fa94552ffff55baa655665a1557aab5556aa9553aa95546aa154faa77ffeadd2d4aa554e2a4d514a8153c29bd4cca5d52a292d484a39518289d55c9f14be236907079637a1948b6050e2360f286502860f20508140a04fffe365406a02cb0e8073f0a00d0027ff3fe9fecff27f73fa9fccfe3fff4288c94b127e53e09e74ef27553989c34dd26c535099f4cb2635308aad50125ed1b5838bcb5bd2ca55b0a8751b279532894347922850a0d60eabd581ac055feafd57dfffd5eeaf5579abc55deaed575aba55ceae5fffab55562a8d534a9154429fd4eca6d532296d4a4a4952028dd45ca2555f28052f48d841b1e50de46502d714308d43c81930a103c414004f28372d6fffd06282f416a0ad052827412a08d04281f40ea06d03281740a97cd0affff4079facf8e7a33bf9d6ce6e7133779b2cd4e68332f98ecc2eabb41996ac64609af096e2b20567a9f945a9dc4c5a4e91d2898423b43ffffd0f687943ba1d50e6871437a1b50d6869433a1950c686142fa177ffe85941aa044fda7c93d29e04eba73938a9bc4d9a6a93429984c7a619582a1f4bea36d07279737a994cb6250f2368f2c6522870f2850c142
open Friedland.Binary.PivotSteps
def mask := geometric 5508 5724
def z0 : State := (groupRows 5508 53 (row 17 18 18 P) 108 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 5508 mask 59 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 5508 mask 59 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 5508 mask 60 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 5508 mask 60 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 5508 mask 60 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 5508 mask 60 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 5508 mask 61 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 5508 mask 61 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 5508 mask 62 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 5508 mask 62 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 5508 mask 62 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 5508 mask 62 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 5508 mask 63 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 5508 mask 63 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 5508 mask 64 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 5508 mask 64 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 5508 mask 65 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 5508 mask 65 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 5508 mask 66 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 5508 mask 66 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 5508 mask 66 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 5508 mask 66 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 5508 mask 67 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 5508 mask 67 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 5508 mask 68 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 5508 mask 68 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 5508 mask 69 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 5508 mask 69 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 5508 mask 70 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 5508 mask 70 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 5508 mask 71 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 5508 mask 71 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 5508 mask 72 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 5508 mask 72 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 5508 mask 73 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 5508 mask 73 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 5508 mask 75 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 5508 mask 75 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 5508 mask 76 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 5508 mask 76 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 5508 mask 77 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 5508 mask 77 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 5508 mask 79 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 5508 mask 79 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 5508 mask 80 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 5508 mask 80 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 5508 mask 82 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 5508 mask 82 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 5508 mask 83 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 5508 mask 83 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 5508 mask 85 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 5508 mask 85 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 5508 mask 87 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 5508 mask 87 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 5508 mask 89 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 5508 mask 89 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 5508 mask 91 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 5508 mask 91 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 5508 mask 93 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 5508 mask 93 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 5508 mask 96 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 5508 mask 96 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 5508 mask 98 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 5508 mask 98 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 5508 mask 101 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 5508 mask 101 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 5508 mask 104 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 5508 mask 104 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 5508 mask 108 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 5508 mask 108 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 5508 mask 112 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 5508 mask 112 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 5508 mask 116 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 5508 mask 116 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 5508 mask 121 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 5508 mask 121 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 5508 mask 126 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 5508 mask 126 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 5508 mask 133 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 5508 mask 133 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 5508 mask 140 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 5508 mask 140 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 5508 mask 148 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 5508 mask 148 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 5508 mask 159 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 5508 mask 159 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 5508 mask 171 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 5508 mask 171 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 5508 mask 188 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 5508 mask 188 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 5508 mask 209 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 5508 mask 209 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 5508 mask 240 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 5508 mask 240 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 5508 mask 289 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 5508 mask 289 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 5508 mask 384 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 5508 mask 384 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 5508 mask 504 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 5508 mask 504 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 5508 mask 1 z50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 17 18 18 108 P 5723 ops=true :=
  PivotSteps.verify_of_pass 17 18 18 108 P 5723 ops (by decide) (by decide)
    (PivotSteps.append 5508 mask 59 5664 z0 z1 step0 (PivotSteps.append 5508 mask 60 5604 z1 z2 step1 (PivotSteps.append 5508 mask 60 5544 z2 z3 step2 (PivotSteps.append 5508 mask 61 5483 z3 z4 step3 (PivotSteps.append 5508 mask 62 5421 z4 z5 step4 (PivotSteps.append 5508 mask 62 5359 z5 z6 step5 (PivotSteps.append 5508 mask 63 5296 z6 z7 step6 (PivotSteps.append 5508 mask 64 5232 z7 z8 step7 (PivotSteps.append 5508 mask 65 5167 z8 z9 step8 (PivotSteps.append 5508 mask 66 5101 z9 z10 step9 (PivotSteps.append 5508 mask 66 5035 z10 z11 step10 (PivotSteps.append 5508 mask 67 4968 z11 z12 step11 (PivotSteps.append 5508 mask 68 4900 z12 z13 step12 (PivotSteps.append 5508 mask 69 4831 z13 z14 step13 (PivotSteps.append 5508 mask 70 4761 z14 z15 step14 (PivotSteps.append 5508 mask 71 4690 z15 z16 step15 (PivotSteps.append 5508 mask 72 4618 z16 z17 step16 (PivotSteps.append 5508 mask 73 4545 z17 z18 step17 (PivotSteps.append 5508 mask 75 4470 z18 z19 step18 (PivotSteps.append 5508 mask 76 4394 z19 z20 step19 (PivotSteps.append 5508 mask 77 4317 z20 z21 step20 (PivotSteps.append 5508 mask 79 4238 z21 z22 step21 (PivotSteps.append 5508 mask 80 4158 z22 z23 step22 (PivotSteps.append 5508 mask 82 4076 z23 z24 step23 (PivotSteps.append 5508 mask 83 3993 z24 z25 step24 (PivotSteps.append 5508 mask 85 3908 z25 z26 step25 (PivotSteps.append 5508 mask 87 3821 z26 z27 step26 (PivotSteps.append 5508 mask 89 3732 z27 z28 step27 (PivotSteps.append 5508 mask 91 3641 z28 z29 step28 (PivotSteps.append 5508 mask 93 3548 z29 z30 step29 (PivotSteps.append 5508 mask 96 3452 z30 z31 step30 (PivotSteps.append 5508 mask 98 3354 z31 z32 step31 (PivotSteps.append 5508 mask 101 3253 z32 z33 step32 (PivotSteps.append 5508 mask 104 3149 z33 z34 step33 (PivotSteps.append 5508 mask 108 3041 z34 z35 step34 (PivotSteps.append 5508 mask 112 2929 z35 z36 step35 (PivotSteps.append 5508 mask 116 2813 z36 z37 step36 (PivotSteps.append 5508 mask 121 2692 z37 z38 step37 (PivotSteps.append 5508 mask 126 2566 z38 z39 step38 (PivotSteps.append 5508 mask 133 2433 z39 z40 step39 (PivotSteps.append 5508 mask 140 2293 z40 z41 step40 (PivotSteps.append 5508 mask 148 2145 z41 z42 step41 (PivotSteps.append 5508 mask 159 1986 z42 z43 step42 (PivotSteps.append 5508 mask 171 1815 z43 z44 step43 (PivotSteps.append 5508 mask 188 1627 z44 z45 step44 (PivotSteps.append 5508 mask 209 1418 z45 z46 step45 (PivotSteps.append 5508 mask 240 1178 z46 z47 step46 (PivotSteps.append 5508 mask 289 889 z47 z48 step47 (PivotSteps.append 5508 mask 384 505 z48 z49 step48 (PivotSteps.append 5508 mask 504 1 z49 z50 step49 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex5508

namespace Friedland.Binary.Ex4046
def P : Array Point := #[(2202,74607,111075),(13145,100110,8272),(4180,15456,64938),(12468,58916,61899),(10676,49757,103380),(3440,12303,63945),(465,117089,109546),(6387,56724,79619),(12490,100553,277),(11401,58378,34909),(11822,105097,29985),(9686,123899,13400),(14769,41607,4010),(366,3336,85138),(8871,1207,123097),(14439,49966,89979),(3549,127015,55328),(11893,3807,69158),(3633,100100,57395),(15388,64988,72465),(3819,45312,30261),(11090,28677,99739),(7531,124813,37983),(15180,2817,54550),(13723,120098,72936),(15110,84187,13108),(3046,82491,130095),(11857,112715,38849),(1981,97406,43608),(14674,94567,127567),(11653,65641,122742),(15847,55327,66548),(13600,119300,87859),(3111,39764,37246),(9627,127593,115669),(8182,110913,123328),(8279,51558,77202),(13981,4526,62945),(3978,97483,104518),(6624,54305,87130),(2835,48120,71933),(14463,92149,101691),(11051,96760,49114),(1417,57536,87001),(8331,14147,102033),(2683,68281,110095),(6444,48566,64186),(12006,3877,61515),(713,40440,92194),(13899,128869,80585),(9719,75783,51590),(10604,22329,22098),(8229,29746,128723),(202,100995,26152),(8842,120598,112760),(8984,30432,53013),(8418,45066,124842),(13885,75733,46305),(7523,119244,35295),(10801,71827,79816),(15682,95604,749),(6287,102716,112323),(13443,125128,116154),(15376,97060,67175),(13257,16941,67985),(12737,73579,26934),(6982,124482,7357),(7883,114034,47807),(9339,72667,26194),(15418,66155,54186),(7946,106608,46766),(6790,45362,208),(8823,70794,81723),(12886,80276,43403),(7507,78625,3667),(13183,30095,83280),(2904,72189,76607),(2962,112855,12007),(13082,72225,104478),(13948,107013,122022),(4183,4255,110330),(15460,88227,9235),(1364,113781,2188),(7422,1909,98848),(12380,36858,32711),(4402,14351,104503),(10237,24198,45145),(4757,9112,21951)]
def ops : ℕ := 0x30008010000005001002000c007005002c01200c0088038020012fff803401e01300a005403001700b006803201c00d807804001f00e8088042023012009404e02a014009805202c015fffc05c02d01880cc05e03001b00d406403801a00e806e03c01e80e4077fff02200f808e041022810807e0430260100090046024812809604e027814c09a05002881500aa05702901580b005bfff81680b805902e81800be05e03081880cc06503181900d006c03381c00d206afff81ac0da06f03701c40e407503b01e80e607803b81d00f807b03c81f80fa07f0400204106082042021410c0890438223ffe090046822c11c08f046022812209204b025012609504b8267ffe09a04c026c1380a0051027413c09f052028c1420a705302b41500a505482a815c0ac05782ac1600b205982dc1620b5fff82d01720b605d82f017c0c005e830417e0c2061831c1880c6066033418a0ce0678340243fff06b04882460d1093049425012a093849025812909704c425612f09684c026613209b04d42680b809b84e827213809dfffc28013f09e04f427c1420a2050428a1430a3fffc28c1490a6852029414b0a7053c2981530a885482aa1540a805582ae1580ac85682b615c0af05742c01610b1057c2d00d20b185942cffff0b205982d216e0b605ac2d416d0b785c02e217b0b9fffc2ee1720bc85d42e81780bb05f02fe17d0c085f82f41800c106103061870c2862c3181890c886183141880c6863831e0d3fff86403241930ca865832e1940cc066433619a0cf867434419e0ce068034a1a40d0fffc3461a70d406a434c1ab0d506b035a1af0d806c835c1b10da06d43661b70db06e83701b90dd86f037c0d8fff86fc3801bd0e087083861c40e3072838e1c50e487203981cb0e6fffc39c1cf0e907583a01d10e987503aa1d80eb87643b41dc0ee87883be1e30ef07803c21e40f307943ce1ed0f807a03dc0d7fff87c43de1f70fa07e43e41f3121090c4882450fc091848e2481257ffc49c251124892c49e250129094c49825512689504ac25812b89644be25a12d89804c225c12e89784c4263132899c3ec0d513309904d1fff13509a44d626c13889b44dc26f13989c04e827713afffc4ec27213c09e84f827d13f8a004fc28213c89ec5022831420a1450e2861448a2051428b1468a3051c2901498a543f60dafff8a5051e2911490a6052e29614c8a6853829f14e8a8453629e1517ffc54a2a81500a8c5482a61538aa45542ab1560ab855e2b01598ac855a2b515a0ac456c2b715c0aec5782b91600af43ea0d4fff8af85742c21608afc5862c51630b205882c91638b305942cb1688b3c59bfff1670b485a02d316a8b585a82d916d0b6c5ae2dd16c0b785c02df16e0b845c62e41740b885cc2e71748bb03fa0dc1728bac5d42ed177fffc5e02f217a0bc45e62ee17a8bd85f22f817d7ffc5f62fd17b8bf85fe3011820c086003061818c1460e3091870c206223121878c4062631418a8c5c63031618d0c703fe0de1b2fffc6403191b18da06ce31e1b48d986c836c1b50dbc6da3711b97ffc6d63701ba0db86e63751bc0ddc6f237b1bd0dfc6fa37e1bb0e006f83811c10e107063851c30e2470e38c1c40c7c3fc0ddfff8e2871c38b1c68e4872038f1cb8e4472c3931cc0e647283951cd7ffc73e39b1ce0e787443a31d00e847483a71d30ea473a3aa1d28ebc7583ad1d40eac7623ae1da0ec87663b01db0c6c3f40d91da8edc7723b81de0ee87763be1defffc7943c01e08efc7843c41e30f0fffe3c71e48f147903cb1e60f3479c3d01e98f3c7a83d61ea8f607a23d91e90f6c7be3da1eb8f747b83de1f08c884020e01f1fffc7c83e21f30f807d03e71f28fa87d23ef1f58fb07e03ee1f8fffc7da3f31fa0fc87ea3f71fb0fe07f43fb1fc8ff07fe3fd1ff1000802402201901880840820390248144052060c844000df206fffc81640f208104481c412209905482841720b106483641820d7ffc83c41c20f9088848421210108c850426212909c85e42a21490c886c43521810cc86243421c90dc87443821d8c8c4040e122010f3ffe43f21e921090a486244921c91048a246122c91c48d2487ffc92248f249124c92a49824a125c92c49924d127093649d24f128094249f25192889484a525312a095a4b12208c904060e2253fffc9544a925712bc9584b225592c09664b525a12d896e4b825cfffc9744bb25e92f09824be26013089864bf262931898e4c426493209944cc266932c99c4cf26813489a24d32228c9840a0e426a93649b04d7fff93589a84db26e13749be4de27013689c44e12737ffc9d04e427193b89ca4eb27393a89d84e927813b49e24f227793cc9e84f527b93d89f04fb27c93e89f84fe2220c944080e327e93ffffe504280940ca0a5062801434a0e5082851424a0450b2867ffca1e51028a1444a1c51328b1454a3251228c145ca3651a28e1478a3e520290948ca4852228e949ca4a5262210ca84120e8fff94a0a5452b29614a4a5e53129a14b4a6052e29994c8a6c53529c94e0a79fff29b94e8a7a53f29d9504a805422a19514a8c5472a41510a9254a2a59544aa45532a8155caa85552238c9c40c0e5fff9568ab25562219560aba55b2ae1578acc5612b1158cad05602b3fffc88c5652d29698ac85a82d496a8b4e5ad2d816b0b565af2d716c4b6c5b32da16d4b645b82dc96dcb7656a2248ca040e0e6fff96f0b745c02de96fcb7c5c42e09708b8c5c32e29720b8e5c92e5fffcb945cc2e71734b9e5d22e8174cba25d52eb1750bae5db2ec1764bb45dc2ee977cbbc5e52f01784bc456e2268cb04160eafff9790bcc5e32f4179cbd25ed2f597a8bd85f02f717c4be45f32f7fffcbe85f52fb17dcbf05f92fd97f0bfe5fa30017f4c0260230197f8c0c6073021824c166053061820c1456c2258cac4140e93089834c1c612308184cc1ffff30a1854c2c61c30c185cc3261b30d7ffcc3a61e311187cc426243129880c506293119898c5662a31398b0c5a62f31718c0c6463431898e0c665692290cc44200effff98d4c6c63931d98f8c7463d31f98dcc786403219908c8c64a320fffcc8e6443229920c9264c3259938ca2653329193cca864d32c9940cb065532b9958cb665c32f1968cc057622a8cd04260f2331fffccc26622241990cca66733519a4cd066c33599c4ce467433afffccec67322619dccf067933d19fccf668133e1a0cd8e67d3411a10d0c68533f1a1cd166c63669a3cd1056d22b0cd44280f3364fffcd946cc3691b2cda06ce3641b44daa6d33679b60da86d636cfffcdae6dc36d1b6cdba6de3701b7cdc26e23719b90dce6e53731ba0dd46e93759bb8dd86ef3769bc0d1a5722288cc041e0eefff9bc4de66f237a1bd4dee6f637d1bf0df06f937e9bf8dfe6fb3809c03ffe7033821c1ce0a7023849c20e0c70c3851c38e1670d3881c3ce227123899c54e2871638c1c6cd1456f2270cb44180eb38bfffce3271a38e9c70e4271e3901c8ce3e7223931c94e487273949cb4e51fff3981ca8e5672e3979cb0e6273539a1cd8e6473339b9ce0e7273b39d1cf4e7873e39f9d00d1257522a0ccc4240f1fff9d08d207433a09d10e8a7463a51d1ce9274b3a41d30e9c74f3a97ffce9a7503a99d44eb065d3ab1d54eae75a3aa1d64eba7603ad9d84ebc75c3b11d7cec67643b39da0d265742298cc84220f03b29d9bffe76a3b61da4eec76b3b69dbcee476e3b89dd0eea7703b9fffceee7793bc1df0ef477d3bd9df8f1077f3c11e04f087833c29e1cf187863c49e28f2a7923cc1e58d2a57722b8cd842a0f4fff9e4cf287973cc9e68f3679c3d31e78f4079d3d19e90f4a7a93d41ea8f4ffff3d59f9cfd27b03d71fa0fd47ec3f59fbcfda7ee3f81fc4fe47f43f99fd8ff07fd3fa9ed0d2857322c0cdc42c0f53fb9fefffe7f93fd1ffcff87fe400a009000804401a01900e808402a025015fff405a03101e812408203501c813408a05102e81540b206503081c40f206903e8204109eb0d2c57922d8ce84320f83db7ffd04868e40ea06d044827411a099050825414a0a905882b4177ffcd2e8314169ed506082f419a0c906a83b41a20d907083741ea0e907284141e210907c84041f9edcd3057a22c8ce042e0f6fff9a6508869a422a11909a843423a12d090849425213109c84f4287ffcd3a851429a1550a485442ba1690b085642f216d0be85d42ca1850c085c43121950cc8634339ee0d3857822d0ce44300f7fffa1a10c886a43621ad0de869438a1b50dc87043921cd0e887843aa1dbffe87c43ba1e50f487d43da201102884441220d10e886444222510a88a445a23511888e4489ee8d5057b2330d1444810343ffffd12888f448224912689644aa26112e89944d22711368a2454229d13c8ab44ea293ffe8a545321f91548a3454a2b11668b4456a2d516c8b745ca2e11748bb4571e34cda54c2158c283d20c845f7ffd1788bd45fa31918a8c0460a3111868c746423251968ca4662423ffe8cf466a3591a08d746ea43921290c486a42921e91148a244121691248aa44d23291b46a9ee4d3658022f8cf843a0fcfffa45923491c48f247524891f490a481246922492a49925a927497fffd25492b49724b126293049a24cd26e93249aa4ed26c93849ea50527c93c49fa50128494446d9ef0d4057f22f0cf44380fbfffa34928694c4a2a53528c9484a3a5392929504a9253d2a69564aa25611b0951fffa5652aa95a4aba5812ba95f4b125792c29644b1a5992ce9684b4a5c12ca96e46a1eccd245712280cbc41c0edfffa5a92e29724b5a5bd2ec9744b9a5dd2ea9794bc25e92f697c4c025ffffe9834c0a6113049854c4a61d30c98a4c5a63131098d4c8264d3249914caa65932899746c9eecd3e57c22e8cf04360fa3defffd33299a4cf26613389a14d2268d3449a54d3269d3509ac4d6fffd3527c14d526cd3569b24d726d136c9b54dca6f1370dae4ea27693aa9d74ec27653ee9dd46d1f0cd445812300cfc43c0fdfff95f93aca2a514a66d45aa2b517a8b1460a2e51928cd462a3451afffcb0e99d51ba76d470a3651ca8f1474a3d520a8ed484a3e51fa901494a43522a91148c9de4709f14d485832310d044400fffffa37d48ea495242935496a4e527a945498a5252ca9414a6a5652a237bffea5552d29814bca5b52ba97d4b0a5d530a9714c6a6253329914cea6a53429b14d29e54701ef8d3c57d22e0cec4340f9fffa995376a6e537a9c14d6a71536a9cd4eaa7253c29d94e8a7753f29e7ffea7b53ea9e937ca8053fa9f1502a835412a1d50aa865422a21514a89546aa315289e64731f24d525882338d1844a104fffa78536ea8b5472a3d520a91549aa59530a9254caa55534a9754dfffd3749e754e2a7553ca9f5512a85540aa55522a99546aa7554aaa1556aaa5562ad55629f64711f00d4a5842318d084421005577ffd55eaad5592ac1566ab655a2ae956eab855daaf1572ac555eaafd582ac255f7ffd586ac75602b11592acb5632b29590acc566ab4559cad0567ab495a69dc4611e84d0055f21f0c743f80dbfffab555a8ad656dab655aead856d2b755b8ae05732ba15c2ade56fab93ffeae5573abd55d2ae257babad5ecaf857cabe95f6b0057e2bf55fcb4a57fad2d6129e94779f38d5a58c2358d28452108fffac05604b4d5a62d4569cb505a7ad496a8b535abad596b6b555ac7ffd6bcb045aead696b8b5f5b12d816c8b615b1ad956ccd905b3adb56d0d8c5b5ada560c9f84719efcd425852320d0c444101fffadb16de79f5b72dc56e0b745b9adc96ecd8d5baade56eedaf5bc7ffd6f4b7c5c09e896fab7f5bf2e01704b845c32e0d70eb855c42e35712b8a5c5ae3d6149e846e1f08d4c59823b8d5846a1145c8fffd3f4a0b581ae3960eb905c92e51726b995cbae6972ab9b5cb26f7ffeb0b4f52c15738b985cf2e7d740ba25d1ae9174ebab5d32e95750dc05d0aea96109fc4721f1cd5858b2350d24450107fffaeb113eba95d82eb5762bb25daaecd76cbb45dbaee1772bba5df7ffd776bbc5deaf017848a05e0af1178abc75e32f21792bca5e1af31796df25e6af396229df4741f18d6a5942398d48462110fffaf4d7b2bcf4f5af457a4bd45eaaf617b4bd65ebaf7d7b6be05eeaf73ffebe44f62f797c6be65f3af957d2be85f52fad7dabee5f62fc1b1ed8e5faafd161a9f94761f2cd545892340d1c44c105fffa7b563ab0e58f2fe17ecbaf5fcafdd7f8c176e1b1adb3ed916d87ffd3dcb175862fe95d4bfd6383675b3cda0602b1b5ba2db16f136fdb82df363e2fed630a0947c1f28d6c59523a0d4c464111fffa781632b13605a3ad7fcc6e603b0018dec6c63936498eae046d0fffd1ce9fb58b30595dcc0660cb1cd8e2da563b31f9902db36d1364db6add463eb025634a0847c9f5cd6e59623a8d504661125f17ffd810bf15f7affd830c1a606b031838c0a60eb081836c39610fffd850c2960f3091824c035f92f857a0bbf5d72e75718b7b5b52d65b64df6658b0ad652a074771f3cd5c58d2360d2c45410935cfffcf5ec80587b00991ac1f641320d846da36da3749bc6e266f0fffd636c3a3d8b23ccccc2a64f328195edc4659374db8adb86d23651b2add066130e16409ff47b9f60d7459923c0d5c46c115fffb08963ec2561e31fd90cc2764230b591cc876483245966cb06607ffd858b1c617b0f5924cb65f9b251926c9565bb2d193ec96642b1d1b6cdd565c30f9654a0c4781f68d7859b23d0d6447011759d9f59865fff651ace596acc1650b289b4ccc36cb3709972ebf6e37ffd658b21618325cf16ca465d3319988df4663b321994dba6d4b661b6edf766930fd67ca0d47e1f74d7e59e23e8d7047611afffb169930c3b6e4b355992cd16203389b90da76ec37919a6e156f2fffd894c42662b35181ece5673371dc0adf86eb3859b96de7713babdc6ee3866cb16d6749e247d1f64d7059723b0d54468113576fffd81cce76ecabbd9c6d976743665bccdfc701b819da0ee1756b29d65ab22625b3d7ffece46f5b81dc30e3a714b921cf6ed37603ac5dc4e4b68330415e09bf4579e40cde54e2168c303d60ca62e7ffd9acdaa6f6b6a1bb4df56fcb7a1c12dfb72e3821cb4e59705fffd892db9679b729bd4d266edb7b1c14dfe6f4b75db98dbb6d5b669c18e1767531796789f347d9f6cd7659a23c8d6046e116fffb11188ccd8591b6f1996c416ee37e9bfae0e783383dcf8f0375f317564bfff627b3d9822cf767c37b9c20dff706b779b9aec27623ab9da2e25682311564e9fd4729f10d465822308d0043e0fe61323abffeb3059433719aecda66db3a59d8cf467cb4e9a72cfa67f23f7ffeb3d58a31819d6d05683b3f59e0cdf66732f5950c9b64531e5d9ee00685b131656a0a4749f20d4e5862328d10446102fffb3f1866d176eeb10dc22e1a67db851d66e1b77038addaaef2778b2b3ffec476173455a4ee1971db8a9cfce2878139fddcaed4761bac9deae5d69bb14165ea0e4769f30d5658a2348d2044e1066247ffda02b2459fb2a5a10ced6533295abed5e68c3571ab6d296acfffd89ab2658934e1a50d16684b3fd9dccdd66632ed954c9964431dddc8ea06ad317d680a004801f7cd7c59d23e0d6c474119fffabccf1cd2a60a391da58e49716b931dccef678bb929de6ef77841f71664d3b62739f7ffed1971cb879d3ee5b782bbd1dc6ed2760bac1e08e4d695b04d5e49af4581e3ccdc54d2160c2c3d40c9628fffda248fe690b43da1cd1a68634f9a14d1b697b5b5a78d3d6a0fffd8a6d5d468b4fda66d1d686b4019decde666b2f1956c9a644b1e1e30ea16b731856869f04809f80d885a32410d8448011ffffb509c58d627102805c62e586b0b97de26f3a79cbce1e2af3679ab583ffea026a039e9a64def71b3889d38f1a783bbe1dceed6762bad1e76e626b53155668a114791f44d6058f2370d3445810bfffb471a3cc01710b87da3ee1d70e3cade28f297943c59e4cf257923191acad6f6a1ba11ca1fff717bcfdd4cf1d784bbeddd4ed97643adde5ce40691b0115c69c04509e00cbe53e20e8bf03b60bafffa2c53a29d04e7a73939a9cc4e5a7293929c84e3a71938a9c44e1a419420a054f8a78fffe9c14d8267d31c97d4b6256d294939494245de4ee52696b0555e89d24591e44ce054f2170c343d80cb740358dd10d227327ffde18e816973cddebaf5c7adbd69eb2f587abb483ffed647173985a62e9d71fbcf9e54f1c785bbe9dd2ed8763bad9ec0e836b5b149662a0f4789f40d5e58e2368d3045610a6883515acffff7433a15f4af2d7413cf1f42fa07cfbe79f3af9c7cdfffda22d666a23a1dca6f637213d05e60f1f7873bf5dd8edb7653ae5f44e9e6b631956849f24811f84d8059f23f0d7447811b631ad13ffee327c2ba89ec2f82727bd79e32f7e7bebdf1ef6f7a7bcfffd65cfa662a3979c9cf6271e3d01e5ef1e786bbf1dd6eda764bae1efeea36b831a168ea044829f90d865a22408d8047e11e61a7ffdc60e3d7a93d45ea0f4f71f3d35e98f4b7a53d25e90f477a33a9fffefa961abe01ca8f65719bd0de64f217883bfdddcedd7663aedea8e436b8b159666a124799f48d625902378d3845a10c72a9f95eecaf17ba3dcdee4f71fffbdbdedcf6d7b63daded4f697b47ffcf9afa37303e055d8f5f7a73cf5e58f1b7853be5dd0ed77633ad5ee0ea46b931896829fe47f9f78d7a59c23d8d68472118fffb5d1c88e6574bb905d2ae94749ba49d22e90747ba39d1ae8c745baabffee8a69a3999caee4671ab891c26e026f8b781b9edbe6d6b671f0ee996bc315d66ca1547a1f4cd645912380d3c45c10dfffa89d44ca03509a88d444a21510287d43ca1d50e286d434a1950c7ffd428a064faa7913a69c24d8a68131e97e4b6a57129693a494a461f4eea86bb319968aa244819f88d825a023f8d7847a11c61bfffdaacd556aa354da60d516a8353da9cd4d6a6352da94d496a431a5aead68fffb519a6ad24689b4099e2ce0667b2f995ac9c645b1e9f06e516a930c56209ef4671eb4d1856b2250ca44100e7fffb98df30e987cb3e11f28f937c93e45f20f8f7c73e35f18f8b7c53a97ffefa47343e25ef0f677ab3d15e68f237893c05de0edf7673af5f34e9b6b9b165670a1747b1f54d685932390d4446010f7d5fffdf74b357dc3eddf6cfb57da3ecdf64fb17d83ebdf5cfad7d62d23ffefaa7cabe21eeef667aabd11e66f22788bc01ddeede766baf1f76e966bcb16166ea1647a9f50d665922388d4045e10e73cfffdceee7673ab9d1ce6e72738b9c1cdee6e736b9b1cd6e6a734baadd34e89fffb99dcace4571a388dc24e016f8377db9cdbd6d6366df32e786abb0d962a9f44699ec8d225702278cb841a0ec7de3f31f97fff7e4bf21f8efc67e2bf11f86fc27e0bf01f7efbe7defffdf72fa87cbbe19eeaf647a9bd09e62f20787bbf9ddaedc765bae9f94ea96bbb19d68ca254821f8cd845a12400d7c47c11dfffb629b12d886c3b619b0ad846c1b609b02d806bfb5f9afad7c6bdfffdaf4d696ac351da6cd2568a340d9e4ce166832fd95cc9d64631edf9aeac6c5b1a9692a284839f98d8a5a42418d88482120
open Friedland.Binary.PivotSteps
def mask := geometric 4046 4224
def z0 : State := (groupRows 4046 48 (row 14 17 17 P) 88 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 4046 mask 111 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 4046 mask 111 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 4046 mask 114 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 4046 mask 114 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 4046 mask 117 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 4046 mask 117 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 4046 mask 120 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 4046 mask 120 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 4046 mask 124 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 4046 mask 124 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 4046 mask 129 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 4046 mask 129 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 4046 mask 133 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 4046 mask 133 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 4046 mask 139 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 4046 mask 139 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 4046 mask 145 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 4046 mask 145 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 4046 mask 151 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 4046 mask 151 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 4046 mask 159 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 4046 mask 159 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 4046 mask 168 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 4046 mask 168 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 4046 mask 179 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 4046 mask 179 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 4046 mask 192 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 4046 mask 192 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 4046 mask 209 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 4046 mask 209 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 4046 mask 231 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 4046 mask 231 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 4046 mask 260 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 4046 mask 260 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 4046 mask 304 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 4046 mask 304 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 4046 mask 379 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 4046 mask 379 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 4046 mask 547 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 4046 mask 547 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 4046 mask 309 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 4046 mask 309 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 4046 mask 1 z21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 17 17 88 P 4221 ops=true :=
  PivotSteps.verify_of_pass 14 17 17 88 P 4221 ops (by decide) (by decide)
    (PivotSteps.append 4046 mask 111 4110 z0 z1 step0 (PivotSteps.append 4046 mask 114 3996 z1 z2 step1 (PivotSteps.append 4046 mask 117 3879 z2 z3 step2 (PivotSteps.append 4046 mask 120 3759 z3 z4 step3 (PivotSteps.append 4046 mask 124 3635 z4 z5 step4 (PivotSteps.append 4046 mask 129 3506 z5 z6 step5 (PivotSteps.append 4046 mask 133 3373 z6 z7 step6 (PivotSteps.append 4046 mask 139 3234 z7 z8 step7 (PivotSteps.append 4046 mask 145 3089 z8 z9 step8 (PivotSteps.append 4046 mask 151 2938 z9 z10 step9 (PivotSteps.append 4046 mask 159 2779 z10 z11 step10 (PivotSteps.append 4046 mask 168 2611 z11 z12 step11 (PivotSteps.append 4046 mask 179 2432 z12 z13 step12 (PivotSteps.append 4046 mask 192 2240 z13 z14 step13 (PivotSteps.append 4046 mask 209 2031 z14 z15 step14 (PivotSteps.append 4046 mask 231 1800 z15 z16 step15 (PivotSteps.append 4046 mask 260 1540 z16 z17 step16 (PivotSteps.append 4046 mask 304 1236 z17 z18 step17 (PivotSteps.append 4046 mask 379 857 z18 z19 step18 (PivotSteps.append 4046 mask 547 310 z19 z20 step19 (PivotSteps.append 4046 mask 309 1 z20 z21 step20 lastStep)))))))))))))))))))))
end Friedland.Binary.Ex4046

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness5508 : BoundedSquare 17 18 :=
  LiftTwo.bounded 17 18 Ex5508.P 5723 Ex5508.ops (by decide) (by decide) Ex5508.check

theorem witness4046 : BoundedSquare 14 17 :=
  LiftTwo.bounded 14 17 Ex4046.P 4221 Ex4046.ops (by decide) (by decide) Ex4046.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H2_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness5508
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness4046
