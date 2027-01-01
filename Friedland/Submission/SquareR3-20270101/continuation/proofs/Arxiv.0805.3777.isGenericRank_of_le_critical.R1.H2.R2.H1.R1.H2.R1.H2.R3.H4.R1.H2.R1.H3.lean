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
namespace Friedland.Binary.Ex4536
def P : Array Point := #[(13836,100990,198694),(14586,110251,10613),(4243,253091,134028),(7962,106152,240710),(12842,217541,79512),(15857,124938,93861),(9559,233744,238057),(3579,132301,36510),(4618,36634,198130),(1554,162102,209559),(4105,258805,238485),(8726,257632,184857),(13275,157786,236498),(2408,81304,25891),(11958,19332,235626),(13935,179303,86560),(7736,146752,26399),(5797,113816,82890),(10009,167884,239341),(3351,253391,144841),(7816,116050,226836),(8542,68287,16327),(13190,240771,143839),(15008,3681,24451),(11792,220225,104550),(11637,216229,205796),(10948,163910,300),(10026,129389,217072),(14215,87330,63940),(11965,85251,184456),(14262,16511,50088),(15025,148770,58119),(3910,210593,253635),(2335,210549,142342),(7340,23912,21089),(16273,83901,229399),(8323,261613,244537),(8017,28589,79023),(9032,76308,185221),(2045,143509,87229),(13345,241763,141633),(3330,252665,209566),(9883,143454,154041),(4713,116652,24021),(9770,209174,100900),(5195,150904,63467),(4757,48201,49648),(13459,48951,8644),(10040,257242,172140),(4261,124920,18111),(1472,177924,198602),(2134,229841,39204),(15129,10130,220846),(1315,235451,183324),(15124,217412,141716),(11199,102576,219642),(11556,137514,72256),(8550,212764,61736),(13918,56414,234630),(11133,154613,216338),(15561,109950,151964),(4510,118113,129147),(10818,168086,261164),(11473,240371,257547),(12998,93682,21594),(5314,160638,30239),(7970,153899,165190),(5494,221533,49907),(3982,4250,191756),(4441,30707,184899),(3613,97534,208296),(2794,87173,111708),(13368,16304,26374),(12831,38367,224218),(11431,57351,11858),(13388,150436,166254),(14910,245504,140037),(9866,178413,19398),(438,32623,166462),(3089,158948,217603),(9437,31378,102554),(1500,97030,218588),(16065,30421,9540),(9921,5672,51011),(15746,254462,48490),(11766,32479,125629),(3451,190620,209911),(1001,245621,178087),(374,142669,111574),(10168,26608,219127),(4259,18352,57890),(1180,169588,78922),(5740,114313,47270),(1001,132026,122456),(646,156365,26456)]
def ops : ℕ := 0x2005001000000c004001801c010009006003401400b0078038020011009804802801500b005c03001dffffffc03e01a00c807803601c0100084046022012009804e02801280a7ffffff01500ac05802e01680bc06203001900d006603601c00e806a03b02180dc07203f01e00f407c0420208110090040022811808e04cfff812409404b02701400a4053026813c0a205602a015c0aa05a02c7ffc0b605903081700ba05e02f81880ca06603401800c606903201ac0d406703601b40dc06f03801c40e407403981d80ea07903c7ffc0ee07a03e01ec0fa07e03f8200104083042021810a088044821fffe08b045020411808e0478234120091049024c12e09604d025013609504e826013c099050027013e0a2050829014e0a5053028c1500aafff82a415a0ab05602c015e0b205702cc1620b405b02dc1720b805a82e8179fff05e82ec17e0c205f03001820c4061831c18a0c606503201920cb06603341a40ce067836c1a00d106983541b00d6fff83641ae0e007103681be0de06e03741c20e507183901cc0e8076051028c1450757ffc1d61490a6851c29014a0a7052c2a014c0a785482a21540a985742aa15a0ab85782ac1580ad857c2b21610ae03b42c1fff0b105902cc1670b185942d416f0b405ac2d216e0b605b42e0172fff85c42ec1750b985e82e81790bd85dc30017d0bc05f82f817f0c086083061850c2062030e1860c4862831818b0c6863832a0effff864032218f0c9064c3281960cc065c33219a0cf067c34219d0cd868fffe1a20ce069034c1a00d406943541a90d5869c35c1ad0d786b03601b40d906cc3621b80db86d836a1bc0de86e837e1bb0e003bbffe1b90df070c3881c20e0871c38a1cb0e3072439e1cd0e607203941cefff87443a61d00e907503aa1d70ec07643b61da0eb07703bc1df0ee87803c21e20f187943cc1e70f507ac3c81e80f487c03d80f00f6fffc3e21ee0f987c83de1f70fa87e03f41f40fb07e43f61fe0fe08143fa1ff1007ffc4022021018810412207104082841c206105884441a20c107886442021210a885042621610b887c43421c10d83c443c21dfff8884444220112889044622611408a844e22c11488b845e231fff88cc46a23011a08c851028b1448a2852028f1460a3851a29114a8a4852629414b8a5853029a14d8a7c53229d14e0a8046e0f31510a8fffe29e1508a9054e2a51530ab45522aa1540ab05562ae1580ac45662af1590ad8575fff15a0ae056e2b515d8af057a2be15c8b0c5802c11620afc5902c61628b1c5922ce1610b285982cf115839c5a02cd1658b4bffe2d116a0b4c5aa2d616b8b645b42db16c0b705ba2de16f8b905c1fff1710b945cc2e81708bb05c62e71748ba85da2eb1780bb85e82fa1788bbc5f02f31790bd85ee2f917d8bf446c0f2fff8bf05ea2fe17f8c046063021800c1060a3061840c246143071880c30617fff1868c3c61c3111890c4c62c31418c0c5462e31918d0c7463c31b18f8c706403221908c8c6483251930cac64e32a11c83d4651fff1948cb065a32f1988cc865c33019a0cd866a3381998cf067433919d8cdc67dfff1a18cf467e3421a08d2468e3401a28d106903461a50d2c69a34c1a70d3c6a43501a88d586a63541ab8d684760f7fff8d646aa35f1ac0d6c6bc35d1b18d806c43611b20d986d23651b50d9fffe36b1b40db86da36f1b98dd86e036c1b90dd46ee37a1bd8de46e837d1bf8de079a3cc1e70f3c7a63d11ea0f487a037e11d03dbffe3d81ea8f5c7b43db1ec8f787b83d61f00f947c23df1ee8f887c63e71f20fa07d3fff1f50fac7dc3f11f60fb47e43f31f30fd47de3f01fb0fe07ee3f41fc8fec7fa3fc1ff0ffc8023fa2000e0447a0f9201900880dfff202101481040c204901c81e40a2069038816410209104fffe41620a904482841720c106883241b20e907083e41e2119080842422212109484e42621590a485042a21610b485c38512083f7ffe42f21890cc86043721910d086a43821b10e487843b21d10f887a446fff910088244222190fc888445223912489644c225113889a44f228914c8ac44822811508a445822b91648b645522d0e104800fcfff91708bc46022e91848c445f23211948c646623591a08d246723511b3ffe46d23811bc8e446e23b91d08e647123b11d48f047a23c91f88fa47b23e11fc904480240920c908485243122490e37c11c03d0916488245124bffe48c247123492048f24a124492649724c125492c49924d926bffe49d251127093c4a524f928c9504a6250929c9524aa25212ac95e4ac25692b89664b025c92c49644b425b0e184840fefff92e896e4b825e92fc9764c125e12f8980510264930ca245112899450a2a518fff945ca2c51a28c9470a3a51e28d9480a4251f2919488a4e5242961498a4a52d29414a8a5252b29714c099038b123840ca5e533298fffca6453429a94d8a7653929e14fca6e53a29f1504a8853829e9500a8a542fff950ca8c5472a41528a9654c2a49534aa854e2a79540aaa5512ab1548aa65592ae156caae5582620e004780f82aefffcabe55a2af1580ac25632b21588acc5652b395b8ad056f2b615a4ad5fff2b595b4ae45712ba95c0ae85732bb15dcaf05792bd15ecafc57c2be9600b065872c11604b0a58b2bf961098438712183ffffe5882c31624b2058a2c69638b1858f2c91644b285962c99654b2e59b2cc7ffcb3259d2ce1678b3e5a02cd1690b425a22d196a0b4c5a52d396a8b585a92d596bcb5a5b02d716ccb625b22650e2448a101fff96d0b6a5b62db96ecb7c5b82dc96f4b785c02df96e8b8c5c32e09708b885c52e3fffcb905cd2e5172cb925d22e61738b9e5d12e99740bae5d62ec1768bb25dd2ed9784bc45de2ef977099a38c1240413ffe5e02f3179cbc65e82f597a8bd85e92f697c0be85ee2f797c4bec5f22f997d4bee5fc2fc7ffcbf65fa2ff17f4bfe6003011810c066013029818c0e60d3049830c10658307183cca85f925a8dc445a0e932a996bffe65632d9970cba65932b9980cbc662330997ccc666833319abffe664332999ccde66933619b4cdc67133599d4ce067333919d0cec67733c19e8cf267d33e19eccfc67f340182898a38211f03ebffe6813411a14d086863439a0cd1068a3459a38d1268d3461a3cd20692fff9a4cd2a6943489a58d2e69b34d1a70d3c69f34e9a80d326a534c1a84d446a43531a8cd506a73551aa4d5a6112678e3c4961073561aacd61fff3591ab8d686af3599ad4d626b635b9ae8d706bc35c9aefffe6be3611af4d866bf3621b00d8e6c13629b24d8c6c83651b5cd966cc3679b44d9a6d53681b38da66d836918409963881220400dac6d436f7ffcdb86dd36d1b6cdb26df3711b80dc26e33729b90dcc6e7375fffcdd06ea3749bb0ddc6f13779bc8dec6f43781bb4dea6f337b9bf8df26f837d1becdfa6fc3801c04e046132660e4449a109fff9bfce0a7033821c18e127073859c20e1a70a3861c38e2070f3889c4fffe71238b1c64e2871a38a9c70e3a71b38c1c78e547173909c7ce447203919c9ce5a7243949cace4a72c39898549a038d1248417ffe7263979cb8e6673239a1cc0e6a73739c1cd8e7673a39f9cf0e80739fff9cf4e7c7443a09d18e8a7473a41d08e9674a3a19d40f307493a71e70f347993cd9e78f3a7a03d21e7cea26142698e584a410e3d0fffcf467a23d29e98f4e7a83d61eacf547ad3d49ebcf627ae3d91ec0f69fff3d99ed4f6e7b83dc9ed8f747bc3dd9f04f807bd3df9ef8f847c43e29f1cf867c63e41f30f967c93a6984899c38a123040bffe7ca3e71f40f9a7d23e79f44fa67d43eb9f60faa7d63ec9f68fb67df3ef7ffcfba7e13ee1f94fc07e23f19f90fcc7e83f39fa4fd47f03f59fb0fda7f33f89fbcfdc7f53f91fd0ea46162690e38494106fff9fd8ffc7f73fc9fe0ff47fb3fe1ff4ffe8004022005004805401a01bffe808403a02501480d406203d02080b408a039024817409a05102a81640d206d03081940e207903a8213aa187c9b6397129843fffe753410207d044823412209905a825414209d05682941520c505882e3a620bfffe830419a0c906c83441ba0d507083b41ca0f907483f41e20f5080843420a1150888494212128eaa6172688e604a8110427211bffe84b3ab213d08e848426a1410a284c42aa1490a685842ba15bffe75742a216d0b285c42d21750c085e42fa1850c686243221950ce868434a1990de86d435a1a90e286e3ac98649b439912a84450ebfff43821c90e687743d21e10e887943b21f90f887b43fa2050fa882fffa201106886443a215108888445223111288b446a23911e89144aa24112489644a225d1368dc44ea264eb061826a0e40498108fffa2611c48dd46fa3791c08e7472a38d1d08ea47223991d68e1474a3c11dbfff47623bd1dc8f147923d11e68f547ba3d91f08fb47ca3f11f490047ea3f920290347fa41120c89c3ad18789b839a12b044bffe4dd481242120a909483a42921690c487243521e91248aa441222913fffa451236917263245923291d48d2489238918490247923e921491a49124c925498a49d2509294952268eb662126f0e744b2115fffa4ad25c92d49624c125e934499a4c926a93749d24d927c93849da4f7ffe93c49fa4e52849404a225192829454a1a52128e94b4a5253129294d4a7a5452a09534a725492aa89e3ae18889c239f12d845fffe95c4aa255d2ac95a4ac25652b695e4b025752be9614b2a5892c69644b3a5a12d2966fffa5ad2d496d4b625b92e09724b8a5d12ea9764bba5cd2de9784be25e92f297b4bf224ce9e60b2638e0c47e0fb4c02607ffe97f4bea60d30c9854c2261d3049894c6262131498d4c7263fffe9904c8a62d3269944cb264932e9954cc266533699d4cd267133c9a24d0268534c9a84d1a6b134e8a03b1988c9be39b12b844fffe9aa4d2a6ad3529a44d726b536a9b14d926e136c9b34d7a6d136e9b9fffa6e937c9bb4dea7013789c34dfa70938a9c44e0a73938c9c74e4a7213949cb4e827313a29d84e6a298ec86202728e844ba1193b1277539ffff4e9274d3b29da4ee27793b6a23510288544aa2451328a0ed3fff51528893bea27514a8b1456a2d51828bd464a2e51b28d146aa3151ba8e5466a3851d28ed3c289f3b418909c039c12c0453ffe6253b328f5478a3e520a8fd48ca40521290d488a45524a931494a47fff98a4ecaa4b524293549ca5352829454a4a5552a29594aea4f52c29694b6a5c53029654baa5e4f122a0ece6262710e784b41164f2297d4c4a61fffa9954c6a66532299d4d8a6b534a9a94d0a70536a9b93c0a72fffa9bd4e2a7353a29d94eaa7753c29e54f4a7c53da9f9500a7f53eaa11502a82541aa153c68a73b6189c9c83a012e04613a8a86fffa7b150ea88544aa2d514a8d5472a31522a8f549aa5152ca9254827abffea974eaaa55532a9854d2a71536a9d54faa7954eaa0550aa89552aa35532ab1548aa54f6a2a8ed662a2730e884bc11a5552aafffeaa8556aabd562aae5582ac9566ab455aaad9578ab855caadfffeaba55eaaf957eabb5622b01584ac15632b0d58aac8563ab25594acc566ab3d5a0ace568ab2d3d68a93b518a09c63a413004713ddfff569ab495aaad656bab615a8adb56cab755b4ade5722b7d5b8ae0fffa7cd5c4ae15732ba15ceae3576aba55d6ae55752bb95d8aef5782bc55e4af357b2bd55eeafb4f7a2aceda62e2750e984c411e4562bf55f5fff57c2bf95f2afc580ac1d5feb02581ac11612b055842c01615fff4572c4160cb0b5862c5561ab0e587ac45626b175892c5162cb1858cad9165cb665b52c753e48af3ba98c49d03a91328487ffeb1c58fad956d2b675b42dad6deb705b62dc96e2b735b72db56e8b77fffac8565eb755bc2de96ecb7e5bcadf16f6b7d5c02dfd702b855c12e19706b8a5c3ae11716b1a4f822c4edc62c2760ea04c8120fff975133eb885c4ae45718b8d5c82e4971cb945c9ae3d72ab965cbae63ffe9f45ccae69738b9b5ce975573cba05d0ae7d744ba55d42e8d748ba65d62ea9752bad5d5ac793ee8b33b798ac9ce3a312f846fffeba75d92eb975ebb05d9aed176ebb55d8aeed76cbb85dd2ef1772bbdfffaef977ebc05e0af0d784bc45e3af1978abc85e4af2d798bcf5e52f357a0bce5e8af4d7a4b224fb22b4ee06342768eb04d0124593fffd7acbd45ee2f557aebdb5f02f617b4bd95f0af757bcbe55efaf8bffebe45f1ac957d0be65f3afad7d2bed5f7afa97dcbf05f62fc97e2bf55f9afd17ecbf85fcacc53f28b43b898b49d23a51308477ffebf75fdaff57f8bff5fd30017fcb26601b009802c04602b01981ac08599fffd80ec09605b029818c0e6083045828c13607b059824c1560c305d832c1a60eb079838b304faa2c0ee46302778eac4ce123450fffd636b2060db08d840c1f6113095852c24613b085850c2a61630c166c8b2619fffd668c2b61730b5862c3261a30d585ec3c61b30e5874c3b620b0f988ac4061eac8d3ca8a43b018709aa3941280433ffec4362230fd670c42623b125894c51624311989ec52627314d8aac57ffface98a0c5462b312d8b0c5a62cb16d8bac5c62f31858c0c62632318d8cac6763332a18d2b324fc22e0ef26332780eb44d2125fffb1cd954ca9656b1d1956cae657b2c1964cac65a32d996acb1659b2e996ffff63c32e1978cbb65eb2fd982cc065f3315984cc3664331198ecc9666331999ecca6392cf13f88bb3ba18d49e23ae13504998d0ccd6357ffd8d8cd066733499a6cd5668b3599a8cd966bb3619bccdb635b1c19bffff67033719b4c26670b3919c4ce3672b3999cece967433b99d6cea67833b58dab244f32288ebc61a26b0e4849c10afffb3c59e88b667633c99eecf567b33cd9f6cfa67e33e19f2d0068133f7ffe8b567fb3f9a0ed036823415a0cd0a6863421a12d0b687343da20d0d688b449a28d1763aacd53e28ba3bb18c89dc3aa133048bffec7763b3455a30d1a68db459a38d1968f347da46d1d6903485a44d28fffb1e98f2d2969234a9a56d2e693349da76d2f69634c1a5ad3169b34c9a66d3469ab4e18f8b404fea330f106362800ef04f013469cb4f3ffe64463eb4fda74d3d6a0b509a7cd446a0350da94d456a4352fffec806a33531a9cd4d2f2b53da8ed566a83549aa8d536a8b565aaedec6aeb561ab4d5563f2d054028bd3c51918a043be13d04d9654b2cfffb578ebad606ae3585abed636b33595aced646b535bdac4d685aa1ddd687fff6b635b9ae0d716b5b5c9ae6d746bab5d9af0d776bcb5edaf4d80709b6058dcb284f3a28cebe61b26b8e4c49e10bfff93c9404c846c33625b06d826f73649bdadef6c9b651bfedf171137d13fffff6ca9361be0c7f6f937cdbeadf66fbb805bf2df8711b845bf8dfe700380dc4ad96645ad153f48be3bd98dc9e63af135849d672b3bfffb5f5c0ae026c2382dc0cd877023829c0ee097043839c20e125a27ffd67ad986cbb855b0ae1470b385dc30e2070cb869c3af307123cd5c4cf42713b665910b46501a2e4ef063827a0ec04d8128fffb62cef4e1b6b4b8a1c38c7b714b8a9c56e2c716b8b9c68e2f71abd50ef9fff642b66dc64d9c71b38ddc70e3a71cb8edc78e3d71f3911c8ef3371fb96dc82da46432d093fc8bf3be98e49ea3b113684a5b34da56dbb919c90e4a720392dc93fff735b935c98e537a2be71e87074fffb675c9cd9f728b621cace4f7283cc9cbae587abb9660eb0998433d5a0ecf9d7363699930b565082338f166472818efc4f6137fffb131914e5a72fb971cc4e5e730398de6cf597ac4229ecd088843c2f3ffee5273531bdccac4d73739c5cc8e6d7383cd1cdee7273eb9cde88f3173abda5cecdb864b2d4941c8ca3c319089fc3ba13b04c9425fff73d3cddcfcf387b3bb11e74e777b43da9e730987bc426a17b0aafffb9f1d049e873fba0dce8e8e740bd19eb4f6c7b6c2fa157078844c1de17ef7c747b6d992eb53507a32cf0e64327f8eec4ee133749b5f9d01fff61bba45d20e957b7bac9d28eb37bd43021c70ac867433dd0cc89750369dd44ec5fffba91d2ceb47b83d6e1a10c2856c26e11907a8703dedd72d7c61c2bd136086c394179094035c10c0353ffe8c059bb679cc2e686d03a11d2ee92750ba65d34ea5755bd25e8ef4cfffa2f167cda86dcbdadd46eb57533d55ef30e2869430613909d845c1e5e94f5c76b36a5934b5750a233cf186482820f004f813864636b1e90f9ffffbe81f44dba7beba61f3d0af869c3da1cd0f4870c3c9937fff7b736fdd6ed8a7a5bdf9f1efc57c043921a90c3858427e11b07b879be85d52dca643ad1d40e8c13bf98ec9ee3b313784afffeeaa594a811d70ea775ebd79f04fa47bfbecdfd2fa57d8bec1f5efae509fffdd36b2b743c021d78eb67da3f01f64fa37c53e11ee4f5d7a73cf21cefe475d36a9920b48500230cf0063c27c0ed04e012cfffba2140adbd744bb1dd50eac742bb19d96eca7663b21d92ed176c3b5fffea086ddbb3ddc0ece75f3ac5d3ce8d73db9a5caee45719b885c1edfd84f3f09dd4dbe64cad554228cd3c49914a023bd13c84d7ffedbc7e0bf0dda0fb57e33235f8efc4858c4721cb0ae87cc46222f116fffb23df18dcb7743e99f90fd27db3f521eb0e886b43121650a084741f223afe677d3701938b5950aa340f1a6492828f044fa1396c77ffdb42dcc75dbe39d86f8d7c0bf55fa6fd67fdbfe9ff2ff87fbbfd9b19fff6e13b51b4500976e3f95faefca7dc3ea1f16f857b9bd85e9ef3d88cbff9df6dc86472d2940c8c23bf18e89ec3b213704a96b0edd76afffdf2ef6076cbe51f20f927c8be5a014fb77ddc0ba05b02cfffad25dd8efc766c031ffafe87ec3f31f74faa7cc3e19ee8f627a83cfa23503076d36b593cb5a50b2348f1c64a2830f084fc13a468fffdb8adae7463afdf9cf937d4c3de23d0f8896c4b21a312a894c4a3ffe8c46c83725dbcfee8093ba624100087e43aa1b10c685a428a12107e897c0d9dfcdc46502d714308d43c81930a103c414004f3ffeeeb7f53fadddeff07f3c439fb30fa885c42a213108883c41a20b10477ebf35fb5fff76dbfb200712b88fc02e1f70e986bc3161670a1847c1f621902f776b6bd8e2b2d4f4a294ec261d26c8e544a210d74fbac1b9bfff756bb99dc2f04781bc09e02f0077fbc41e1ef0e786bc31b65fff7833bc9dc8ed27603ab9d38e8a73c3999ca8e427183879c18dfa8993f71e2cdd26492d2d4148c63c118f89f43b613904bbffeb4e6c6bb09de0fed7f945122631308a0c4ba27f13e89ec4f227713afffad31b9eee2788c0c601f13388dc43e1fb0eb86ac31e16b0a3848c1fe286ff1778b63d93ab5f50da35cf2664f2858f1c50613ffffb6c1ff900d7ef400a2431568a045522a71528a8c54229f14e8a6c533ffefbc7f036ae0090338a144d224511087f43b21b30c885b42921250808ac4041e26dd06522d814388d83ca1940a183c81420503ffe9d662fc05a02b01476fc091f93022810c08203f01e80ec07203701afffbbb99030344ebc045ffefef7edbf2df72fa77cabe0dee2f5f7a6bcee21b02378a373993eb5b50ba34cf1e64b2838f0c4fe13bfffb719b66de86e0b745ba6de46f1b789bc2de06efb779bbaddc6edb76bffedd46e1b6d5b46d916bfb5b5ab6d4969bb495a26d01677b375996cb986d4099de6de5650ad754328d53c89934a123c514084f7ffec82782c131fbf04a7eec12208f046822c112087042820c10207f03e651bc4bfff032814403a00aff37f0bf3df7afab7ccbe1deeaf637a8bcfe28b04b785b71d906b3f4fda2dcee662f2758e9c4c611f77abbd3ffef08783bc29e2ef28793bc99e4af24791bc89e42f2078fbc7bffef15784bbdddcaed3760babdd3ae8b73cb99dcaae43718b87dc1adfb8aac0d5e54de66512d794348d63c91938a143c614104fbfff02981c40ea0731468c6c63231718a8c4c62230f1868c2c612307182fffc04e093001812c55e293137892c44e2030ef86ec32e1730a784ac20e323037794b7a594ab6150ea364f2a6512868f2450a14177cfffe2feef66d8c5f22f717a8bcc5e22ef1768bac5d22e71728b8c5c1e59fff8c836d1df115a8a444da24911288043ba1b90ca85c429a1290828bf40ede34dd664a2d414188c83c219009f83b813a04c1bcffff8dac6d1e5718e8d8c6c235f1ae8d6c6b23571aa8d4c6a234f1a6fffb76232518078c457229513889344522050f086f43321750a884b421236504d796b7a994cb6250f2368f2c6522870f2850c142fffbc7202f05e813c1720b705a82cc1620af05682ac1520a7052828c141e5dfff82740f20550188033fd1fc4fd07df3eb1f34f887bb3d91ea4f408adc17de36dd7649ad3d4168c73c198fc9f63b713984bffff072838c1c20df06e836c1b20d706a834c1a20cf066832c1920c7062fffc18209f03d815c06600eff57f1bf45f7efad7cdbe25eeef657a9bd0636d073797b7ad94eb6350fa36cf2e6532878f2c50e143773c5ba2db16cfffc5aa2d31688b3c59a2cb1648b1c58a2c31608afc57a367fff8c7c5f5dc71598a3c4d624711187fc3b61b70c985bc2961270818b5c175e32dd5648ad354128c53c098f49f23b513884b7fff1a48d1c68a3431a08cfc67a33b19c8cdc66a3331988cbc65a32b1948dbfffe3271818b7c576297139893c4562070f186fc3361770a984bc21634b06178eb76592ab51506a324f0a64127e8ee44ea131
open Friedland.Binary.PivotSteps
def mask := geometric 4536 4750
def z0 : State := (groupRows 4536 50 (row 14 18 18 P) 95 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 4536 mask 88 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 4536 mask 88 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 4536 mask 89 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 4536 mask 89 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 4536 mask 91 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 4536 mask 91 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 4536 mask 93 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 4536 mask 93 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 4536 mask 95 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 4536 mask 95 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 4536 mask 97 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 4536 mask 97 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 4536 mask 100 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 4536 mask 100 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 4536 mask 102 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 4536 mask 102 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 4536 mask 105 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 4536 mask 105 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 4536 mask 107 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 4536 mask 107 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 4536 mask 111 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 4536 mask 111 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 4536 mask 114 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 4536 mask 114 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 4536 mask 118 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 4536 mask 118 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 4536 mask 122 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 4536 mask 122 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 4536 mask 126 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 4536 mask 126 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 4536 mask 131 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 4536 mask 131 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 4536 mask 137 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 4536 mask 137 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 4536 mask 143 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 4536 mask 143 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 4536 mask 151 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 4536 mask 151 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 4536 mask 160 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 4536 mask 160 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 4536 mask 170 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 4536 mask 170 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 4536 mask 183 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 4536 mask 183 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 4536 mask 199 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 4536 mask 199 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 4536 mask 220 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 4536 mask 220 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 4536 mask 249 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 4536 mask 249 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 4536 mask 292 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 4536 mask 292 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 4536 mask 368 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 4536 mask 368 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 4536 mask 545 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 4536 mask 545 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 4536 mask 219 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 4536 mask 219 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 4536 mask 1 z29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 18 18 95 P 4726 ops=true :=
  PivotSteps.verify_of_pass 14 18 18 95 P 4726 ops (by decide) (by decide)
    (PivotSteps.append 4536 mask 88 4638 z0 z1 step0 (PivotSteps.append 4536 mask 89 4549 z1 z2 step1 (PivotSteps.append 4536 mask 91 4458 z2 z3 step2 (PivotSteps.append 4536 mask 93 4365 z3 z4 step3 (PivotSteps.append 4536 mask 95 4270 z4 z5 step4 (PivotSteps.append 4536 mask 97 4173 z5 z6 step5 (PivotSteps.append 4536 mask 100 4073 z6 z7 step6 (PivotSteps.append 4536 mask 102 3971 z7 z8 step7 (PivotSteps.append 4536 mask 105 3866 z8 z9 step8 (PivotSteps.append 4536 mask 107 3759 z9 z10 step9 (PivotSteps.append 4536 mask 111 3648 z10 z11 step10 (PivotSteps.append 4536 mask 114 3534 z11 z12 step11 (PivotSteps.append 4536 mask 118 3416 z12 z13 step12 (PivotSteps.append 4536 mask 122 3294 z13 z14 step13 (PivotSteps.append 4536 mask 126 3168 z14 z15 step14 (PivotSteps.append 4536 mask 131 3037 z15 z16 step15 (PivotSteps.append 4536 mask 137 2900 z16 z17 step16 (PivotSteps.append 4536 mask 143 2757 z17 z18 step17 (PivotSteps.append 4536 mask 151 2606 z18 z19 step18 (PivotSteps.append 4536 mask 160 2446 z19 z20 step19 (PivotSteps.append 4536 mask 170 2276 z20 z21 step20 (PivotSteps.append 4536 mask 183 2093 z21 z22 step21 (PivotSteps.append 4536 mask 199 1894 z22 z23 step22 (PivotSteps.append 4536 mask 220 1674 z23 z24 step23 (PivotSteps.append 4536 mask 249 1425 z24 z25 step24 (PivotSteps.append 4536 mask 292 1133 z25 z26 step25 (PivotSteps.append 4536 mask 368 765 z26 z27 step26 (PivotSteps.append 4536 mask 545 220 z27 z28 step27 (PivotSteps.append 4536 mask 219 1 z28 z29 step28 lastStep)))))))))))))))))))))))))))))
end Friedland.Binary.Ex4536

namespace Friedland.Binary.Ex4335
def P : Array Point := #[(27671,50495,99347),(29172,55126,5307),(8485,126546,67014),(15923,53076,120355),(25684,108771,39756),(31713,62469,46931),(19117,116872,119029),(7158,66151,18255),(9236,18317,99065),(3108,81051,104780),(8209,129403,119243),(17452,128816,92429),(26550,78893,118249),(4816,40652,12946),(23916,9666,117813),(27869,89652,43280),(15472,73376,13200),(11594,56908,41445),(20018,83942,119671),(6701,126696,72421),(15631,58025,113418),(17084,34144,8164),(26380,120386,71920),(30016,1841,12226),(23584,110113,52275),(23274,108115,102898),(21895,81955,150),(20051,64695,108536),(28430,43665,31970),(23930,42626,92228),(28524,8256,25044),(30049,74385,29060),(7819,105297,126818),(4670,105275,71171),(14680,11956,10545),(32546,41951,114700),(16645,130807,122269),(16033,14295,39512),(18064,38154,92611),(4090,71755,43615),(26689,120882,70817),(6659,126333,104783),(19766,71727,77021),(9426,58326,12011),(19540,104587,50450),(10389,75452,31734),(9514,24101,24824),(26918,24476,4322),(20080,128621,86070),(8522,62460,9056),(2944,88962,99301),(4268,114921,19602),(30258,5065,110423),(2630,117726,91662),(30248,108706,70858),(22397,51288,109821),(23111,68757,36128),(17099,106382,30868),(27836,28207,117315),(22266,77307,108169),(31122,54975,75982),(9019,59057,64574),(21635,84043,130582),(22945,120186,128774),(25996,46841,10797),(10628,80319,15120),(15940,76950,82595),(10987,110767,24954),(7964,2125,95878),(8882,15354,92450),(7225,48767,104148),(5587,43587,55854),(26736,8152,13187),(25662,19184,112109),(22862,28676,5929),(26776,75218,83127),(29820,122752,70019),(19732,89207,9699),(875,16312,83231),(6178,79474,108802),(18873,15689,51277),(3000,48515,109294),(32130,15211,4770),(19842,2836,25506),(31492,127231,24245),(23532,16240,62815),(6901,95310,104956),(2002,122811,89044),(747,71335,55787),(20336,13304,109564),(8518,9176,28945),(2359,84794,39461),(11479,57157,23635)]
def ops : ℕ := 0xbfffffffff8007ffe000002001400c00a001802400e008005fffc01a00c007804802000e009804402801500c805803001a00dfffc02e01c00f807803a0200110084048023012809804e02801480a805602c01680b805e03001880cc06a03201a00dc06c03c01c00ec073fff01f00e808203f02000f4084043022812c088047024811809c04a026fffc09004c02981400a2052027815c0a805502c01580b205b02e01680be05d02f01800c606903081940c4064034019bffe07103381a80d606e03781b00e007203681d00ec07903a81cc0ee07803d01f7ffe07b03f01f010007f04082081060880420218112085045021c11608d0488238118093048024811e09404a8260138097fff825813409f04c827813609d05082801480a7051028c14a0a6fff82a01520ad05602b81540ab05882bc1600b205982d81680b505c02e41760bc05d030418c0bf05f030c1800c2062031417a0c8fff84882420cc063848c24a124093049c25012b09484b025e1300957ffc25c13109904b426813309a84d826e13a09c04f027a13909f050427e13b0a005082861450a205182961470a4052829214d0657ffc29814f0a885382a01540a905602aa1530ab05642ae15a0ae0577ffe15b0b085782c01620af858c2c81650b3059c2d016a0b605a42da16b0b785b82e21700b905cc2ec1740ba85e42f017a0be83382fffff0bb86102fc1800bd85f03061810c106143141860c4862031618c0c3863bffe1900c7864431a1920c986543281960cc06643341970cd867833819d0d0867c3401a20d2068c34a1a70d506ac19a1a80d87ffc35c1a60d486b035a1b10d906d035e1b50db06cc36e1b8fff86e43761bd0dd06f037c1bf0e007043841c30e387103921c60e587143981c80e5073839a1cf0e807443a41d50e987503ba0cf0ec875bffe1d70ed07783be1e00f107843b81db0f187943c81e70f407b43d21eb0f307bbffe1ef0f8091048e242122890c490246125093849224b12689304a025212789444a625412b09644aa1ea064896c4b425712c7ffc4b825d13109784be26013089904c626513409984ce26a134fffc4d826b13789b44dc27113a09c04e427613989e84f227b13b89e04fa27513e0a1450427f13f0a0c5082800f90347ffe2871408a2450c28d1458a3051428e1440a3c5202911490a4c528295fff8a5853e29714c0a6853629914e0a7853a2a01510a8454c2a41518a945502a91538aa85582ab1578ab85602ad15907c41a02b4fff8acc5622ba15d8ad456e2b815b0af85782b915e8afc5862c01628b08583fff1620b1c58c2ce1640b2c5922cc1668b3c5a22ca1690b405a62d416a8b585ae2d916c0b685b62df16e0b783e60d2fff8b885ba2e61700b8c5ca2e91708ba05c82e71770ba85d62ec177fffc5e02f11768bc85e62f417b0be05ea2f717d0bec5f82fd1810c006022fe17f8c0c6083051830c3c60e30b1840c506121f4069fffc61830a1870c406c63131888c486ca36718a8dac6c83661b40db46d236a1b7fffc6d836e1b80dc86e23741ba8dcc6ec3771bc0de46f437b1be8df86f83821c08dfc7083831c28e2070e3170fb035470038b1c4fffc71438c1c30e3871e38d1c80e547243911cc0e50733fff1cb8e4c73c3961d00e6873639c1cf8e747423a31d10e9074c3a71d40e947523aa1d68eb87563b21d80eb07623af18c07dc1adfff1da0ecc76a3b61dc8edc7703be1dd0f0077e3c21dd8ef07823bdfff8f0c7883c61e40f1c78a3cb1e48f3079a3d21e78f407943ce1e88f547a63d41ee0f587ae3d81ed0f647c03db1ee8c583ea0d4fff8f787cc3e21ef8f907c23e71f18fa87ca3e81f48fbc7d83eb1f9fffc7dc3f01f88fd07ec3ed1fa8fc87ee3fa1fc0ff07f63f91ff8ff47fc4022009000806404202901c81040b20490286321f806b901881c40c207fffc81a411209104082641420b105c82a41920e106c83041efff908084241d211907c844427212909085042621490b485e42b21510c085843121910d086643521b10dc87231a0fc8363ffe43b21d10e0908486242921c912488245923491848a24792389204912497ffc92649624b925092a49824c927893449d24f92709464a124d928094a4a2252129894e4a825492a895843d18e07ec1b44ad25592bbffe4af25912c496c4b325812d096a4b725c92e89704bb25f12f097e4c0fff92f49824c2261931498c4c426393249944c826593349984ce268133c9a24d2269935c9a84d921e0c6c3f40d926c7ffc9aa4da26e13589ba4e026d937c9c24e827113949c64de273139fffe4e427493ac9d44ed27613bc9e04ee27893c89e84f327a93d89ee4f927c13e89f64ff27e13f8a0450027e910864220006ffffca02506285940ca085092839420a1450e2869430a0a5112879440a27fff2891458a3051728a1454a3451e28c946ca3e51d28e1480a425252921488a4652629394a0a5252a29594b088031f0ff0377ffe52e29914c4a5e53029994d4a5a53429d14f4a6c53729c94e0a7c53f29e1503ffe5412a11518a865442a39514a965492a41528aa65512a61534a9c5502ab9558aa85522ac1554ab643e18e87f01b7fff2ad1584ab25a52b196a0b4c5aa2d6169cb5c5ad2d496bcb565b42d896c0b705b52d97ffcb765b32db96d8b725bd2dd16f0b7c5c32df9700b825c22e39710b8c5ca2e4172cb8a54f2170c343d80cb2e49733ffe5cf2e99740b9a5ce2ea9744ba45d62eb9764ba85d82ed7ffcbb85db2ee9778bc05e12ef9788bc65e42f3179cbd05e52f617a8bd65e92f697bcbdc5f12f817c8bea5f32ae110c6442010707ffcbe85f62fb97e0bf25fb2fe17f4bf45ff3009800bfc603301181fffe6083049818c146043061834c16605307984cc1c6113081860c2e61230a1854c2c61a30f9878c3261c30e957488a3241018388c36620310fffcc466243111898c5062531398acc5462931818b0c5bfff31718bcc6463131b18d4c6663431b98e4c7863831d18f4c7664031f1904c7e6423219910c8c6453239920ac844419188081c264b327992bffe6493261940ca66513291954cb065632b9950cb665a3307ffccb265e3311984cbe6643319994ccc66733519a0cd867033599a4cda66e33799c4ce467433a99cccec5622208c803fe0defff99e0cfa67733d99e4cf467e33f99f0d006823421a0cd8e6c83637ffcd946cb3649b34d986d13691b38da66cf36b9b54da86d036b1b60db66d936d1b74dbc6dc3701b84dc66852af111864a204071fffcdbe6e23721b98dca6e73751ba0dd26eb3761bbcdda6f13791bbbffe6f037a1bccdec6f737c1be4dea6fb37e1be8dfa70037f1c08dfe7033809c10e0a7063839c20e1270b343959c8923281038398e19fff3869c28e1c70f3891c40e2271338a9c58e2871838d1c64e36717fff9c74e4271e38f9c80e4671c3931c90e4e7223949c94e5072b3961cb8e5a72f3951cc4e647343981a20ad444a19488201cffff39a9ccce6c73839d9cdce7473939e1cf4e7c73f3a01d0ce887413a47ffce8a7493a11d28e8c74c3a59d1ce9c74d3a81d3cea67513aa1d48eb07553ab1d5ceb275b3ad1d70d125652238c9840a0e4fff9d74ebe75e3b11d80ec27633b49d9ced07643b29d98eda76a3b67ffcedc76f3b59dc0ee27723b99dd0eec7753bd1ddcef277c3bd9de0efc77f3c09e00f047833c31e14f0e6862b99148662210077fffcf147843c41e24f1e78b3c69e38f187903c89e48f267943cb1e54f34797fff9e74f327983cf9e80f3679c3d09e8cfd079e3f39fa4fd47eb3f61fb8fde7f13f81fccfe47a434515a48903271030394fda7f4fff9fdcf4a7f53fc1fecfec7f93fd1ff90067fd4002004ffffff3d3a010ff8802403a025014806402a02101680f406a039018810409204502881340aa05902e8193d31a30ad844b19508241d0818fffa06d03481c40ea079042820411209503e828411a0a504882afffa0ad05a830413a09905c82c417a0c506483341a20d506c83841ca0f907883741d20f508283f4201ea0d1a5682298cc84220f0fffa11508483b421a11108c84a424211d09284c425a13509e84e42aa14bffe85642821450ae85342a21610b485b42ea1650b885e42fa1810c2862431a1910d0866432a19cf526932b5914466020f0777ffcae486a434a1ad0d886d438a1b90de87243b21c10e8875439a1dfffe87943c21ecabe87a43fa2010fc87c43ea209102884441a21911488c443a22111288b442a24111a7b434595d08a833310903c7ffe88f449224511c89344a226112a89644ba26913a89b44fa265143fff45122711408a3452229d14c8a845622a514a8aa458a2ad15c8b0456a2c915e8b345a22d91728b53d51a38acc44c19588281d3fff45ba2f51708ba45e22f917e8bb460230518a8c446523091968c64642339210909fffa42d218913485243d222910486a43922c91548a245d22491948d247123091b4619e88d0256021f8c783fa0dc48ea47bffe91f4902489242924491a49d24a92649524a125a92b4967ffd25293149724c126a92f499a4d126493749ca4d927093a49da4f527894549fa4f92809424a1a330f566962bb11546682130797ffd28c9414a5251128e94b4a4252529c94c4a6a53d2a29504a9254fffe9554ab255d2a89584aca5692ba95e4ada5712d89624afa5812c69614b2a5992c89674b425a518e7ac34a15e08ae33610a83d0f5c96f4b57ffd2d696e4b6a5c12f09714b925d92e69754ba25e52ee7b5fffa5ed2f497c4bfa5f930097d4c0a6153089824c3262931298d4c3a60d32698b4c6264131c8cd3db1a54af645a19c88601effff34b9eb531098f4c8a6513249984caa6653349964cba67133699ffff9a70f749a14d0267533c9a24d1a69534c9a44d5a69d3509a94d526b53589b34da26b93629b246b9ee4d3057722b0cd44280f34daa6c136c9bbfffa6dd3709b94de270137c9ba4dea70938c9c44e3a70d399fff4e0a7153929cb4e4272939c9d04e6a73d3ac9d14e927553b09d34ea27653b69d74ed2324f706992ba916066e21607aa7713bbfff4ef277d3c09e54f427993c29e94f3a7a93d89eb4f7a7c14569edfffa8a53c4a2c51728a945aa31517a8c9460a3351a28d5472a3651ba8e1476a3d51fa7b91b47b734e95f08b633a10c83e1474a3cfffa8f9488a40520a90d48ea42522a92948ca48524a92d49dfff526a9314aaa4f528294d4a2a5452929654b0a5752b29694b6a5c52ea9854bca6352fa9813ee8cf3df1a80afe45e19e88701f69f8fffa9894c8a67534a9994dea68532a9a94daa6b538a9b14eca6efffa7e54e8a7053929d54eea7353da9e14f2a7d53d29f14fea7e540aa01504a835422a155109fa46c9f08d4258022f8cf843a0fc46aaa1950ffff544aa2951aa8b547aa45520a8c549aa5151ca955492a5fffe8d654caa6952ca9b54f2a75538a985502a8553eaa45512a8d54aaa75532aa1552aaa4fda360f826a22bc918067e21e07efffd556aac556aab955eab15582acd564ab655aaae1568ab955daadfffeaba55e2afd580abd55f2b09586ac5560ab1d590ac45632b25594acb5662b4159cacd569a8011b67bb34f15f48b833b10d03e7ffe64d4d7ab3d5aaad156b2b495a8ad756d2b6d5beadc56eab615b3fff4fe2b795d4ae15712b8cc9cae45732b955d0ae75762bad5daaee574abbd5e2af0579abc94048df3de9a7cafc45d19e086c1f5fff57a2bd55eeaf657cabe15f4afd57dabf9600afc57fac05604b07fffac0d616b0958d2d39696b4a5a82d3d69ab515ab2d316a4b535ac2d516aab575acad6d60c9fd46e1ef0d3657a22c8ce042e0f65847ffd6bab5a5ae2d796c0b615afad896ceb635b42da96c8b655b37ffd6dab6b587ada56d8b6e5b82dbd6e2b725b9add56e8b765bbade16fab795bfadf96f4b184ff2378f7e6a42c0918868222007ffffd700b7b5c12e056f8b845c2ae0d608b865c3ae25710b8f5c62e2961dfff5c6ae39722b925c82e59728b8b5c9ae55730b975ccae79734b9d5ce2e7d736ba158ba7fd1ba7c035296108c634211084011a1fff582ac29740ba45d12e95746ba85d32e9d756baa5d6aeb1752b1d4702ebbffeb105d8aec9760baf5d9aed176abb65dbaee1772bbb5de2ef9774bbd5e22c313e28d33d91a44ada44f19708341d9fff5e02efd782b195e32f09786bc95e2af1d794bcb5e42f3579cbd5fffac79798bd05e7af4d7a2bd85e92f517aebd65edaf657b4bdc5eeaf797c2bdf5f22f81650a014711f0cd345852320d0c444101fffaf8d7dcbe65f42fa57cabea5f12f9d7d6bed5f62fc57e4bf45f9afbfffebf65fdafd57eebfa5feafe17f2c025fe2ff9806bff602b1ad808c08603b03d80cb1b4fb2384f8a6a62c311946882230813031814c0bfffb02581cc0d60bb045820c136093059830c1e60d3071836c1960efffd83ec206112fc1842c2461430a584ac2b613b08d854c2f61930c1858c2d586a7c91a27b034795b889a32c10583abffec3d61c2399872c3a618b1b58d8c7163731d18dec7063931cd8ebfff47431f98ecc7a63bb1e18f8c7d63cb20d8fec846403205904c85643b219916c89619ace54068e73eb1a9cb284731a908c4221fff61730f191ac886453239920c92647b245926c9464ab26192cc97fffb0ed86cc9c64fb265934c9b64f3289940ca5650b29194cca3653b2a5950cab6553105638a044721f1cd505872330d1444810365632b7ffe6b562232bd960cb165932cd968cb765c32d5972cb665dfffd886cba660b2f197a65d661b311980cc5663331d984cc8665332d992ccf667334587cb2450c23e4f8c6b72cb11d46a82330892c4d62bfff65f1ebd998ccd669334d9aacd666bb3659a8cd866eb36d6407c85917ffd9bccda671337d9b8ce0671b3919ccce5673b3a99d2ce8677b3b19dac34588a7cd1a47b134815bc89c32d10603afffe58350430fd9d6cee679b3c19eacf6678b3d19eecf867e33e59faa09fffb3e8ae0cfb624b3fd9fcd016803409a0cd08683b411a12d8c682b42dbccd0d6212ca540e8e33e59aa8b124681a3889820ab21591fffda18d0a688b43da1cd12689b455a2cd1768c3469a32d1b595fffd64ad1c68eb47da40d2168f348da4cd2769534a1a52d2b69734b1a72d8d69c3131654a0d4749f24d5658a2348d2044e106fffb4c0f98d376883645b1cc406c934e9b1ed906c9b65db2cd946cc1f63ffec5a69eb66da7cd9d6d03655b3cda26d0b67db50da36d63691b4cda96d2b4ed896b2c502a3b0f9a6ac2c591a8692228083b505a78d3f6d836b9b4edb66d8b6bfffedb56d936cdb68db86dbb6ffffed436deb529b72d2d6e036e9b82dc26e2b785b8cdc36e23af9b90dc7756b725a80c4f59e28691f47d935c165c8ec35511a044fffec14622b745b94dce6e83749ba6dd56e5b76dbb2dd46eb3f3dd83fff6ebb76186adda60ab79dbc6ddc6f1377dd9ede56f537b1d5cfce7efbafdbc8d5962e2cf54368f73ed1ae4b304771ab08d4228a1cfffb7b5bd6de86fa37c9be6df56f4b7c1becdf97693b45da0fd1fffb7e1bee9f46fd37f1bfadfe700b819c08f04702bfc1bf6ec37583b4dda8e036ad313965aa0c4759f28d525882338d1844a104703b491c11fff6003825c2ce0a758b855c30e147e94005c34fe07f8b83189ae176a43865dc7fff70db895e2cef47813c16004ff37f13f4e024f38713b489802ae04dfa278efa65c29d90685f21d805bfffd1dab1f6a13875c3ed4b70f38d9c54e2b7f1c01202aeaf812408fffe8ea5933511ab6e2d714b8e5d64ed5759bb0a0270037f93f85fa102576238e9a98c5d59da8751f67db35d16648f035711b04558a0d4975abad3ffeeb6770b571dc4e207703fd600b03780b40d6050c5efffb899abae37697bb59d80ee47633c1a04d017803bfd9fc8fd481a3c0dc76d616252cb94228ee3e79ab8b1a46c1a588a8213fff7172c4941ce28717b8f1c92ee5762bb99dcef077a4bc55e28f13505fffdc7eb14706bb61c98e40763bc95e12f08774bbaddaeec975c40a5e2ee476a6b15165ea0a4781f40d5e58e2368d3045610afffb83941ed4f707b871c58e30705b921c9ae38725b8f5c9ce597257ffd424d5f72c3985ca0e4171ab88dc26e026f8b781b9edbe6d6b67200cf2772d35ad8b6b3a50ca3e0fae6b62ca91d06a6232088fffdabcf187933949e32f29628bc91e50fe582dbfd204f03a82bc15bffec537793581cd2f0b795bcd9e34f2a81b40aa0330087fbbf99fab05c7a3b9edac4c5f59fa8791f87dc35d96688f235811b8459a67fff6a2b5b5c7cef57233bcddd0f3779abc29eb6f5a7acbd61eaed31fffb591cacd467b43975e8cf39796bc71e1aef17763b6dd94eb982c3d79cf4d6a6292cc54208ef3e71ab4b1846b1a508a4210b3e72f3947ffeefd76d394ddf4ef677c3bdddf8f1b7b5bc7df16f8afffacc1caee6c727bda5ebaf4a79d3cbde3cf0f77f3bb5db8ecb75d4165f1ae5b6a83185680a1f47f1f74d7859b23d0d6447011747efffdaced517093909e62ef978740e20bb039835c1aa029068833fffd1e2d356b6397de9ef71735417dec103d816406e014ff97f43f5e0daf9373eb5998c6b42510a400fbe6be2ce91f06b623a08cfffdcd6f4b7a639bdea2f488273cee07704b82541260910478234115cf8f3079e7ffdcb8f4d7b1c1a60bcf6a81e40ae0350097fc3f9dfad04c7c639b5aa4c3758b27d51a87b334915c48a032f10703b5c48e346b77ffdc62e677313a0dd04e8174039fdcfce8e746ba31d16d55fffba15ce4e6572a390dc64e2170837fdbdcddd6e636edb54d998383cf9d28d7362b2cc94288f33e91ac4b2046f1a708b4219fff59ab4c9c8ae707a73d4e10306f83741fa0d907c83dc1ea0f3078fffaccdae0e63747be39edd07182d413e07d02d80c402dff4fe97ec4201ea4e7169a318168aa244819f88d825a023f8d7847a11cfffb54deb8f6c7a03d8a0c109283ec24211f08e846c23211708a844fffde40f426a73d91f2107f83941860a103f8174072018ffb7f53f66128f6f748b5c58ceb46512a410fc66c22d092006be23e08efffd3c6c267babdd1ee6e607c13cb1f00f7f7bf3df5ef8f7b7bd3de7ffee6e6233e453c8f707afbd41e7af2e78ebc31df6eea76cbb21d6f04d7c0ba49adec625a0a8811fe7de35e96708f635a11c8463ffed686ab3621ac6d726ba3611b06d826c0b601afed7e6beb5f1af7fff6bab595ab0d4769b3495a28d0367933859a0cbf6573275918c7b80ebe11ce6d856322d0d4449013f01afcb3c47d1ae08ec235fff623ba11f50f417d33cfdf48fa37d13e85f40f9f7cf3e75f38f9b6333a43ffef8f7c33db5ecaf547a1bcc9e42f1077fbbb9dbaecc75dc209f4ee8a6b4b12164ea064729f10d465822308d0043e0fe73ab9d3ffee877433a25d2aea57523a8dd44ea17503a7dd3ce9d74e7ffdd26e8873bb999caae44719b889c22e006f7b779b9adbc6d5b66a122f92753b6198cab44511a408fc26c02cf91f86ba23c08dfffdf0ef957cbbe5a1070c6862c3121870c2860c30217f0be85ec2f3ffef727d2bd85f0709384341d60c905382140c604100f7ff3fb5fb90ca7ca3a99b12c685a3a89920a7e4361968890236011f8479cf3fff85cb9d9aa90b685ac2d21670b2858c2c215f0ae856c2b2156ea9fffc325aaee7884b42160e9063829410606101f8073ff5fd8fdb85c3e61d30d7762c2cdd42c8f53ea1accb244711a808bc21cd87fffc3b21d6ea8863c3a21cf0e6872c3921c70e2870c3821bf0defffb5e61970ba74b426210f076832c152087032810c041ffefee7eec3a5f52eaa6c531a5690a274831f94d885a32410d8448011ffffba69eecfb97c2beddf6cfb57da3ecdf64fb17d83ebdf5cfad7d63aafffefaa7ccbe21eeef667aabd11e66f22788bc01ddeede766baf212efba74cb5e18aeb3650aa3d0fa66b22c891c069e22e086fffdf98fcb7e53f25f90fc77e33f15f88fc37e13f05f80fbf7df3ef7ffefbb7d5be69f12f787b3bd59e8af34791bc49e02ef076fbb39d7b0ed7e6bab1b16c6a5a4a8a120e7e636296909063621208481cd10a9854429ffff0a5852428e1450a1850427e13d09d84e426e1350eafffc32216ee6484ac2120e7062828c10205f01e806bff1fd6fda8533ee1d2ed7662aacd14268f23e89ac0b1e46e1a688b0217fff86e436e1b50d986c435e1ad0d586a434e1a50d1868433e19d0cd8777ffe1990bb855426611107783341560890338114046000fef7ef4375f78e9b6bd3165670a1747b1f54d685932390d4446010f
open Friedland.Binary.PivotSteps
def mask := geometric 4335 4557
def z0 : State := (groupRows 4335 49 (row 15 17 17 P) 93 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 4335 mask 96 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 4335 mask 96 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 4335 mask 98 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 4335 mask 98 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 4335 mask 101 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 4335 mask 101 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 4335 mask 103 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 4335 mask 103 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 4335 mask 106 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 4335 mask 106 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 4335 mask 108 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 4335 mask 108 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 4335 mask 111 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 4335 mask 111 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 4335 mask 115 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 4335 mask 115 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 4335 mask 118 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 4335 mask 118 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 4335 mask 122 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 4335 mask 122 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 4335 mask 127 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 4335 mask 127 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 4335 mask 131 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 4335 mask 131 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 4335 mask 137 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 4335 mask 137 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 4335 mask 143 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 4335 mask 143 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 4335 mask 150 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 4335 mask 150 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 4335 mask 158 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 4335 mask 158 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 4335 mask 168 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 4335 mask 168 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 4335 mask 180 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 4335 mask 180 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 4335 mask 194 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 4335 mask 194 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 4335 mask 212 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 4335 mask 212 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 4335 mask 237 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 4335 mask 237 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 4335 mask 272 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 4335 mask 272 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 4335 mask 327 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 4335 mask 327 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 4335 mask 433 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 4335 mask 433 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 4335 mask 575 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 4335 mask 575 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 4335 mask 1 z25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 15 17 17 93 P 4523 ops=true :=
  PivotSteps.verify_of_pass 15 17 17 93 P 4523 ops (by decide) (by decide)
    (PivotSteps.append 4335 mask 96 4427 z0 z1 step0 (PivotSteps.append 4335 mask 98 4329 z1 z2 step1 (PivotSteps.append 4335 mask 101 4228 z2 z3 step2 (PivotSteps.append 4335 mask 103 4125 z3 z4 step3 (PivotSteps.append 4335 mask 106 4019 z4 z5 step4 (PivotSteps.append 4335 mask 108 3911 z5 z6 step5 (PivotSteps.append 4335 mask 111 3800 z6 z7 step6 (PivotSteps.append 4335 mask 115 3685 z7 z8 step7 (PivotSteps.append 4335 mask 118 3567 z8 z9 step8 (PivotSteps.append 4335 mask 122 3445 z9 z10 step9 (PivotSteps.append 4335 mask 127 3318 z10 z11 step10 (PivotSteps.append 4335 mask 131 3187 z11 z12 step11 (PivotSteps.append 4335 mask 137 3050 z12 z13 step12 (PivotSteps.append 4335 mask 143 2907 z13 z14 step13 (PivotSteps.append 4335 mask 150 2757 z14 z15 step14 (PivotSteps.append 4335 mask 158 2599 z15 z16 step15 (PivotSteps.append 4335 mask 168 2431 z16 z17 step16 (PivotSteps.append 4335 mask 180 2251 z17 z18 step17 (PivotSteps.append 4335 mask 194 2057 z18 z19 step18 (PivotSteps.append 4335 mask 212 1845 z19 z20 step19 (PivotSteps.append 4335 mask 237 1608 z20 z21 step20 (PivotSteps.append 4335 mask 272 1336 z21 z22 step21 (PivotSteps.append 4335 mask 327 1009 z22 z23 step22 (PivotSteps.append 4335 mask 433 576 z23 z24 step23 (PivotSteps.append 4335 mask 575 1 z24 z25 step24 lastStep)))))))))))))))))))))))))
end Friedland.Binary.Ex4335

namespace Friedland.Binary.Ex3584
def P : Array Point := #[(13836,25248,49674),(14586,27563,2654),(4243,63273,33507),(7962,26538,60178),(12842,54386,19878),(15857,31235,23466),(9559,58436,59515),(3579,33076,9128),(4618,9159,49533),(1554,40526,52390),(4105,64702,59622),(8726,64408,46215),(13275,39447,59125),(2408,20326,6473),(11958,4833,58907),(13935,44826,21640),(7736,36688,6600),(5797,28454,20723),(10009,41971,59836),(3351,63348,36211),(7816,29013,56709),(8542,17072,4082),(13190,60193,35960),(15008,921,6113),(11792,55057,26138),(11637,54058,51449),(10948,40978,75),(10026,32348,54268),(14215,21833,15985),(11965,21313,46114),(14262,4128,12522),(15025,37193,14530),(3910,52649,63409),(2335,52638,35586),(7340,5978,5273),(16273,20976,57350),(8323,65404,61135),(8017,7148,19756),(9032,19077,46306),(2045,35878,21808),(13345,60441,35409),(3330,63167,52392),(9883,35864,38511),(4713,29163,6006),(9770,52294,25225),(5195,37726,15867),(4757,12051,12412),(13459,12238,2161),(10040,64311,43035),(4261,31230,4528),(1472,44481,49651),(2134,57461,9801),(15129,2533,55212),(1315,58863,45831),(15124,54353,35429),(11199,25644,54911),(11556,34379,18064),(8550,53191,15434),(13918,14104,58658),(11133,38654,54085),(15561,27488,37991),(4510,29529,32287),(10818,42022,65291),(11473,60093,64387),(12998,23421,5399),(5314,40160,7560),(7970,38475,41298),(5494,55384,12477),(3982,1063,47939),(4441,7677,46225),(3613,24384,52074),(2794,21794,27927),(13368,4076,6594),(12831,9592,56055),(11431,14338,2965),(13388,37609,41564),(14910,61376,35010),(9866,44604,4850),(438,8156,41616),(3089,39737,54401),(9437,7845,25639),(1500,24258,54647)]
def ops : ℕ := 0x1fffffffffe0000020008006005003001c014008004802c02200c008003802800d009005c01ffff00a806802601600c007003a02000f008803201f011806c0420240137ffc05002501380b405202b01500b005e02e01a00c806003301880d406c03801b80e807603901e80f007e041fff810007c04202381100860460228128096049026813009004efff813c0a005102981480a805502b015c0b405802c816c0ba05e02e017c0c006303081900ce06203281980d006a03481b3ffe06b03681bc0dc07203881cc0e807503801d80ee07803c81e80f807f03efffc0f607e040020c1020840410214110086044822811608d047023c12208c043824c124097048025012a09904b0260137fff04d027413e09e05202881400a7050829814a0a3fff82a41540ad05602b81560b105402c02060b408082cc200102084841020a106086042020e10a088843822010f08582cbffe11208c044c21a11508a046822c11c08b846423a11b08f0487ffe120091847c24412609204a425a128095049424e12c09584c425c12f09984c826013509a04e427013609b84e82780b6fff84fc27c13b09e85042801420a6051028c1450a4850c28e14afff852029614d0a7054029e1510a985482aa1560ad05502b215c0ab85602b615d0af85802c41640b0858c2bc1650b382d42cc1690b405abffe16c0b585b42dc16f0b805cc2e21720ba05d42ec178fff85ec2ee1790be05e82fa17e0c006083021830bf86143081860c3862431418c0c4062c31a18f0c706503220b9fff86483201930ca86583361970cc86683461980cf067433e1a00d0868bffe1a40d286983541a80d386ac35c1b10d486b43601b30d906d44001ac0db06e436820710188044082020db82dc40a2061047ffc41620c105083442020e104884441e212109885842821910b8863ffe21510d887043421e10e887c440222111888444e22f112889845622411688a045222a11608c03700b81197ffc46223411988b847423511b88d847223811d88f447c23f1207ffc4782431220904484246123892048a24c125092449c24d125894c4a024f12a09544a225612909604ae25d0dd02ebffe25c12d89644c025a12f89844c425e132898c4c826613389a44d1fff13509ac4d826d13709bc4ec27413809c44e427313b89f84f227513c09ec4fe27a14209f04fa2801410a0c37a0bdfff8a145022861448a1c5162881450a3051a28f1470a4c5222951490a4052ffff14b0a6052829914d8a8053429d14f0a7c5422a61518a945482a71598a885542a81548ab45562ac0dd82efffe2b01588ab856c3001590ad45762b715a0ae05722bd15d0c046043031820c1c60bfff1840c1861230a1858c3061a30e1878c406223121898c5063231718c0c5463431618d8abc35e0af18e0c77ffe31f18f0c806423231910c986503271958c9464832afff8ca46583301968cb866632f1988cd066c33219b8cd467233819d0cec67a33c19f0d0467e3461a00d086882bc0de02f3ffe3431a28d1c69c3481a58d2869234d1a78d406a234c1aa0d4bffe3531aa8d586b83591ab8d686b035b1af8d746bc3601b20d846c63621b38d986ca36c1b40da86d23741b58af837c0be1b68db86dffff1b80dc46e43791bb0dcc6ea37a1bb8dec6f037dfff8e0c6f837e1c08e106fe3801c10e2471a3851c38e207183861c58e4071c3911c50e3c7263941c90e5c7302c00e0030072a3961ccfffc73a39b1cd0e7c7403a11cf0e947483a31d30e88751fff1d38ea47543ab1d68eb075e3ae1d80ec47663b21da8ee076c3bb1da0ee48003b72008ee88044031e00b043820c1fff90188084092061028810405203902c81c40d2079044828410fff904882a417209906082c41920d106c83a41e20e107c840421211109c84642621210a484a42821510b877a2c20e1030bffe42b21610c485a42f21910cc86a43421d10d886043721c10f7ffe43f21c910888043b22090f088643e222111488c447224112889a44922591448a044c227115489e4521e08b0c3860c3229fffc8ac45722a11688b045922f116c8c045c22f91888cc4612327ffc8ba465233918c8d046d23511a48d846b23791b88e247023991c88ec47423a91dc8f047923d11f87782c50e28317ffe47c23f91ec90047d243120490a482242121c91048a2419224921fff246924491649224a924c92848c24b125c93049a24c926c93c49f25312849404a225192949504a71e10b1838c0c6fff92909564aa25492b495e4ae25892b09604b225992d49704b9fff92d89744bc25d92d0a064b725e92f89844c02801314a025092811410a0a506283943ca14508285930478a2c70e3831fffe50d2881444a2451328a1438a2c50c28b9468a3651928c1470a3a51ffff9478a405212919490a4a5262949488a2a52729714a8a5053129614c0a5652d29914cca684c41e20b103880c429b14efffe52f29a94e4a7053729d14f4a7853f2a01508a7c544fff9504a905452a3150ca925472a59534a9454c2a89538a9e5532a91540aa85562aa955cab45582ac93187862c80e40320ab9fff2ad9578aba5602af9590ac45612b19598ace5652b495a3ffe56a2b595b0ada56e2b795c0ae25742b995c8af45752bc15ecafc5772bb15e4afa57f2be1600b0a4c31e30b243920c9fff9604b085872c41608b065862c49630b1458b2c79634b2058e2ca7ffcb245932cb9644b2c5952cf1664b3659d2cf9684b305a32d11690b405a82d29698b585ad2d5931c78e2d10e88347ffe3c92d396a8b5c5a92d796c4b645b02da16d4b665b72db16e3ffe5ba2dd96e477c5c12df1804b786022e39710c00603302181cc0a606304182cc1260a3061838b7a4c91e80b403a00d0fff9844c1e6103069854c2c6173099848c3a61430c1868c38619fff9878c3661f3109888c406233131890c4a62731418b0c5262b31798a8c5c63031698ccc626322e193207a22d20e9034bffe63431a98d8c7263731d18f0c7a63b31f1914c8063832198fcc846473209913ffe64a3231924c96648326193cca064e3289934ca465332a1954cac65732c1968b7e4bf1df8afc37e0bf32d997fffe6593309970cba65e331198ccce6663341990cc0665fff99a4cd666a33619d8cde66e33699c8ce267033999d4ce867833b99e4cf667d33d19f0cfc6802e113407a42d70eb835fffe68133f9a08d066863421a14d186893441a28d1a6873459a3bffe6913481a48d1e69534b1a50d3069734c9a6cd3469334f9a74d3c6a03509a88d466a63539a90b804d11eb0b583ac0d62e29a94d55fff3559aa0d526ae3561abcd5a6b03591ad8d686b12e47ffcba26b335c9ad4b346bc35b9aecd706be35e9ae8d8870035f9b00d826c23809c08e066c82e4932c7902cb0e5832fffe4d22e31c10d8e7063841c14e0e7093859c28e1c70c3869c43ffe4d62e81c48e2a70f3899c60e2271638b9c50e3271b38d1c74e387203919c78e4271f3921b14ba84d41ea0b503a80d43931ca0e52722fff9cb0e4a7303969cace4e72e3989ca8e6872f3999ccbffe73539c1cd8e7473739d9ce4e8273c3a01cf4e7c73f3a19d10e8474a3a39d18e986c32eb93607b02d80ec0360e90749fff9d14ea27523a71d40e9e74d3aa1d2ceaa7533ab1d5ceb2758fff9d70eba75e3ad1d6cec075f3b11d8cec87613b39d94ed27683b61dacecc7703b51b44ba44d51ea8b543aa0d53b79db7ffe7723b71dccee27763ba1de0efe7753bb9de4ef677efff9de8efa77c3c01e08f027843c49e0cf0a7863c39e20f1678c3c71e3cf147913c81e48f266c62ee13707ae2dc0ee0370f29fff3cc1e54f2c7973cd9e64f3479f3ce9e78f427a23d29e83ffe7a33d39e90f507a63d51ea4f567ae3d61ebcf5a7b03d89ec8f667bb3db9ed0f6a7b93db1b4cba64d31e98b4c3a60d33681ef0f71fff3de9ee8f827c43e01f14f847c83e39f0cf8c7c93e8fffcd928024001f41002804401a01900a807404202501480c406a04101680e408a03cfa46d22ea936c7b62db0ed836fffe812409a05d02881840ca06902a81e40b207103682240fa077ffe820410a08d0488264142095052827415a0b905482f41620b506483041a20e506c8353e99b50bac4d71ed0b683b40dafff9238f1a831419a0dd07083d41d20ed08283c422a10108483efff9f5508684741fa11109a48f423212509084a425a13109e84e42821450a485342b215cfa86d62ec13747b82dd0ee8377ffe85442aa1650ba85842d216d0bc85c430a18d0c08624332193ffe85f432a19d0d286843521b50dc86b43621c10de872439a1c50ea87443c21d90ee87a3e51b28b944ca1e50b283940ca43cfffd0f887d43da1fd0fc88144022151068824422219110889fffa22912488c443a24111c88b446a23d12a89344b224513089944ba27d13489444da274fac6d82ed13847c22e10f08387ffe89e451a2991428a0451229114a8a9453a2a11548ae455a2b115bfff457a2c51608b245a22cd16a8b645e22e116e8bd45ca2e91768c0460a2f91848c43ec1b54bb24d91ec8b643b20d9365fffd17e8c3463a4012028c8482242d20490548324212189074649b65213fff468a40d21a90a487244922290f489a44122a91648ca45d23691848a2314f966ce2e713387962ce0e7033bffe91a48e24751a892048f248524491f491a49924a92749224abffe8d0494a4b5258928497a4ad25c93049924cd26893549b24dd27293d498a4e92708d23eb9b5cbba4e21ee8b883c40e2fffa4ed2789424a0a4f927e9404a2a51d2869444a4251929494b4a6fffd29294e4a8253129e9524a8a5592aa9534aca5612ae95d4af256d2c49544ae2358fb26db2ed93807c02e00f003812b49614b3fffd2c69604afa5952c89694b325a92d096c4b5a5b52dc96f4b87ffd2e49714b9a5d12ea9764bba5f12f09794bd25f52fc97b4bfa6013028c63e61b30b984cc1e60b303980ccfffa6213066da4c126253089854c3261d31698a4c6264531c98dfff9b8131e9944cc264d3329924c8265532c9974cea66933c9a04cfa6853449a34d22368fb46dc2f093907c42e40f20393ffe9a54d3a6993529ac4d526c13509ad4daa6d13649b34d8a6dbffe9ab4dba6ed3709bd4dca6f13829c04dd27093869be4e227193929c54e3a7213948d83ee9b74bbc4da1ef0b783bc0de4e5a73bffe4de4e8a7413aa9d3502a80940ea00500a82d4069d4fffa765408a06504282893aa10504a83141ca0d509284542aa1350b2851430a174e9234cfb66de2f1938c7c62e30f1838d1988cefffa864b96a1a50da879438a2150ea88144aa2351128911b65e046afffd44ca29513a8a1456a31519a8c945aa2c51728d1454a3951828d53988ca3e69b34b9a4cd1e68b3439a0cdfff8f90fc09d651b28e9480a3751c28ed478a43520a90947aa443ee7ffd47c3ce523a76148ca48522a925494a4b526294549ca50526a949622a554ed2384fc26e12f113947ca2e50f283951b28dcfffa94d4a8a5652ba9654b0a5e52ea9694c2a5b52e29911c1fff46ea98d4c0a62532a9994d0a6953529b14cea6b53729b54e2a7053aa9cd3b68e23ef1b88bc84e61f30b983cc0e6fffa9c8bcca7453e29ed4ec9d753bac414f0a79589ac51624b202f2fffd3caa7d53f2a014f4a81541aa09508a88543aa15512a86545ac5d62aa8a4f0238cfc66e42f3939c7ce2e70f3839d518a8d5482a3952aa92548aa51527fff54c2c8952ca99550ac5bffeaa054baa69536a9d5512a8d552aa4558ad0154aaa658c2ac1566c01591aac93c48f03f29b94be04f01f80bc03e00f0fffa6b93b8aa755b2ae1576b075802ad5606b01585ac0960ab08fffab016089cd584a6bd61cb2158cac19652b1b5982c29822c0258d2c79654ab74f923c8fe06f02f913c87e42f20f903c8fe5fff5922c9564cb27595acc5650b3359a2cc9672b36688acd7ffeb3759d1f39670b3b5a22d4167cb425a0b109686b47608301168ab555a8ab413e28e43f21bc4be24f11f88bc43e20f15a32a79691fff4cdad2569cb4b5a9ad49824b545ab2d69a02b595ac278d6aeabc5b0ad6fffeb655b02d89828b4a5c03481a20d03698b1016e0a9c4ce2270f3869c2ce127073829c0ce0273ffe6e646baad16c6b6455d2dc96ccb5e5b43411a42c056a0b403ffe6e346f2ae55a2b755ba2dc56e6b90609b00da64d226893409a84c005d02b053c88f13fa1bc8be84f41fa0bd03e80f44f32b0982ab76fffb061840ad360bade1844d14689b549aa2d304f87ffd6f2ac35bd2aa16f6c165c1b019882d4369a348da2ad056a9b08d702ad74f0a394fd26e72f493a47d22e90f483a7ffeb2e4659f9970ab845c12e4580eb88612308584cc43628b110fe3fff5c4a3356d2b875caae4d84ac50604311584ec2a60d3029a8ac525d12b113d48e63f11ba4bd44ea1f50ba83d40eafffada8fcead25b5ae4970cb8a5b3ae6174ab995d1ae91742ba6fff9fa95acba95d82ea1728b8f5bf2dbd6beb4f59facbd63eb0f692314d764ac64f9a3ccfe66f32f993cc7e62f30f983cfffead462a2ddd72cc56630279d8aac62692b5d18c2d726aab503ffe9e96142b89784c3263231c988cc826aa3519a66d2668b3419aeaca25e92b613e88f53fa9bd0bea4f51fa8bd43ea0f55567ffd57aae35cbb0cd734c30618b1998e0c65631b249922c905557ffd5aabae55f3285768c81639b1a18b0c4861a30ad836c0b6b8b24d770ada4f423a0fd06e82f413a07d02e80f403a11e8bb55d57ffd876c3a5d8b0e186ec3661ab11d894cc2660b12fffe8e75e1af4574ec7164ab20d8e8c6a62d3131878c2c60e3031ae6cc35d9ab1d3ec8f63fb1bd8bec4f61fb0bd83ec0f637afffd5baac85b72e6d8d8c5762db4d9aecd446c1b609b02d50fff9ba955cae15db3221950bc16bc3261ab0d4869c34a1a30d086c2b3217a6adc4fc23e0ff06f82fc13e07f02f80fc03e3ffebc0642321578ac8a64035a18ead566b2b591ac6d626b0b581756c6b63b7ffd75ec8664b3601aeeca06abb51da6ed2768bb41daccc9b5cfab2539e8cf3e79b3cb9e4cf1e78b3c39e0cf5bfae395c1fff5c5aef9772bd85ebaf597aabd45f1af897c2bd05667ffd7b4bc85de2eb1738b8c5be2db16b8b4c59e2cb1638b0c6c431e17d0ae84f623a4fd86ec2f613b07d82ec0f603b3ffe8ec555ae7978cc876463661b0ed866cab611b26d926c8b643ffe8ea572aee97c0cc0652b625ae0d696acb525a6ad2968cb425b2ec8b5e3aab53ea8fb3fd9becbf64fb1fd8bec3f60fbfffab29928ca363d3269af2da86ca3699b4ada46d1b689b42da0fffb1718f8ac564e3315b2cd8a6bd35a9ab4d4a69cb4a9a34d0a6d532997caae64fe23f0ff86fc2fe13f07f82fc0fe03f3ffe7be4dfb2b1956caa5dbb2e18cecb665ab2d1966cb2658b2c3ffebc44eeb318f7eca764bb2258eec6962cb125872c2960cb025acecb75f32b913ee8f73fb9bdcbee4f71fb8bdc3ee0f7fffab7959aafc56cab9d5d2af857babd95eaaf4579abc95e2af0fffaba95b6acf55faabd53ea8f53fa9bd4bea4f51fa8bd43ea0f69d32e9792af94fca3e4ff26f92fc93e47f22f90fc83e7ffe9de5ecb3718f6cda63cb3619aecd666ab3519a6cd2668b3413f6be4fffb311978ca464eb2358fac6d62eb13587ac2d60eb035b32cdb5efab7d3be8df3ef9b7cbbe4df1ef8b7c3be0df5e5af2bffebdc5edaf797d2bf85fbafd97eabf45f9afc97e2bf0fffaf9d7babcd5deaeb573ab8d5beadb56bab4d59eacb563ab0d6d3b31d7f4afa4fd23e8ff46fa2fd13e87f42fa0fd03ebffecbd6653331996d9a6ecb761baedd66eab751ba6dd26e8b743ffeca966cb265972da96ceb635afad6d6aeb535a7ad2d68eb435bbacc95fcabf53fa8fd3fe9bf4bfa4fd1fe8bf43fa0fd5e7fffdb9abcc565b729b92dc86e3b719b8adc46e1b709b82dc05fe7ffdbb8ace5e736b1b38d8c6be35b1ab8d4c69e34b1a38d0c6e633357d8aec4f723b8fdc6ee2f713b87dc2ee0f703b95f7fff6feb7f17f6dda6fcb7e1beedf66fab7d1be6df26f8b7c3ffeaee6ef37397d4dae6cf3639afcd6e6af3539a7cd2e68f3439bf4cdd5feabf93fc8fe3ff1bf8bfc4fe1ff0bf83fc0fefffafb995acec65db3a99d2ce8673b3999cace4671b3899c2ce05ff7ffd9bccce65f32b993cc8e63f31b98bcc4e61f30b983cc0e6d6b3b57daaed4f6a3b4fda6ed2f693b47da2ed0f683b7ffecfe67eb3f19f6cfa67cb3e19eecf667ab3d19e6cf2678b3c3ffecee66fb33d97ecaf64fb23d8fec6f62fb13d87ec2f60fb03dbfccff5ffabfd3fe8ff3ff9bfcbfe4ff1ff8bfc3fe0ff5dfb6f9b7adbcfffb6e9b72db86dbb6d9b6adb46d9b6c9b62db06fdfffdbb6dcb5ddb6adb36d8b6bdb5adab6d4b69db4ada36d0b6ddb3ad7d6aeb4f5a3acfd66eb2f593ac7d62eb0f583afffedee6f6b7b1bd6dea6f4b7a1bcede66f2b791bc6de26f0b781bfffff6efb73db7edaf6cfb63dafed6f6afb53da7ed2f68fb43dbdecef5f7abbd3de8ef3f79bbcbde4ef1f78bbc3de0ef
open Friedland.Binary.PivotSteps
def mask := geometric 3584 3772
def z0 : State := (groupRows 3584 46 (row 14 16 16 P) 82 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3584 mask 140 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3584 mask 140 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3584 mask 145 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3584 mask 145 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3584 mask 152 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3584 mask 152 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3584 mask 159 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3584 mask 159 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3584 mask 167 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3584 mask 167 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3584 mask 176 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3584 mask 176 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3584 mask 187 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3584 mask 187 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3584 mask 200 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3584 mask 200 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3584 mask 217 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3584 mask 217 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3584 mask 238 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3584 mask 238 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3584 mask 267 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3584 mask 267 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 3584 mask 309 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 3584 mask 309 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 3584 mask 378 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 3584 mask 378 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 3584 mask 519 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 3584 mask 519 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 3584 mask 494 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 3584 mask 494 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3584 mask 1 z15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 16 16 82 P 3749 ops=true :=
  PivotSteps.verify_of_pass 14 16 16 82 P 3749 ops (by decide) (by decide)
    (PivotSteps.append 3584 mask 140 3609 z0 z1 step0 (PivotSteps.append 3584 mask 145 3464 z1 z2 step1 (PivotSteps.append 3584 mask 152 3312 z2 z3 step2 (PivotSteps.append 3584 mask 159 3153 z3 z4 step3 (PivotSteps.append 3584 mask 167 2986 z4 z5 step4 (PivotSteps.append 3584 mask 176 2810 z5 z6 step5 (PivotSteps.append 3584 mask 187 2623 z6 z7 step6 (PivotSteps.append 3584 mask 200 2423 z7 z8 step7 (PivotSteps.append 3584 mask 217 2206 z8 z9 step8 (PivotSteps.append 3584 mask 238 1968 z9 z10 step9 (PivotSteps.append 3584 mask 267 1701 z10 z11 step10 (PivotSteps.append 3584 mask 309 1392 z11 z12 step11 (PivotSteps.append 3584 mask 378 1014 z12 z13 step12 (PivotSteps.append 3584 mask 519 495 z13 z14 step13 (PivotSteps.append 3584 mask 494 1 z14 z15 step14 lastStep)))))))))))))))
end Friedland.Binary.Ex3584

namespace Friedland.Binary.Ex2744
def P : Array Point := #[(13836,6312,12419),(14586,6891,664),(4243,15819,8377),(7962,6635,15045),(12842,13597,4970),(15857,7809,5867),(9559,14609,14879),(3579,8269,2282),(4618,2290,12384),(1554,10132,13098),(4105,16176,14906),(8726,16102,11554),(13275,9862,14782),(2408,5082,1619),(11958,1209,14727),(13935,11207,5410),(7736,9172,1650),(5797,7114,5181),(10009,10493,14959),(3351,15837,9053),(7816,7254,14178),(8542,4268,1021),(13190,15049,8990),(15008,231,1529),(11792,13765,6535),(11637,13515,12863),(10948,10245,19),(10026,8087,13567),(14215,5459,3997),(11965,5329,11529),(14262,1032,3131),(15025,9299,3633),(3910,13163,15853),(2335,13160,8897),(7340,1495,1319),(16273,5244,14338),(8323,16351,15284),(8017,1787,4939),(9032,4770,11577),(2045,8970,5452),(13345,15111,8853),(3330,15792,13098),(9883,8966,9628),(4713,7291,1502),(9770,13074,6307),(5195,9432,3967),(4757,3013,3103),(13459,3060,541),(10040,16078,10759),(4261,7808,1132),(1472,11121,12413),(2134,14366,2451),(15129,634,13803),(1315,14716,11458),(15124,13589,8858),(11199,6411,13728),(11556,8595,4516),(8550,13298,3859),(13918,3526,14665),(11133,9664,13522),(15561,6872,9498),(4510,7383,8072),(10818,10506,16323),(11473,15024,16097),(12998,5856,1350),(5314,10040,1890),(7970,9619,10325),(5494,13846,3120),(3982,266,11985)]
def ops : ℕ := 0xa0010017ffc0060070030010014008004803001c00b006803c020013009005002e015008806003401c00b0067ffe01e00e808004401b00f80840460260128093ffe02901600a804e02801680b806002b01900c406603501c80d007602f01b00e006e03a01e80f807e03c0200107ffe04302201140840470230120096049025013c09c04cfff814009a05102901500aa05602d015c0a605802c81700b605e02e817c0c0061031018c0ca06403301a80d206703401c00dbfff03581bc0dc07103901cc0e807c03a81dbffe07703c01e40fc07a03d82000fa08103f82081880c5064031818e0c9065033c19a0ce06583441a00d506602101a40d306a7ffc1ac0d706e03601b20da06e83781b60df0707ffc1c20e507103901d00e707183981d20ec07683a81e80eb07703c01de0f307883c81ec0f507c83dc1f4085fff83e01f60fc07e84001fc10207f840c2081060828407ffe107084042421410b086043421c111089844021e11208a045422c11808b846c23211f08e846823c12008e021fffe121091848824a124093049c25812809484b825412bfff84bc26212d09a04dc26413309a84d827213a09d84e027813e0a104f42821430a2850027e1480a4851828808a0c4fffc31014b0a7063031418e0c5864031a18f0c9864832bfff0cb064433019a0ca065c3381990cd867433e1a10d006783441a30d2869034e1a80d486983561ad0a5021bffe1aa0d606c03661af0d706c43641b50db86e03681b60dd7ffc3721be0de86ec37e1bc0e007043841c50e2070c3941c70e407243961c60e7873039a1d00e987382a408efff87483a21d50ea07583ae1d80ef07683b21dc0f00787ffe1db0f107743c61e60ef87943ce1e40f407a83d21ec0f587b43ec1ef0f807b83e21f20fc07d43e61f90a3820fffe1fa0fd87f43ee1fe10007f03fe20310108104022061040817ffe209103882841c20b107883049a212106885849c24c12889504a4256127894c4aa25012e08502a008c12b8963ffe25912d096c4c025e13189744be2611310993ffe26613389a04ca26913589a84d826d13809c84dc26f13889d04e627513b89e04f227a13d89d85002180aa02404fbfff14089f050427f13f0a0c50a2841430a20516289fff8a285182871488a3c53228d1480a385302931490a5052a29714d0a7452c29c14d8a7853e2a015088542a208dfff8a885462a71520a9854a2a91550aa05622ae1560aac55bfff1580ac855e2b41598ad856a2b915b8aec5742bc1600b085822bd15f0b0c5882bf1630b145902190aa8247ffe2c91650b345982ce1638b3c5962d11680b485ba2d8fff8b4c5b231016b0c4862231418e0c5862a31a18b8c6463031b1898c7863e32018e8c9864632216a0840298088fff8c946423241948c9c6583281950cb465632e1978ccbffe3301988ccc66833719a8ce066c33919e8cf067c33b19f8d046743431a10d106803451a40d1c5b421c0ac0253ffe3461a48d2869834d1a70d2c69e3521a80d446a63541ac8d546ae356fff8d606b435e1ae0d6c6ba3601af8d846c43631b38d906cc36c1b50da06d236b16a884429a0891b78ddfffe3651b70db46e63721ba0de06ea3761bd0defffe3791bf0dfc7003811c18e107043851c48e1870e38a1c70e2071638c1c68e4471e3901ca8e5c5b62170a9823fffe3931c90e587323941cc0e6873839d1d00f507aa3d9fff8e787ac3d71ee8f607b43de1ed8f707be3e01f10f8c7c23e51f20f987d03e71f48fac7de3a216e08682ac0921f68fc07ddfff1f50fcc7d83f41f88fc87ea3f61fc0fe87effff1fc8fec7fa3fc1ff90208003fe201100c8024052021018812407205103081640d2070e7c5bc21b0ab824fffe3a1209103c820415208905083241820b905883441bfff8e8c83c41320e907c84241c2121088840426214909484e42321510a085642c21690c085e3aa16f88882bc09a21710c8862434fff90e886a43621990dc87243821d90f087c43dfff90fc882443222111488c4422259124890447225113089e45222891348a844e2280e945c021d0ac82548ac455fff915c8b045322c91688b645e23111708ba464230118fffe468230926093449b24c919493849e24f92749404a125192989444a725212a08cc3ac17408902c009c25292abffe4ac25492ac95c4ad25992c495e4b025a12cbffe4b525b92d89744b825d92f097a4be25c930097e4c1261931098e4c626113289984c82338eb45cc2250b08274997fff26293349a24ce264933c9a44d426a93409a64d6fff935c9b24d826d13709b64e026f137c9c24dd271138c9d04e4272939c9cc4eb27613a88be39b16b884c29e08b27993a49dffff27693c89f64ee27893d09ea4f627813dc9f1fff27e13e49f44fe27f94009fa502280940ca0e5052831420a1250d2859438a145102370eb85d42260b1027bffe50c2879454a225132891458a2851728c1464a3451dfff947ca3652028f148ca4252228e1490a4a52929614a8a4c55c2af9574ac05652af14ac8de3a4173888c2be09bfff8dc0ac45612b3958cad05662b49590ad656c2b715abffffff2b795b4ae45702b88dc4ae65742bd95d8aee57a2ba95e0af3fff2be95f0afe5282380eac5d22290b28287ffe5802bf1604b045832c41618b0858b2c29628b18589fff961cb1a58e2c79640b225922ca1654b265972cb1664b3a59b2cc1670b345a02cf14c88ea3b217688a82cc0a22cffffcb425a22d3968cb4c5a92d29690b505ac2d696abffe5ab2d716bcb605b12db16ccb6a5b82da16dcb7a5b22dc96e8b765bf2de16f8b825332390ec45de22b0b3828fffe5c02e1170cb885c52e39718b925cb2e71728b985cd2e7fffcba25d32ea1754ba45d02eb175cbb25da2ec1770bbc5db2ef9774bc05e22f194dc8e63af175889c2c609f296fffcbc25e42f297a0bd85ea2f797a4c465eb2f717d8bda5272fbfffcc426202f81894c44624313189cc5062e31498a8c5662c31898bcbe25302360ea05c22200ae0263ffe62d31a18c0c7263231998d8c6a63731c18e8c7a63cfff98fcc7664032118f8c866413231910c8a6473249b98c986483251948c9c64d2fd14d88e83b017608a02c80a0fff994cc9e64b3281950ca265532c195ccb265d32b1968cb9fff32f197ccc065b330998ccc86653311998cd266833399a8cd666c33699b8bf053423b8ed45dc22d0b48294cde6713397ffcce667733a99d8ce067a33a19eccfa67c33c99e0cfffff33f1a0cd006813431a1cd086823441a28d1a6893429a2cd1e68e2f914b88d43a617108782b4096fff9a40d245383489a50d2669734a9a6cd3469834c9a5bffe53534f1a90d3a69c34f9a80d446a13519aa0d4c6a53549a9cd606b13561ab4bf653e2388ed85e222e0b5029bffe6aa3559ac8d5c6bb3741b9cdc86ba3729bacdd46f0fff9ba4dda6ee37a1bc8dd86f337a9bc4dde6fa37b9be0dec6fb37e1be4dfc6b32fe14e88f03b417808b02d00a43801c0bffe3b337e9bfce067073809c10e0c7053841c27ffe70a3871c30e1670d1be9c3ce2471338a1c40e2271538b1c64e3071738d1b08bf253923b0ee45ea2310b682a4d5e6b8fff9c6c8d271d38e1c78e4471f3929c8ce4272036011e4d7bfff3949c90e4c72c3941cace5472e3939cb4e6072f3989cdce666b42f994bc8d63a7171887c2b6097fff8bc8bfa73839b1cd4e7273239d9ce8e7873439e9d08bfdfff39f8b90e7c7403a19d10e827463a51d14e8e7483a49d30ea274b3a69af0c0054023e0ee05e82300b602a0d7e6c3fff9d4cea474e3ab9d60eaa7593ad9d50eba75635b7ffcd8a75a3ae1d78ec87623b19d98ed075f3b29da4ece76c3b51dacee26c130094ec8fa3ba17b08c82dc0aafff9db88f47703b69dc8ee87733ba9dd8ef07773bd1de48fdfff3be1df8efe7803c21e08f527ab3d41f10f0a7ae3d61e0cf547b03c09b10c045422408ef45f22350b882b4f5a7af3db1ec8f6e7b33d89ee0f73fff3dd1ef4f767b4fff9ef8f787bf3e01f04f8e7c23e29f24f8c7c83e51f2cf987cd3e71f48f186d7302153c9163c718188fc2f60b7fff9d80f0e7cf3e81f4cfac7de3ea9f60fa87d93f021b3ffe7d73ed1decfb87613ee9f84fb67e23f21f98fc67e73f41f94fd27f03c41b24bfe53c23f8eec5ee2330b782acc27fff3f51fb8fd87eb3f79fc4fea7f43f91fccff0930fff9fdcff25f43fb1ff0ff47fe3fea004ffe80043d21b9004803436a020f1a6c830314f49003bc17c08d02e00ac402201500dfff3a7a01d01880b407202901e87c40821f5022786409a065024815fffa03503081644ba2250f687340d24c91108143a81a30b905042200df05701f409801b3ffe54435f206d03882640ea0a505487e413a1bd406871fff9504d8c81f41421c105a875415a1c90e888143fa0b10f088a44b20d0f1c6ca30a150c9183c818209002f80b83c820b9104880fffa20d10c842445a23112288d44727d0f39fff44c20d511e81e44822691288b24a6280940a9f650f22911328433c79b2cc165452418efc5f62370b982bfffe89c35a982113c8a244ea26d1668a645aa53926294d303fffd14e6b7452a2a913e8a845b24d116894f45ba2e142295e45da0d8f286cc302951c9083c017e08e02e80b0fffa2acc12830456a2b11808c3454a3811728ba4622353ffe60c422233d1828dc467230917c8b1451a25510e8794fba5a119082f3cd1b58c2454e2450f1860423e0bd02dbffe845463a34518a9334691e451aa95a51ea8112b8a10fff9e4d26c83847125012a09694b5a5a9440a1450327d54789864752120f366d930a954091a3c918289042fa0b94117ffd062847466a3411b696e46325b12ec9944ada5dd041fff42523590648d346f237d2ba9704b0254926a93850fa64d1ba8463c91b38c145462410ef85f42360b902b8db08e3472fffd28e94647425112869424a0a6f927e93efff9b351d28ec470a64932a9844bc25c92c49544a424e94769a0475a0e4f3a6da30b154891c3ca18309082fc0ba2a8fffd09a83a458235d2ac9514aaa7e1424a3e524a923ffe54841221451dc98a4d323c148099851228594109fa525270921084c3d01b70c305542480f306102440c002f3ffe8f84b6a6151f298c4c3a8c92f4a30517a8b945aa2c47224e52f3fff476a58d336a2151fa5c5444a15503a7e546298847da0ecefa6b92fa94c48da3a917288842ba09945fa3310a1fff464a3d91e290c485a429212916483a41907dfff48723f91e88e646c23291788ae450224910887652725f12348563cb1b3cc1c54a2430f085fc23a0bb02cbffe6d2410a3691f89894c7297149aa4c525a9614aea56fff9b410a68f248a26f1346a4f51d28cd44aa13504a7ed4b298d47ea08cf3c6df30d955c9263cf185891c3060bffffa0f132c9a14bf2669482a6a52da9a14cea66532a993ffe9644c020dd3389bd52d2941484a34513285d4149fc536268922a8543d21b80c3855824a0f406182480c20303ffe5e63b7a6a93529a8477a6d12be9b24d8a6c135e9aefffa3e8f129c02f3a69132e98b4bda5bd2c29534a2a4dd4469b348c2148f3e6db30b954c91e3cb183890c2fe0bbfffa13907e868424a1550ae864431a1890c286042fa17bffe858425a10506682540ba024ff67ed3ef9f44f867b550c26d91fe8653d09b74c325552488f346122450c082f7ffe78a486a7512fe9d24bea74139e9ce4e6a7313969ca3d1a45fffe9bf4dc269533a98f4c0a5cd2ca9574a4a4ed4ba9d3489a13cf166c730194fc8f63b717988bc2d60a7480a403ffe910487a449236928493a49924a924491a48bffe919488a40d1ea8e746ca32d17a8af450a24d10a877534a7052548663d11b78c345562490f386142460c102fbffe9b94e2271938aa5e54aaa51526a92548aa4151ea8efffa69d3a29994daa9ad4c2a53522a8dd452a1b506a7fd5329c3494a1a4f4a6e130e956492a3d1186892430a0c1482fffd51690241eaa2150ea86542aa11506a82540aa01259fff54c2101208a6e5302949488a3651428694189fe545271d23c85a3cc1b50c2054c2440f1060023c0bc02d10cffff55aaad1256a96558aac155eaae556aab1556aaafffa171534a8c48e29c14c4a5452328e1454a1c50728015649d5496a1a8f4c6e230f156892c3d2187092830c0c2fffa4813569e24dba7813be9de4eea7713b69da4eca76125dfff4eb27213749ac4cf26413049744b3256129493c537a78d23e85b3cb9b4cc1e54b2438f0c5fe23b0bb82cfffe9f24f8a7c13de9ee4f6a7b13d69ea4f4a7a13ce9e6fffa7913ae9c94dda6b533e9914c1a5d52ce9594a5a4f556c9f3497a1acf4e6e330f956c92e3d3187892c30e0c347ba9f94faa7cfffa9e94f2a7853ba9d94eaa74539a9c9567fff54baa251e6a6d52fa945486a35513a8654169fd53da78523a8593ca9b44c1a5492428f045fa2390ba82c7ffeaa8553aa9954aaa4551aa89542aa054faa7953aa9c55bfffd536a8d53fa9c54c6a55523a8e5456a1d507a8055529e5490a174f326d530895349123c518088f42f20b5
open Friedland.Binary.PivotSteps
def mask := geometric 2744 2898
def z0 : State := (groupRows 2744 42 (row 14 14 14 P) 69 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 2744 mask 239 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 2744 mask 239 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 2744 mask 261 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 2744 mask 261 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 2744 mask 290 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 2744 mask 290 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 2744 mask 330 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 2744 mask 330 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 2744 mask 392 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 2744 mask 392 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 2744 mask 504 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 2744 mask 504 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 2744 mask 797 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 2744 mask 797 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 2744 mask 70 z7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 14 14 69 P 2883 ops=true :=
  PivotSteps.verify_of_pass 14 14 14 69 P 2883 ops (by decide) (by decide)
    (PivotSteps.append 2744 mask 239 2644 z0 z1 step0 (PivotSteps.append 2744 mask 261 2383 z1 z2 step1 (PivotSteps.append 2744 mask 290 2093 z2 z3 step2 (PivotSteps.append 2744 mask 330 1763 z3 z4 step3 (PivotSteps.append 2744 mask 392 1371 z4 z5 step4 (PivotSteps.append 2744 mask 504 867 z5 z6 step5 (PivotSteps.append 2744 mask 797 70 z6 z7 step6 lastStep)))))))
end Friedland.Binary.Ex2744

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness4536 : BoundedSquare 14 18 :=
  LiftTwo.bounded 14 18 Ex4536.P 4726 Ex4536.ops (by decide) (by decide) Ex4536.check

theorem witness4335 : BoundedSquare 15 17 :=
  LiftTwo.bounded 15 17 Ex4335.P 4523 Ex4335.ops (by decide) (by decide) Ex4335.check

theorem witness3584 : BoundedSquare 14 16 :=
  LiftTwo.bounded 14 16 Ex3584.P 3749 Ex3584.ops (by decide) (by decide) Ex3584.check

theorem witness2744 : BoundedSquare 14 14 :=
  LiftTwo.bounded 14 14 Ex2744.P 2883 Ex2744.ops (by decide) (by decide) Ex2744.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H2_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness4536
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness4335
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3584
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2744
