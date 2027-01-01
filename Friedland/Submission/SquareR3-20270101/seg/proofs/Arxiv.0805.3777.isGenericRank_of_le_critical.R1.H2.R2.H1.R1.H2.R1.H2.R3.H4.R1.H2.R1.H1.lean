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
namespace Friedland.Binary.Ex5600
def P : Array Point := #[(13836,403959,794773),(14586,441002,42451),(4243,1012364,536111),(7962,424605,962839),(12842,870164,318047),(15857,499749,375442),(9559,934974,952226),(3579,529203,146040),(4618,146535,792519),(1554,648407,838235),(4105,1035217,953939),(8726,1030526,739427),(13275,631141,945990),(2408,325214,103561),(11958,77325,942501),(13935,717210,346237),(7736,587008,105593),(5797,455263,331557),(10009,671533,957362),(3351,1013561,579364),(7816,464198,907344),(8542,273146,65305),(13190,963081,575353),(15008,14724,97803),(11792,880900,418197),(11637,864913,823183),(10948,655639,1199),(10026,517554,868288),(14215,349318,255760),(11965,341002,737823),(14262,66044,200349),(15025,595079,232474),(3910,842369,1014540),(2335,842195,569367),(7340,95647,84354),(16273,335602,917596),(8323,1046450,978148),(8017,114356,316090),(9032,305231,740884),(2045,574034,348915),(13345,967049,566529),(3330,1010658,838261),(9883,573813,616162),(4713,466605,96084),(9770,836696,403599),(5195,603614,253868),(4757,192801,198592),(13459,195801,34575),(10040,1028968,688558),(4261,499679,72442),(1472,711694,794406),(2134,919361,156815),(15129,40519,883384),(1315,941803,733294),(15124,869648,566861),(11199,410304,878566),(11556,550056,289024),(8550,851055,246942),(13918,225655,938517),(11133,618452,865352),(15561,439798,607855),(4510,472450,516587),(10818,672344,1044653),(11473,961483,1030185),(12998,374728,86375),(5314,642550,120953),(7970,615593,660758),(5494,886129,199627),(3982,16997,767023),(4441,122825,739596),(3613,390134,833181),(2794,348690,446831),(13368,65214,105495),(12831,153468,896871),(11431,229401,47432),(13388,601743,665014),(14910,982013,560148),(9866,713650,77592),(438,130489,665846),(3089,635792,870409),(9437,125510,410213),(1500,388120,874350),(16065,121684,38160),(9921,22688,204044),(15746,1017845,193958),(11766,129914,502513),(3451,762478,839644),(1001,982484,712348),(374,570673,446294),(10168,106431,876508),(4259,73405,231557),(1180,678351,315686),(5740,457252,189078),(1001,528102,489823),(646,625460,105824),(11458,1036240,410283),(3267,272770,375973),(14818,767137,493058),(13736,946135,963099),(9336,177655,731589),(11021,213296,1013500),(12573,60871,826958),(11079,165894,886492),(2654,358941,555194),(4108,122907,625782),(15097,463800,697939),(2865,13846,494536),(11163,429817,943822)]
def ops : ℕ := 0x4000fff80180020050027ffc014009005800c018007004003c01c00d008004802601100a005c02a01600d006003201b00e007404201e00f8080046022012009404ffff014809805602801500b406002e01600bc06403401a80c407003301c80d806e03b01e010007a03afff810808203e01f8110086045024011c08c049025812809804d02981380aa04f02881400a805602b81600a4059fff81680bc05b02f81700ba06303081800c406603201a80ca06803381a40d606c0377ffc0da06f03801cc0ea07103b01d00e407703c81fc0f607803d01f00fa08203f020010a081043021c106088042022811208b046023fffe08d048823812a090049025812809b04b824c13409904c027013e09e05002741420a20527ffc14c0a505382a01540a905182b41560b005702b015e0b205882dc16a0b405982d81740b805e82f017c0c405c82fc1760c0fff83041840c5061831c18c0c8067032419a0ca065833019e0d106903401a80d306b7ffc1b20da06a836c1b80d806b83781be0dd07203801cc0e207183841ca0e707483a01d60ea07603bc1da0ee07883cc1e00f707a03dbffe0f207a83ec1f20f807f03f01f40fd08083fc208100081040c20a1060850420212107fff843421610c088043c224113088845822a11908b843823411e08d847023a11f08c048c244120090849024c125096064424e12dfff84a03201920c986543281980cb065c33619a0d1067433219f0ce06783401a10d2868c34c1a7fff86903521ab0d506b03501af0d686c03641b10d706d436c1b30da06dc3701b90dd86f43781ba0df070437e1c00e104abffe1c40e287183921c70e4070c3941cb0e687383981d10e787403a81d50e907603a61dbfff87583ae1de0ec87703ba1df0ed07883c21e00f2078c3ca1e70f307a03d21ec0f587a83da1ee0f807c43e41ef0f987d43e812ffff87e43ec1f80fb87e83f61fd0ff08003fe1fc1018808402204103081c41020c1028827ffe20a106882c42020e1078848426214108885842a21710c086843221b10e087843a21f1100894442222117089845222311604c7ffe227119089045422b11408c045a23111988bc46e23411b08d447223b11c08ebffe24011f08f047a23f1210904488245121891c48c248129092449624e127892849a25312809304a825512b09604ae25112d096c4b8132131fffc4b225e12f89844c026413309884ba26a13489944d626813709d04da267fff89c44de27213989c04ea26c13d89d84f027713d09e44fa27c1430a084fc28013f8a0450e2851448a0c51028a1420a2c51828f14684b8527fff1480a4852228e14b0a5c52829814c8a5453629a14e0a7853e29d1500a84547fff1510a9454e2a61548aa85502ab1588ab055a2b01578acc5642ae15b0ae056e2b515a0ae857a2bc15f0afc5823211610c88586133192fffc6483261900c9c6463291950ca065c32b1960cc065e3321988cb4668336fff8ce066e33519d0ccc67233b19e0cf867e33d1a18d006843441a40d186823451a50d2c69e3491a60d406a23471a68d386a635a16284d46a43571ab7ffc6a83581aa8d706b235b1af0d746c835f1b00d846c43631b28d9bffe3671b40da86d236b1b60db46e436e1b78dc46e03751b98ddc6f03791ba0dec6f837a1be8e006fe37e1c08e107043831c40dd8580130ffffffc70a3871c30e2c71238c1c78e3871a38a1c88e487283961cb8e4072a393ffffffc7343991ce8e6c7383981cf0e8474039f1d10e9074a3a31d40e9c74c3ab1d60ea475c3aa1d78ec47663b01da8eb47683b216204d076c3b7fff8ee07843b91dd0eec77c3bc1e00f0477e3bd1e18f1478e3c41e30f20795fff1e48f2c7983cd1e88f387a03cf1eb8f4c7a83d21ea8f587b23da1ec0f6c7b83de1ee8f847be3e01f18f947c43e81f38f9058e1371f37ffc7d23eb1f50fb07dc3ed1f90fbc7e23f01fa0fcc7ec3f71fa8fe07f23fafff8fec7f83fd1ff10008084011ff9014804403203902c80c408205103481240c208103882640f20a104882241520b106883041716404e083841bfff908483a419211908884041e20f909084c425216909c85042c21510bc85c429215fffc86643021c90c886243621a90e886e43b21e90e087e43c2201104884443222111c87c445224113488c44c225113c592139fff91388a645022911448a845522c92c48b04b2258115c9664b425a92dc96c4b925d12e097dfff25e92fc9784bb260930c98a4c026213289844c726313309904cb264933499e4d126713489a84d326a935c9ac45b16584ec9a1fff26c93609b64dc26f13749b44e0271137c9c24e427313949ce4e327513a7ffe4e827593b09da4f027793c49e44f427a93b89f04f927993f89ee4f627d13ec9f84ff27e9400a045052809424a0c503283915858c136fff9420a1450c2859448a085132869438a1e5102889460a2851628b9464a2a51afff9470a3a51b28f1484a4452028f948ca4852529394a0a5252a2961498a5a52b29714bca6053229c94c4a6853329b94d8a6a4601680503ffe53a29c14f0a7653e29e94fca825462a11500a865472a29510a925482a61537ffe54a2a7153ca965512a99540aa45552ab1550aae5582ac956cab455d2ae157cac25602b19588ac855e2b3159caca5692b4116859413a2b5fffcad456c2b695ccae05712b715c8aea5742bb95d8ade5792bc15ecafa57c2bd1600b03fff2c195fcb0457e2c21614b0e5862c91634b125882c71640b145942c59664b2658c2ca963cb225962cb9668b3045d16684f4b3859efff966cb3a5a32d2167cb405a22d29684b505a92d3169cb565aa2d716b3ffe5af2d816b4b665b12db16c8b705b42dd16dcb6a5bb2dc9708b785bd2df1704b7e5c02e19714b8c5c92e5171cb905cb2e6917859c13e2ea173fffe5cc2e71744ba05d22eb974cbaa5d62ed1760bb85dd2f1977cbbc5e12f01788bc85e52f47ffcbce5e62f497a8c806443219904c8e6463211920c9264b3251930c9a645327193ccb265432a994cbb244915c84a4ca465132b1943ffe65732c1974cb465c32f996ccc266032f1994cc46633339998cd066b3327ffccd266a33699b8cd867633799c0ce467333899e0ce867533d19dccf267b33e99f0cfc67f3429a00d026832f691845a2141fff9a10d0e6883431a34d046893459a28d1868e3481a44d1e69234a1a4cd2a69734cfffcd3669834b1a74d3469f34e1a78d406a23521a8cd426a53549a98d4e6a83551aacd5c6b13569ab0d606af3591ad8be44621690508d6bfff35b9ae4d666b835d1ad0d786bd3601afcd766c13611af8d886c33629b1cd8c6cb3647ffcd946cd3649b38da26cc3681b4cd9e6d53691b50dac6d836b9b68db26dc36d9b7cdbc6e136e9b88dc06e32f8918c5a6143fff9b94dd06e43751b98dd86e73771ba4dd66ef3789bc0de86ed3799bc8dea6f7fff9be0df26f637d1bf0df66fd3801bfcdfc7013811c0ce087053831c20e0e7093851c30e1c70f3889c34e167103899c48bd646416a0513ffe71438c1c5ce2c71538d1c6ce3c71938e9c7ce387213901c88e467253931c9ce4872a394fffce5072b3971cb0e5a72f3989cc0e647343999ce0e6c73539c9cece7473739f9cf0e7a7453a01d28e8873e2fb919c5ae1473a31d04e91fff3a59d1ce9274e3a61d34e9e7513a81d48eac7573ac9d60eb475bfff9d4cebc75c3ae9d7cec07613b21d8cecc7673b49d88eca7683b69db0edc76a3b81dbcee67763b89dc8ee87773bc9df4be046616b051bffe7753bc1decfa27813bd1e00f067d03e99f48faa7db3ea1f58fb07d73ec9f77ffe7dc3ef1f7cfb47e03f19f94fc27e23f31f90fce7e93f59fa0fd47ec3f69fbcfdc7f23f81fccfe87f53fc1fc4fee7822f991945aa145fff9fd8ff47fb3ff1fe4ffa8033ff9ff1000807400a009010804405203d00a806fffa02d01c80d404a03102281340c204102481640a205502e81940d207103e81b40ea079040821411209504c82b4119e18be846c16e053104882a413a0bfffe82941620a105c830416a0c906283541ca0d1070836419a0ed074837fffa0f107a83e42020fd08c842421a111082845424212909684742621250a284d427a15109c850429214d0aa7842fb11a05b0148fffa1610ac85a42ca16d0ba85f42ba18d0c285c43021890c885e43321a10ca86743521afffe86c43721b50de86943821c90e6874438a1d50f087943ba1d90f487c43ea1ed10488143f220110887f4419e1cc084741720550efc886442fffd110889445a21d11a892445223111c891448223d12a89344c2250f0a89644ca26bffe89b44ba27113a89f44f22891408a1451a29114a8a6454a29d1548a8455a2b115c8ad45822c916277c2f6117059813c457fffd1688bb459a2d516c8bc45ba2f51748b845ca2fd1808c445f230d19a8c2462fffd1908c6464a3051948c7467a33119c8cb46923451a08d5469a3511ae8dc46da3611ac8d946ea3691c08de46f9e24bf246916c8527ffe8e1471239d1ca8e347323a11d28ec475a3b51d48f047923b91de8f1479a3d11ebfff47b23e51ee90047c23f11f48ff47ea4051fc902481a415208909483241d21090a485a5812ca9614b1a43521c7882fa91ac5b614bfffa5892c89684b3a5992d296b4b525b12de9724b725d12e096d4b8a5dd2ea9784b9a5e92f3fff4bb25ed2fc97c4c026052fa9844c1a6092fe9854c3262130e9894c5263d31898b4c8263931a9934881e30bf646e16f053bffe9914c9265532e9944cca6613369964cd267133c99d4cfa6853469a24d0269534e9a64d52691357fff4d4a6b13509ae4d7a6c135a9b14da26cd3649b54dba6f136c9ba4dc26ed3729bd4df27011f676b2ed912c57612b4e1271fffe9bf4e0a70d38a9c44e427193949c94e5a7353989cf4e727513a29d0fffa7593a49d54eba74d3b69d84ed27713b29de4efa7753c09e14f1a7893cc9e54f227b13d09e74f4a7a93d69ef4891e28bf046a16d052bffe9114f6a7b93e29f04f927cd3e89f54fc27e53ec9f74ff27ed3fa9ff4fd27f3ffe9135002815404a01502280d40ca08505a83140ea09505283541ea0e5082845426a14509285542ca1850ba87121878b2fe11b45ba14d50da869433fff50ea87943ea21510288d444a24512a89d44ca28514a8a945aa2cfffa8ad45ea3051aa8b9468a3251b28c5466a3751c28e5474a3b51f28f5478a3f5202905486a42522a919488a4848a9e38bf446f16f853d492a475257ffd496a4f526a93149ca5052ba9494a6a5152a29554b6a5652ea9694b3fff52c29814b8a5e52fa9854d0a6253229994c6a65535299d4d2a6b53629c14daa6e537a9c54eaa7253ba9e122c79430391dc5ce157fffa9cd4f2a7653d29ed4f8a7d53faa054fca80541aa11504a86543aa15510a89fffaa29516a8c547aa35520a8e548aa4d528a9554baa4952ca9954daa61540a9c54f2a69548aa154eaa895e2aa548a1e54c0a4751728557ffeaf557b2bc15e6af257d2bd15eeaf857cabed5f8afd57fabf9602b005812c13ffeb03582ac25614b06583ac3161ab085872c41626b0b587ac49628b1158aac5d632b1858b2c6d63cb1c58d2a8d22e78f2fe91e45d215958ffffd63ab22590ac95640b24591aca164cb27594aca965cb2b5962cbd662b30596fffd664b34599acd966eb385a02cd5672b3a59dacf567cb4459e2cfd682b435a12d1968ab485a3ad25698aa848d9e34c104781740563ffeb4a5a5ad3569cb535aaad4969eb505aa2d596b2b585abad456b4b5c5af2d7d6b7fff5aead816c2b635b22d956ccb625b52da16d6b675b6ada56e0b6f5b62db96e2b725bb2dd16f4b755b9aa9923a79730491e85d415afffaddd6f0b7d5bcadf16f6b805c12df96feb835c0ae1170cb855c42e2970eb8dfffae39712b8c5c5ae3d722b905c9ae51724b965caae5d734b995cc2e6d73ab9c5cf2e8d740b9f5d22e89742aa948c1e58bfc476173055bffe919553ae9574cba85d4ae9d754bab5d6aeb175cbaf5d82ec5764bb85daaecd234aabfffaeed768bb65dd2edd772bbe5deaef1780bc45e1af0578cbbf5e12f1d794bc55e42f25798bcd5e5aaa923879f30311fc5de15f5e72f4fffebcf48f2f5d7a0bd25eaaf617acbd15ee2f657a8bdb5ed2f817bebddfffa4917bcbe75f22f857c6be25f2afa97ccbe85f4afad7e0bee5f7afb17eabed5f92fcd7e8bf75fb2fe57f0ab54941e64c1a47d1768575569fff5fdafe97fac005fe2ff9802bff604b00980ac07601b019814c0c605b023ffeab6606b03d820c0e608b04d824c1560b3061836c1460bb069832c1d60e3079846c1f6103089842c24613aab124a79830611f05d815cfffb09584cc3061430a9862c34614b0c986ec39619b205900c82641b215908c876447ffd90cc89645322d918c8d6473249920c8f648b24d928c9664ab265930c9764db269938ca1651327586cab74931e70c1e48817c05a3ffe61864f328d93eca0652329594ecad65532a594ccae655b2bd958ca865832c7ffecb365932d4bdccb465bb2e5974cb665e32ed970cbe65eb305984cc066332fd986cc5662331d990cc961aaab525279e30511f85dc15efffb0f5994ccc668333999accf66933459a6cd4665b35d9aacd966eb3599b6cd8fffb0e99b8cda66f33819c6cdf670b3919c4ce567333a99cece8675b3d59d2ced67633c59dccf667833bd876aae4959e6cc1647b175856fffecf267c33d19eecf367cb3f99f4cfb67e33f59fed006823405a0ad02681b429a0ed06684342fffed09687343da18d0d689b449a20d14688b461a2ad1768b346da32d1a68eb471a3ed20615aa7d21e77f2f7917c59e13f68f3487ffed22691b491a50d276933495a52d2b69534d1a58d30696b4bda62d32fffb4b9a66d3569c34dda72d3a69b34f1a7ad3b69f34fda80d416a23515a84d496a1b519a90d4a6a5b53d870ab94939e68c1c4801780583ffed476a63535aa0d526aa3539aaad516a9b56dab0d566abb569abad5e6b03567ffed5c6b1357dac6d646b0b599ad2d656b4359dad6d6c6b6b5a9adcd6f6b8b5c9ae0d746bb35cdaead7861f2ae125c79d30892045e2161497b0f1aeffff6bd35e5af6d7e6beb601afed7c6c0b609b06d856c23619b0ed884957ffdb12d8d622b629b18d8b6c7b641b1cd936c93645b2ad976cc3659b32d9b6cd367db38d9d6cf3681888aba4961e80c20482179058bffe7a1496b685b4cda26d1b69db48da96d53695b64dac6d436b5b56dae6d7b6c3ffe7a249836d5b62db66dbb6e5b66db46dc3841b78dbd6e13845c24e1370a36e9c2ae1670c3865c34dbe6242af12627a830e92345fa16d625b871c2ee1bfffb87dc3ae1e7113881c42e237123895c52e26713b8a1c5ae2a62738afffee2c717b8b9c66e3071ab8c5c68e3271bb8e5c74e3671c38edc78e3d7203909c82e44721b6ed88eac14991e8cc24483179858d858e3efffb135c8ce3f7243915c92e47725b929c98e50726b93dca4e51729b951c9cc46fffb95585ae5672bb961cb2e5a72db975cb8e6172f397dcc0e62731b991ccee68735b999ccadc66262af926a7a530a92145ea16573539b3ffee6f73739a5cdae7073939cdce2e7573a39ddcece7873d39f5cf8e80fffb9fdcf2e84740b9f9d04e7b743ba0dd10e857473a19d16e8a7463a25d1ee8d749ba45d20e9274ab711894abd4999e98c2648617b0599893fff6e0b701d2ee9474b3a65d36e9874fba75d40e9c74f3a69d44ea47533aabffec4f6e43715d42ea7755ba8dd52ea8752bab1d5aeae7583abdd62eb47593ad5d6eeb375c3ad9d72dcb628aaed2687a430a12105e81645603af1d7bfff75fbaedd74ec175f3b01d84ec37623b15d8ceca7643b1dd92ecb7667ffd584ecd7683b45da4ece769bb55d9eed676bbb61db2eda76dbb51dbaee076f3b7ddc2edc773370d8a0abf49b1ea8c3448a17d05abffedd56ecbb8ddcaee27723ba1dd6ee77753bb1dd2ef27773bbdde0ef4776bbd7ffedd46eb3bc5de6ef777c3be5df4efc77b3beddfaf0477f3bfde02f027803c0de14f057833c1de1cdd762a2b152747ab30b122c5f616bfff9d097e2f08785bc31e12f0f786bc4de24f1478bbc55e22f1a78b3c6de38f19fffb14de3af2178c3c89e3e74378f3ca1e4af207933c9de56f2a7963cc5e52f2e796bcbde68f3279b37618b0ac349d9eb8c3648e17f05bbffef30799bcdde78f3f7a0bcf5e7cf407a13d19e8ef447a2bd0de90f4a7a4bd43ffef517a9bd49ea8f357aabd5deb0f5b7d03d99f42fa47d1bd59f52fa87d13e9df4cfaa7d2beb5ebaddb62aab192707a930c92245f21696e6fffdf58faf7d5beb9f60fb17db3ed1f6afba7dbbee1f72fbd7ddbef9f78fbffffbf05f84dcc7e2bf0df88fc07e43f25f94fcc7e5bf35f9efd07e73f45f8cfb27e93f59faafd37acb7698a4ac44a61eb4c5849c18605f3ffef657ea3f5de96fd97ed3f61fb8dde7efbf81fc2fdd7f1bf99fc4fde7f3bf91bb9fff7f2bfa1e9af6a7f4bfa9fd6fec7f73fb5fe4ff17fa3fe5fe0ff57fbbfcdfecffa7fdbfe1ec8ddd62d2b252727ac30e12305f816c557fffdb7edc77a63ff1ffaffe7ffc0060010068014016009007804402a01300c6f02b2201bfff6f2402e01cf4e807c042025013808c05202b01680c406a03d01b80cc08203901d7b1372587eab24911e48bfe472171054bffef38810c089bc502380fc09e04902981440b204d02a817c09605d02d81840c7ffede981940ce06af3981a40e206d03781cc0f207b03e81d410a0770438204112083046824c11ded2de862cab3127a7bd316927461a17dfffbd9e09104a825c13209b04f828c14a08b04e82841620af05982a41560ad05a82dfffded705d83141720bf05e830c1920d3060831c1a20d706a83641b60dd06f83941c60e70757b637a98b6aca49e1ebcc3e48f17f85bdeb50777ae7ffdebd07483b41f60e107883d41e610107e83fc21210507c840c20dedaf6e842fffe1150888433c4210f08d844c22e12308e846426612709084a424a12b09784b426debedca6202ac124079030011c05c0150fffc196130adc84d428214309c84ec29614d09e85442922650a7854c51a1550aefffab2e1590ab856c2c61730b085e42ca0cd0af85d4302187131899c2ee26113489b44d626f0ce7bc37f18d8add4a79efcc5e49f18785ffffef687b842ce27313889d44fa27713c89fc51227b1488a3c5262991458a54563ffef717b9453629d15285ec54229f14b8a8c5662a715b8af456a2db15f8ab450a2b915d8b14331ee6de362fab3527e7b030f12406001708b0c33fffe7bc7c645822c71658b2459e2cd16c8b545ba2df1708b945d62f5173fffbdea2ed0d08bbc5d0eab1718bf45e22f317b8c046063051838c2462230b1898c34b023150d17ba37f58dcade4a71ef8c5c49e18705f9ba0dd2fffc28923f18d869c61e3170cd8c6465231d18f8cac65a3412d696ac65dbfc93e6f77ffe1a519885fc3523251998cd468a33f19c8cdc67a5f91a38d0cb0a34d2d48cec355ec0dce620aac524279130091c45c2151fff98818acf798d446a63551ad8d7c35a3591ab8d846ca3631b4975c7465af1ae6307ffe1ae6028d9bdee36b1b78dec6da3791ba8e0c6fa3811bf8e147263871c6961cb623a10d97be37ad8baad04a09ec4c4249118085c5bc2dedfffc2d63891c585c471e3910c18e5474e39d1d28ea475a58d2c4960c755bdffff6f2c3621c11cb85f475e3b11da8ee4b265b31d98efcbf65fd2da9754b168c92e88ef43e1efcdf0630ab3d2807b23111248604172fffc3152851db84fc7763c8f6f8f4479e3d71e58f347a63d92e996e51ea5d92ed4a6fffdf030dc8f1436e3d51ee8f947b63df2c896ec7c68f12eea46cc068cb2cca3ccc423ed0e27c037b18b8ad14a19eccc4649318185ce1c30e487bc7e63e71f08fc47ee3f9fff97fc7f65e130298251a26c14caa46523bfff0e58fd439e3ff0c2900480640520c906cb6e6013129934bbe92547ea354b1e969361908c3d1f1ae02636ab892a47c23191288624182fffbce9f1d20e8ff4b7a5bf20f970484260b311984524262b47c989d19a9434a0fffc84a426f6190a3cee43121990acc0e649364983d29a96b2f3a47d1ee8cf2cba51cc5a42f0f57c8b8058deadf4a89f04c624a118886058e5fff9104ca6443222992c8d66512169a6cd3269d4b69a7d2929914a2a65d327fff226916b10a449237911cbca5e3306993cd8e6294b7a5c529692347da34cb2a99b352924c3edf20dff6382b812a07c0318128062018091442da44ffff791c8da45323497a48ea63333899dd33a9734cca6ed3ca9e34de9023dfe4570f99244c5ffff238925cde26a133ca7053429754a8a4a52028d938ca79ce8247b0b47923651808a744721d50b884341520453ffead26efc36a4352398734c6e65532e995d16265b456a2ad1528a7452a28d143ffeace6f343a21f5330912c9766733519bad3d29b94cfa5dd29e92747fa35ce268af39d9254421f1ee0063a2b852a87c431a12906281847c1438e659362fffcd9a6cb0f698c486e6d14dfa7853e29eb508a83d41aa0b5047c97ffe6350ff93843126a73679ba4e227394f6a7153469794a9a4ad2068db459a84cf624b910b7beb7c58caad34a29ed4c4a49518285d7fff22c6e7b18a49923b91e4c7267535499fcdf26f736a9bcced26ef3769d8cec18e3fff920374640b3db920c9426d738b9bd4da66ab33d9994c7a6152f69714b3a9f33b39274425f0cdf262f2b5528c7b6313125860c176fffc8198c70ea903c93645522e901c94a4a323e927c9564bd25792fc9c650b284fffb19a1fb260934495248523390f482e3ef1e38e7c6ee34f1938bfc5ae2af143a724e364e50fe7c9b80d8e6ae34a99f0cc664a3189860ffff0fc9c74e2a4ad37d9c83e0e72338fa5ed4d29c74f7a98d436a5f52ea96d4b3ffef859ab442a4e736c9c94e7a6fd3b2a85d3ea9cd4d2a5f52aa92d482a37516aa6b3da9434401f28e0563aab912aa7c531a929462a1858647ffe1bb10e91fccfa48f358997ce7e7433a29e5cf2a7933c89e3cf1a78b3c48637ffe20525a86f4f724c93b69d1ce5270136e9adcd0266731f985cbde5c72cfa984f3a50f10d7c237d18c8ad44a21ed0c4849418205d1c0926592dfffe68f346930cd126873429a0cd6a6ff3de9c1d012807402a00d003ffedf393b4a224a73d99e6cede7493969c14dc26b934899a4c826192f89724b42a6540693143adf2ce0663b2b992ac7c631b129862c186572fffe20b0ec905490e7313579b7d42aa6d50caa3d51a9c3544aa1d50aa83540fffab5a19510c9334ef27c9274a9c4f42a214fca7453529814aca4c52128e145caa4d0325151047cc38218f0ae84ac1f20c704a818c0623fff2759dc4ee64f33be9dad49274b50ea90d482a3f51ea8ed472a3751aa8cd4625133979d37ffe4c73ba9e9d516a6f3dda87d3ee9cf4d3a5fd2ae92f483a37d16ea4540593bc3b5ec6dd3621aacd24679330191cc5c615390fc8ca21ffff917c9ba4d3290947ca3a51b28c945ca7a53b29c94dca6a5332988787ffe52527c936496248923090e48223e91e08e646e23491908be45a22a9140aa64ea25491147c437d58d0ad84a41ee0c5049818405e3ffedf8863c91a4f53bb9e05582a9754aaaed522ab755aaacd562aaf556aaad553ffedf6888c9aa53f4079f0d536a67525a88d3f69cb4d5a60d2b6933485a38d176abf3bf93dc325f2ae0b63dabad2b67cb31d92ac63618bfffc3ba7993df9d54f4aa73574aae55caae3570ab7d5baadb56cab5d5aaad3568fffce127590e99ea5026abd54ea9d549aa254fea74d35a9854aea4d521a8e545eabb4f8a5431127ce38318f8aec4ae1f30c784ac18e0633ffec2e7a7cfa27cf3e6933cfe27273f69facfd27e73f29f8cfc27df3ee9f6cfb3fff2787bad02985f3e39e7cef674f3959c0cdb66b3345998cc766132f5970cb36a473f79514441f2ee0763bab9d2ae7c731b929c62e187fffc41a1e312c880c44e22b128893c49a24b124891c48a24312088fc47a23b11cfffc45a2070f386fc32e16f0a3847c1ee0cf05381fc0ae02f0037f7bf6df8efb3a754fea4fb1297ccb8258f2ae94ac9f24c724a918c8627ffef76948d0927574229d4d08283f41ea0ed07283741aa0cd06282f416a0ad051f372a0fffd0227f93e09eacf0675b3999c2cdc66bb34999acc8661b2f9972cb46ac342394bc41deeede762bab1d26e7a730b921c5ee16793fc9fbfff294949ca5a54b2b895bcada56b2b4959caca5632b0957caba55b2acfffca8e52b281936c96648b23190ec8263eb1e18e6c6e634b1918bec5a62ab141ab9d02e57512a7cd38298f4aea4ad1f28c744aa18d062bfff3fda07504281f562ad8d6c2b5f5aead6d6b2b575aaad4d6a2b4f5a6ad2d693fff3e5a10cf467f3575ab2d546a7b529a8ad4069db4d9a62d2c693b489a3ad186b6b40d95cc4b5f3ae0d63eabb52ba7cd31e92b463a18d941fffeb43280877d67ab3b59cacdd66ab33598acbd65ab2b594ac9d64ab2359095e7ffeb690f294155e2ac9550a9e54a2a29500a7653629894b0a4e52228e9460ad050465511187c537e98d4ada4a51ee8c5449a18505ea257fffaeed7725775b2aecd762baf5d6aead752ba75d2ae8d742b9f5ceae6d733fff11aadb568a54d57aab3554aa7d52aa8b540a9dd4daa6352ca93d48aa3b518abb542595ec4b9f3ce0e63f2bb92bc7ce31f12b863c18efffcaaa7d34389fdd0da86b434a19d0ca863430a17d0ba85b42ca15d0aa85342895f7ffe84d4129ff4faa7ad3c29d74e6a70d3729af4d2a66d3229874bea5cd2d2abcd0e65531197c4b7e58d2ad94a49ee4c5249918485e7fff44ea26d13289744aa24d12288f446a22d112887442a20d10287f43ea1ed0f3fff43aa13d04e7ff3eb9ebcf0e75f39b9c3cdce6bf34b99bcc8e61f2fb973cb4ebbd44f95fc4bdf3ee0f63fabbd2be7cf31f92bc63e18f937d63ab1b58cfffd62ab13588ac3d61ab0b584ac1d60ab03580abfd5faafb57caedfffeb6759f935d5deac754fa9dd49ea274ffa75d35e9874afa4dd21e8e745fac5d0de54f1177c3b7dd8cead74a39edcc4e49718385dffff5caae4d722b8f5c6ae2d712b875c2ae0d702b7f5beaded6f2b775baadcd6e2bbffffadbd68eb1f57bab3d54ea7f52ba8bd40e9df4dba63d2ce93f48ba3bd18eb9743b955c46df16dfb635ab6d2967bb315926c61617b
open Friedland.Binary.PivotSteps
def mask := geometric 5600 5832
def z0 : State := (groupRows 5600 54 (row 14 20 20 P) 108 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 5600 mask 57 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 5600 mask 57 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 5600 mask 58 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 5600 mask 58 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 5600 mask 58 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 5600 mask 58 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 5600 mask 59 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 5600 mask 59 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 5600 mask 60 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 5600 mask 60 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 5600 mask 60 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 5600 mask 60 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 5600 mask 61 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 5600 mask 61 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 5600 mask 62 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 5600 mask 62 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 5600 mask 62 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 5600 mask 62 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 5600 mask 63 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 5600 mask 63 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 5600 mask 64 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 5600 mask 64 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 5600 mask 65 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 5600 mask 65 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 5600 mask 66 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 5600 mask 66 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 5600 mask 66 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 5600 mask 66 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 5600 mask 67 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 5600 mask 67 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 5600 mask 68 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 5600 mask 68 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 5600 mask 69 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 5600 mask 69 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 5600 mask 70 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 5600 mask 70 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 5600 mask 71 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 5600 mask 71 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 5600 mask 72 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 5600 mask 72 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 5600 mask 74 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 5600 mask 74 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 5600 mask 75 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 5600 mask 75 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 5600 mask 76 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 5600 mask 76 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 5600 mask 77 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 5600 mask 77 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 5600 mask 79 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 5600 mask 79 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 5600 mask 80 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 5600 mask 80 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 5600 mask 82 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 5600 mask 82 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 5600 mask 84 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 5600 mask 84 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 5600 mask 85 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 5600 mask 85 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 5600 mask 87 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 5600 mask 87 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 5600 mask 89 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 5600 mask 89 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 5600 mask 92 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 5600 mask 92 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 5600 mask 94 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 5600 mask 94 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 5600 mask 96 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 5600 mask 96 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 5600 mask 99 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 5600 mask 99 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 5600 mask 102 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 5600 mask 102 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 5600 mask 106 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 5600 mask 106 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 5600 mask 109 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 5600 mask 109 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 5600 mask 113 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 5600 mask 113 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 5600 mask 118 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 5600 mask 118 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 5600 mask 123 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 5600 mask 123 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 5600 mask 129 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 5600 mask 129 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 5600 mask 135 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 5600 mask 135 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 5600 mask 143 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 5600 mask 143 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 5600 mask 153 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 5600 mask 153 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 5600 mask 164 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 5600 mask 164 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 5600 mask 179 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 5600 mask 179 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 5600 mask 197 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 5600 mask 197 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 5600 mask 224 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 5600 mask 224 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 5600 mask 263 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 5600 mask 263 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 5600 mask 331 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 5600 mask 331 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 5600 mask 492 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 5600 mask 492 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 5600 mask 189 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 5600 mask 189 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 5600 mask 1 z53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 20 20 108 P 5818 ops=true :=
  PivotSteps.verify_of_pass 14 20 20 108 P 5818 ops (by decide) (by decide)
    (PivotSteps.append 5600 mask 57 5761 z0 z1 step0 (PivotSteps.append 5600 mask 58 5703 z1 z2 step1 (PivotSteps.append 5600 mask 58 5645 z2 z3 step2 (PivotSteps.append 5600 mask 59 5586 z3 z4 step3 (PivotSteps.append 5600 mask 60 5526 z4 z5 step4 (PivotSteps.append 5600 mask 60 5466 z5 z6 step5 (PivotSteps.append 5600 mask 61 5405 z6 z7 step6 (PivotSteps.append 5600 mask 62 5343 z7 z8 step7 (PivotSteps.append 5600 mask 62 5281 z8 z9 step8 (PivotSteps.append 5600 mask 63 5218 z9 z10 step9 (PivotSteps.append 5600 mask 64 5154 z10 z11 step10 (PivotSteps.append 5600 mask 65 5089 z11 z12 step11 (PivotSteps.append 5600 mask 66 5023 z12 z13 step12 (PivotSteps.append 5600 mask 66 4957 z13 z14 step13 (PivotSteps.append 5600 mask 67 4890 z14 z15 step14 (PivotSteps.append 5600 mask 68 4822 z15 z16 step15 (PivotSteps.append 5600 mask 69 4753 z16 z17 step16 (PivotSteps.append 5600 mask 70 4683 z17 z18 step17 (PivotSteps.append 5600 mask 71 4612 z18 z19 step18 (PivotSteps.append 5600 mask 72 4540 z19 z20 step19 (PivotSteps.append 5600 mask 74 4466 z20 z21 step20 (PivotSteps.append 5600 mask 75 4391 z21 z22 step21 (PivotSteps.append 5600 mask 76 4315 z22 z23 step22 (PivotSteps.append 5600 mask 77 4238 z23 z24 step23 (PivotSteps.append 5600 mask 79 4159 z24 z25 step24 (PivotSteps.append 5600 mask 80 4079 z25 z26 step25 (PivotSteps.append 5600 mask 82 3997 z26 z27 step26 (PivotSteps.append 5600 mask 84 3913 z27 z28 step27 (PivotSteps.append 5600 mask 85 3828 z28 z29 step28 (PivotSteps.append 5600 mask 87 3741 z29 z30 step29 (PivotSteps.append 5600 mask 89 3652 z30 z31 step30 (PivotSteps.append 5600 mask 92 3560 z31 z32 step31 (PivotSteps.append 5600 mask 94 3466 z32 z33 step32 (PivotSteps.append 5600 mask 96 3370 z33 z34 step33 (PivotSteps.append 5600 mask 99 3271 z34 z35 step34 (PivotSteps.append 5600 mask 102 3169 z35 z36 step35 (PivotSteps.append 5600 mask 106 3063 z36 z37 step36 (PivotSteps.append 5600 mask 109 2954 z37 z38 step37 (PivotSteps.append 5600 mask 113 2841 z38 z39 step38 (PivotSteps.append 5600 mask 118 2723 z39 z40 step39 (PivotSteps.append 5600 mask 123 2600 z40 z41 step40 (PivotSteps.append 5600 mask 129 2471 z41 z42 step41 (PivotSteps.append 5600 mask 135 2336 z42 z43 step42 (PivotSteps.append 5600 mask 143 2193 z43 z44 step43 (PivotSteps.append 5600 mask 153 2040 z44 z45 step44 (PivotSteps.append 5600 mask 164 1876 z45 z46 step45 (PivotSteps.append 5600 mask 179 1697 z46 z47 step46 (PivotSteps.append 5600 mask 197 1500 z47 z48 step47 (PivotSteps.append 5600 mask 224 1276 z48 z49 step48 (PivotSteps.append 5600 mask 263 1013 z49 z50 step49 (PivotSteps.append 5600 mask 331 682 z50 z51 step50 (PivotSteps.append 5600 mask 492 190 z51 z52 step51 (PivotSteps.append 5600 mask 189 1 z52 z53 step52 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex5600

namespace Friedland.Binary.Ex3375
def P : Array Point := #[(27671,12624,24837),(29172,13782,1327),(8485,31637,16754),(15923,13269,30089),(25684,27193,9939),(31713,15618,11733),(19117,29218,29758),(7158,16538,4564),(9236,4580,24767),(3108,20263,26195),(8209,32351,29811),(17452,32204,23108),(26550,19724,29563),(4816,10163,3237),(23916,2417,29454),(27869,22413,10820),(15472,18344,3300),(11594,14227,10362),(20018,20986,29918),(6701,31674,18106),(15631,14507,28355),(17084,8536,2041),(26380,30097,17980),(30016,461,3057),(23584,27529,13069),(23274,27029,25725),(21895,20489,38),(20051,16174,27134),(28430,10917,7993),(23930,10657,23057),(28524,2064,6261),(30049,18597,7265),(7819,26325,31705),(4670,26319,17793),(14680,2989,2637),(32546,10488,28675),(16645,32702,30568),(16033,3574,9878),(18064,9539,23153),(4090,17939,10904),(26689,30221,17705),(6659,31584,26196),(19766,17932,19256),(9426,14582,3003),(19540,26147,12613),(10389,18863,7934),(9514,6026,6206),(26918,6119,1081),(20080,32156,21518),(8522,15615,2264),(2944,22241,24826),(4268,28731,4901),(30258,1267,27606),(2630,29432,22916),(30248,27177,17715),(22397,12822,27456),(23111,17190,9032),(17099,26596,7717),(27836,7052,29329),(22266,19327,27043),(31122,13744,18996),(9019,14765,16144),(21635,21011,32646),(22945,30047,32194),(25996,11711,2700),(10628,20080,3780),(15940,19238,20649),(10987,27692,6239),(7964,532,23970),(8882,3839,23113),(7225,12192,26037),(5587,10897,13964),(26736,2038,3297),(25662,4796,28028),(22862,7169,1483),(26776,18805,20782),(29820,30688,17505),(19732,22302,2425),(875,4078,20808)]
def ops : ℕ := 0x7fffffffff000fffc0060020047ffc008007002801801200a0058030022012006803c020013007005002a01600bfffc03201a010006c03801f011006003a01e010fffc046025012009804e02801580a405402c01700c005a02f01980d406803201880e006c03701d80e407803d02080f8075fff01f8100086042023812c08c048022811009204c026812bffe04e028013c0a205202981500ac05502d01600ae05902f81700b605d030818c0bc06203001980c806b03281a00d4067fff81b00d206d03701bc0ea07003901cc0e207a03b81d00f3fff03b01f00f007b03f81f810207d0400214110082042022410e086045822811808d0478238120091049838412e09404903881c6096072fffc1c80e607383a01d40eb07483b01e20ee07783cbffe0ed07803cc1ec0f707c03d01ea0f907d03f81f60fc08083f41fe1000818408208107085041420c10b086026fffe108086842421e1130870440224116088845422e11b08a0464231fff08e846823c11c0900484244124091849823e12709284a825a12809484bc26012b09b84b825813209a84d013813309884e3ffe13909b04e827a13f09d84f028813e0a005042941420a1851fffe1450a3052029c1490a6054029e14b0a885502a414d0a985542ac1570ac056c2b215a0ae857c2c20980af7ffc2ca1620b185982c015c0b385a82d616e0b605a42d016dfff85c02e616f0b885dc2e41740bc05d42f217c0be87283841c40e3071c38a1c30e607203961c90e687383a217a04cfffc39e1d30e807583a41d40ea875c3b21da0ed87703bc1dd0effffc3c01e10ec07883c61e40f307943d01e70f487a83d81eb0f707c43da1ef0f807d03ea1f60f907cc3f21f70bf0277ffe1f80fe07e83fa1fb0ff88043fc2001010810406205103081c41020afff883041620d107083c412211108084842621410b885442c21810c886c43821d10d088043e21e11285ec135fff110889844622811108a844822911388ac45822d11708c045e23111908d4467fff11b08dc47023411c88e847823b11e88fc47c2401208908488246121891c49024b12489282ec095127893bffe25112609404a424d12989584aa25712a09684b9fff12c89604be25b12e89785482a31530a945582a71540aac5522ad1580abc5642aa1570ad05622b515b0adc4c017f04f7ffc5742b315c0aec57e2b91600b0857c2c115e0b2058a2c4fff8b1c57a2c91618b3058c2cb1650b3859e2d01668b445ae2d21698b505ac2d516d0b705b22de16c0b745be2610c0027c5b62e0170fffc5c42e31720b945ce2e81730bb45de2e9175fffc5d82ea1770bc05e42f11798bdc5ea30117a0bd85f02f917d0c005f62fc17f0bf45fe3031828c0860830713186081423081830c2fffe3091860c3861a30a1878c4862c3101888c5c627fff18a0c6863031518c8c6c63831f1908c8c63a31e1910c806483251940c9c65432c1948cac65c32d19789a030e0a6fff8cc066233219a0ce066633719c8cf066c33519e8ce867dfff19d8cfc6803411a10d106923841c28e1c70c3881c48e2871a38b1c60e3871e3921c80e447263961ca8d144c81830517ffc72839c1cb8e607363991cd0e7c73c39d1d28e907443a0fff8e8c74c3a11d48e9c7503aa1d58eb075e3ad1d70ec07623b31da8ec87683b61db8ef47763ba1dc8f046862620c08280781fff1dc0f1c7783bf1e18f1078a3be1e40f187923cb1e10f3fffe3ca1e60f3479c3d01ea0f447a43d81eb8f4c7aa3da1eb0f6c7c63d91ee8f7c7c43dc1f08f907bc34b1350624151fff1f00f947cc3e71f40fac7da3ea1f60fb87d23ef1f88fc07e9fff1fb8fcc7e43f81fa8fe47ec3fa1fd8ff87f84001ff8ff4808401204101480c403204903080440a1a309943080a3fff902c81c40d208904882a410209905081e41920b105c831fff20d106c83842020e907c83c4212119088854466232919c8d642423491b08d446d23791a08dc4712128d284d2188053fffc8e847323811c88f647623c11d48f247c23b91e88fe47d2419203ffe48223f1218902487242121491048a245922491848f248123492248e24a924892649824b909869826b0c502a492c49dfff925093449924d927894049f25092709444a32527ffc94c4a5254129c9544ab25612bc9524ad25712c49724b025a12cc96a4b225b12dc9764b825d12f085634d136062c1544c0fff92f89844bd25f93049884c326293189904ca2661343ffe4c7267134c99a4c9265934899e4d426a935c9a24d926b13609c04dd26d13789c44e126f93909ca4291a4099c30c0a5fff938c9cc4e727693a89d84f027593b89de4f127913cc9e84f5fff93d89f24fb27b93e09f44fe28013f49f850127f9410a0a5082831408a06507286143ca1450b2160d484e2190057fffc85a5462a5951ca9054c2a49538a9454f2a69544aa0555fff954caa85562139548ab45582ab956cab255c2b21574ac45652af157cac65602b41584acc56728690c069e26e0c682b3ffe5692b595a8adc56c2b795ccae05722bd15b4ae85712bb7ffcaee5792bd95d4af85782c095fcafa57e2c01618b085832c4961cb045882c51614b1a58b2c7143885c35813b865816bfff2c6163cb225942c91640b265962ca965cb305992cd1670b3a59e2cd9683ffe59f2d09688b465a42d2969cb525ad2d51698b505ab2d616bcb5c5b02d896d8a124281a3899830a0a42da16cbffe5b82d996dcb6a5b92de16ecb745bd2df1700b7ffff2e09710b865c52e1172cb945cc2e3171cb905ce2e79734ba25d22e8174cbaa5d42eb175cbb05102178d384da18c055fffcbb25da2ee176cbc05dd2ef1784bc45df2f19790bca5e6fff979cbd85e92f517a0bdc62831398a4c5462c31598b4c5c63131798c8c6663431a98e8c605eb28890e06ae2760ca82d0bde63831bfffcc6c63931e18f8c7663f31e9900c8864232197c3ffe6453231904c8e6483249930c9664e3279928c9a6513281948ca665432a9964cac6572f6945087235913c065c16dfff28d17c4cb065b32d1974cb865f32f1988cc2660332999bffe5192fd998ccd066733719a4cd866433699a8ce066b33919d0cde67333899d4cee67833c97cca244311a809bc31c0ad33b19e8cf667cfff99f4d0068133f19fcd066823421a1cd0a6893437ffcd1468b3441a30d1a68e3491a40d2668f34a1a58d2269834a9a64d3669734d1a70be85132190d444e018f0571a74d3dfff34f9a80d446a13519a94d486a73531aacd506ac3569aa7ffe6b73581ab8d5e6b335a1ac4d706b235e9ae4d786b635d9ad4d746be3601afcd825fa28e10ec6b42790cc02dcd846c3fff9b10d8a6c63639b28d906c93671b34d966cc367fffcda070d3889c20e1270c3879c28e2870b3871c40e247173899c54e2c71838c9c68e366d12ff146c87835b13d066417071cfff9c84e3a71e38f9c88e467243929c9ce407263941ca7ffe72b3961cbce607313951cb8e6473539a1ccce6c72d39c9cdce7873839d1cf4e7e73e36917f0a3a43a1ae89f03360ba36a1cece81fff3a09d0ce847443a41d14e8e7463a49d28e96750fff9b4ce9874d3a71d4ce9e7543aa9d58ea27573a91d64eb075c3ad1d80ebe75d3b21b54be452021f0d784fa19c05dfffceb67613af1d88eca7683b49d98ed47673b19db0edc76dfff9dbced67713b91dc0ee67763ba1deceee7753c01de0ef47793be1df8efe7813c19e08db85ff28f10f46b827b0cd02e7ffe4db3be9e10f0e7863c29e24f187883c51e34f1c7913c87ffcf1e7923cd9e4cf3279626e1e50f387953cb9e60f3479e3d09e88f3a79f3d01e90f4a6dd300947c87e35f13f0674179fff3d31e8cf4e7a93d79ea0f547b03d71ec8f687ad3d89ecfffe7e93db1efcfd47bc3df1facfd87ed3f81fbcfdc7f13f91fe8fec7f33fb9fd0fea7b536f182ca424401b40a1c34c0c53fe7ffcffa7f83fc9fecffe7fe400200900c801404200d009fff402a03100e809405202d01a80f407204d02081140aa06502481440b206903a81c3e01b80c065222208d804fe19e05efffd02e81840f208903e81b4102085046826412209504e82d4147ffd05282a41820b9058831415a0c9066835417a0d107083641ca0f507483b41b9f08db65fd29191086c22800cf82f8dadfff41e210507c83f421210d080846422211d0948454242124dc284cfffa13509685042721490a284f429a1510aa85642ba1690b085942da178f6e6d92fc145c86635513a064c165fff42ea1710c085f430a1890c8865433a18d0cc86a43421a7ffe86b436a1b90e086f438a1c90e887643aa1cd0ee87843ca1f50f487b43e21fd1007bd3719800a484431b10a043400bffffa1f91068844412225102885443222111488b446223510e88ffffa23912089244ea24512889f466232912a8cf466a3491968ce468a3591a689e3e19b7cc085252220d8c5041a106023411a88d7fffa3611aa8d946ea3691c08e246da3791b88e1471a3911bffff47323a11ce8e5474a3a91d68ee47623b51e08f1477a3c91e88f34499ee0dae5f628a90d06a62720c882c3ffe8f547c1b911ec8fb47ba3e91fa8fe47ca40520490047e7ffcdc48ff481a41920a904484242d21290a486a431226910483a43922490f488a258f886e730114a088e3661428690187fff48a245922a91748ca46d23a91a48c248123892448f2487ffe91f491248d24a92749324a125292a495a4b125c930496a4bd264931499a4dd1407c5372981ca4c4451b20a0c3440c149aa4e7ffe52a49b24f526893a49da4f127093e49fa501283fff4a1250d2889454a413a528e9464a4a53929e9504a925452949534a5a5512ac8a13e09b98c0a52b2248da45101a70632265137fff4aa97d52ae95b4ac25652b495c4b0a5812c69624521825145fff4b225952ba9684b325a92d89674b5a5a52e296d4b9a5c137a96f44b9ee4db05f728b10d46a82730c902c7ffe44a3e3a5d92e497e4baa5d12ee9794bc25e93589804d59f3bffe97f21b26b93029b04d7a6093649ad4d9a6d13749b54d8a6dd37c9bc4c1a298f906e830314b089636a14486a018e8a54547ffd36c9b84e026ed3869c64dfa7053889c24e3a71514ffff454a7293929cd4e6273d3969d04e8a7393a49d54ec274d3b29db4ea261d1587c93751830a5a44c1b58a283520c8fffa5f0c1c9de4c2a7693ac9844ee277d3ba9e04f2a7853c660dfffa6213c49e74f227a13d29ea4f627ad3da9ee4f8a7cd3e49ef4f827e531e8ae3e69bb4c1e52e2268db05161aa064a7d13ee9f64fc27e93fe9fd50127efffe9fc50027f9402b9afffa80d40ca05503a825414a0b504283941aa0c507a84551aa1250c284142899045e9f18ddc61a29c91606ee2960da8353ffe95e4c8a85542ca1b50e286942ea1950eaa39440a21511fffd43ca1f4bda8912bea26512a89d456a2951528a1458a8f516a8bd53ea334c4a2b4f966eb30514a489036714306941887cffffa8c9468a3651aa8dd470a4151d2a75520aba55e2913ffea425229ee948ca435462a45532a92549aaad52aa9b5502a51538ac852fa61915e7da37c9860a6e4561ba8a503660d254b28c153dfff4a62a85544aa4551aaa155caaa558aab1560aad4c6aa954a0aaf559fffd564ab955daaf557cac1564b1398bab6d56528b929a86c3c59aa8b924e82038c9848a164041fffcdde8a3523aad156ea4a55fab01586ac2636ab3159ac7bfff9bb1154a485262b3958cacb567ab415b6ad7568ab4989ec5e5be2b654a299c45d9f74df661b29d11646f02970db0355324a4b573ab9bffeada5b7a9815b0adc5bf2dc18d8c8b628267bffeae85292bad472aea576adb95eab9b63e31bd8c0c526452df55d2a654c722c0fa66f030894c089e36e14686b0197fff56aa260fa0ade5772bb15e0af657badc56e8b805d52e70fb9fff57ca2695beafc5842bf55deb73582ae75704b855bb31fd752b06529a6591627cc3791848a624501b78a3835a0ccfffab80fa2a55570abe15f4afe56eac115f6b09583ac51627fff3ea298562cb1758c2c2d606af3572ab5958eab8554aa698a2b7f58d292533a8bc3ed9be8c3253822b8dd852a1b4069fffd4c4b725cf2c31756bb84c9aeb1772c61655b17d8faca8fffa655702a6e586ac55706bae5cfaeb591ac8063731898a6cac5ddac6d4cc99f45f9f78df861c29d91686f22980db835947bfff526a991614b8b5892e35718bbd5e42f1d774be65f2a8efffea635902939778b1c5ebaf2577ebb05d0ae3970cb776472fa963aa6f4ca22ccfa46f130814bc89c36d14606ac1948be592ac87ffeb955ca2c89724b915c82e3d740ba45f3ae8fffe8b2598ad01632bf45f4af59794bc15d92e9572cb875bc32a5824b2452b26851807df37f1874a7845b1bd0a643700d737efffd4d0a575722c39786baf5d9b1c595ac7e64632e196ffff379a8fd4d6b265eeafed64ecaf5f63245904c736323155976c19594a9a93468c23f09c00c3e53e22e8df05361ba06cfffd666bd95ed2cd57bebd86502f2d91ec9d64e326d934c995a0af09799fff591af6d7decb96572fd5920c81639318d8a8c9e609acc94b097d44e1eecdb45f928c10dc6ac2750ca02cd5e8b025387ffd5feb2f5952d1d68cb455a22d0d684b505a7a96fffeb4959c2cb563cb0f5802bc55c4ad35622ad554ca9765f2f396aca754cc22d0fac6f530a14cc8a437114806bc19dfff45ba8f1622b365ee2f8599acbd65e3329974cc8663b31bffe8b55392cad6a2c145fc32fd954ca1649320d8e0c6562b33317c0b3751f268118a7e43819888a824601bf8a7837a0dcfffa9657d0bf65e82fb9960cdc664b3699b2cd866bb3599abfff5da2f494a8bf060b332d980cb1651324d908c74633315d9bcbf95a9a9cd34e8c63f29c10c465422308e0053e1be06efffcf5696e5ffaff97fab286052ef9810c076033015808c03fffacd1314c173d62fe97d6bde5e6af01762ba25c9ae116eac9f604ad514e29a24609f80dfe61e29e91706f629a0dc8363ffea6c52e2a214cea7453b2a11506a82540aa014fea7e53efffd4eea6952f293d480a31511284d4089f54f3275d3909b963ab031672a854d2230cfc470131014fc8bc37d14e06ec1b5fff4c5ad21858bd16152f3d850c276133095848c23611308534cb52fffb05581cbf75f8af897a6bc45daae9972eb885bcb339856b4e536a6311567ca3749820a4e4461b28a103460c259dacebffeb4b5a52d356aeb655b22d8d6c4b615b02d7d6bdfff5aaad3167ab2e58fac41602af2571ab5158aab6553aa619b6c185b3aa1934a8c43f19c08c4254022f8df853a1bc06dfffd81ec1b60eb07199ed0a684b421a0ed06682b411a06d02fffaff1852bed605b3759a4cc365a329592cc8763c31a58b4d0e60d2d995129a84639f98e0a6242a191887022a00df837967ffff67facf14b4cfc67db3e99f2cf867bb3d99eacf4679ada7ffed0d52eacf99c0cd166132cd948c9564331dd8d0c5967f30796b4a794cd22e4fb06f730b14d48a837314906c41a0a87fffb4b1a56b68685b4a1a4ed26692b491a46d22690b483ffea7b687b4016b0ce2669b31196aca664bb2218f2c6a62db4a585ab6a54526a51907e73831894a884631c10a843800dffffad71800c3b606b0e5870c3761b30d5868c3361930c5860b6bfffb0b983ec10600afc97c6bd45e2aed974eb985c4ade99c2c3c5ada9e93328b83eb9bd8c2a5342298dc85221b0067fffd898c4b6253125890c476233115888c436213105880c3ffffb0f585ec20608b0097e6be45eaaf1976eba85ccae296f6d2d626adb15169aa4649fa0e0e6262a291907062a20e08381660cf167833bfffeced67633ad9d4ce9674339d9ccce567234abffed0c67eacb19becd0660b2c9946c94642b1d98cec5867730e96b2a784cba2d8faa6f430994c88a237014786b819bfff68f3475a38d1b68d3465a30d1768b3455a28d136893445a5dfff68834059e4ce366a331596cca764c32258f4c6b62e347d87cb5d53e266d1747d937c185ca6c4551ba0a4c3640d1
open Friedland.Binary.PivotSteps
def mask := geometric 3375 3555
def z0 : State := (groupRows 3375 45 (row 15 15 15 P) 79 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3375 mask 158 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3375 mask 158 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3375 mask 165 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3375 mask 165 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3375 mask 174 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3375 mask 174 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3375 mask 184 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3375 mask 184 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3375 mask 196 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3375 mask 196 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3375 mask 210 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3375 mask 210 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3375 mask 228 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3375 mask 228 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3375 mask 252 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3375 mask 252 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3375 mask 284 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3375 mask 284 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3375 mask 332 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3375 mask 332 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 3375 mask 414 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 3375 mask 414 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 3375 mask 596 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 3375 mask 596 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 3375 mask 342 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 3375 mask 342 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3375 mask 1 z13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 15 15 15 79 P 3536 ops=true :=
  PivotSteps.verify_of_pass 15 15 15 79 P 3536 ops (by decide) (by decide)
    (PivotSteps.append 3375 mask 158 3378 z0 z1 step0 (PivotSteps.append 3375 mask 165 3213 z1 z2 step1 (PivotSteps.append 3375 mask 174 3039 z2 z3 step2 (PivotSteps.append 3375 mask 184 2855 z3 z4 step3 (PivotSteps.append 3375 mask 196 2659 z4 z5 step4 (PivotSteps.append 3375 mask 210 2449 z5 z6 step5 (PivotSteps.append 3375 mask 228 2221 z6 z7 step6 (PivotSteps.append 3375 mask 252 1969 z7 z8 step7 (PivotSteps.append 3375 mask 284 1685 z8 z9 step8 (PivotSteps.append 3375 mask 332 1353 z9 z10 step9 (PivotSteps.append 3375 mask 414 939 z10 z11 step10 (PivotSteps.append 3375 mask 596 343 z11 z12 step11 (PivotSteps.append 3375 mask 342 1 z12 z13 step12 lastStep)))))))))))))
end Friedland.Binary.Ex3375

namespace Friedland.Binary.Ex3150
def P : Array Point := #[(2202,18652,27769),(13145,25028,2068),(4180,3864,16235),(12468,14729,15475),(10676,12440,25845),(3440,3076,15987),(465,29273,27387),(6387,14181,19905),(12490,25139,70),(11401,14595,8728),(11822,26275,7497),(9686,30975,3350),(14769,10402,1003),(366,834,21285),(8871,302,30775),(14439,12492,22495),(3549,31754,13832),(11893,952,17290),(3633,25025,14349),(15388,16247,18117),(3819,11328,7566),(11090,7170,24935),(7531,31204,9496),(15180,705,13638),(13723,30025,18234),(15110,21047,3277),(3046,20623,32524),(11857,28179,9713),(1981,24352,10902),(14674,23642,31892),(11653,16411,30686),(15847,13832,16637),(13600,29825,21965),(3111,9941,9312),(9627,31899,28918),(8182,27729,30832),(8279,12890,19301),(13981,1132,15737),(3978,24371,26130),(6624,13577,21783),(2835,12030,17984),(14463,23038,25423),(11051,24190,12279),(1417,14384,21751),(8331,3537,25509),(2683,17071,27524),(6444,12142,16047),(12006,970,15379),(713,10110,23049),(13899,32218,20147),(9719,18946,12898),(10604,5583,5525),(8229,7437,32181),(202,25249,6538),(8842,30150,28190),(8984,7608,13254),(8418,11267,31211),(13885,18934,11577),(7523,29811,8824),(10801,17957,19954),(15682,23901,188),(6287,25679,28081),(13443,31282,29039),(15376,24265,16794),(13257,4236,16997),(12737,18395,6734),(6982,31121,1840),(7883,28509,11952),(9339,18167,6549),(15418,16539,13547),(7946,26652,11692),(6790,11341,52),(8823,17699,20431),(12886,20069,10851),(7507,19657,917)]
def ops : ℕ := 0x80060010027ffc00a006004001c0180090070028021fff006802c026011007805002a01200b006403001700d807003401d00f808804a020010809003c02301380a0054026014fffc05802b01780b405c03101800cc06403501c80d006ffff01b00e007603f01d00f007a04001f011c082043022010809804d0228118090049027012c09404f02901400a2056fff814c0b405802b81540b205b02a01700ba06402f81800bdfff03281980c206303101a80ce06b03681a00d806e03781c00e207403481d80e407303a81e40ee07803d01f00fa07b03f01fc102082040021010a083043fffc11008d045823811208ffff824011408c04b824412c098071826413409b04e039013c0e107383881d20ea07303a01ca0f007683b01d609d077fffc1dc0f307903c41e80f507c03dc1f40f607c83f01fbfff07d840c2020fe07f8410200102083842021210a083041422010d085843021c114088843c224115089845c2320a108c7ffc23411608d847023a11e08f8488246121090049c249fff09304a425e128095849425412e09804b025a13109984c826e13509a04e026c13909d84fc27813a0a004f42840a00a08517ffe13e0a305102861470a4052429c14b0a50534299fff0a785402a41530a885502ac1550ac855c2b015c0ad056c2ba15e0af85802c41630b205942d01660b685842d209f0b57ffc2d616f0b605b82e01710b905dc2f21780be85ec2f9fff0bf05e82fe1c30c086083001c70e407103841c60e287243941cc0e5873839a1d20e8875039e1d00ed874c3060a20eb07543b01d9fff87683ba1dc0ef87783ae1e00f107843cbfff0f387983c81e80f187a43d41eb0f787b03dc1ed0f907c03e21f50fa07d83ee1f80f987e43fc1fa0fd87f030e0a60ff87f7ffe200101882c404201104881840a208105081041ffff106083841a2121038844428213108085443621c10b886443021d10d085843c221110088c43e22211308943140a9fff8890458228114889c45622d11708a845e23211808c446a23311a7ffc46e23611c08e848224011c88ec47c23c11e88fc488242123090c48e258125091449624d124893830a0a4fff89444a024c12789484a625b12c89684bc25c12f89844bbfff13009884cc26813189904d62a51520a8c5502ae1530a9c5522aa1558ab45582b31578ac85602b115b89a43100a7fff8af05682b515e8ae85702be1600ae457e2b615d8b04585fff1618b1058c2c51640b245982ca1638b4059a2ce1688b2c59e2d21698b605aa2d616a0b645b62d716d09b03160aafff8b785ba2e116f8b905b82e21728ba05cc2e01718b9c5d5fff1768ba45de2ee1798bac5d82f21780bd85e82f517c0bc45f62fa17c8bdc5f82fd17f0bfc600304180899c30c0a51818c1c60a3021830c28611fff1848c3861630d1860c3c621fff1890c4462831318a8c6062e31b18b0c6463431d18f8c7063c3201908c8c64432b1920c9464e32a19689b43180abfff8c986583281970cbc66033319d0cd066433c1988ce4685fff19d8cf467e34319f0d0068a3471a20d0469234c1a40d287083871c28e207143861c48e3071638d1a709b831a0ac1c77ffc71e3911a68e407283961c98e6c72a3971cc0e4873bfff1cc8e7069e39f1cd0e787423a01d10e8c7483a61d50e9474e3a81d48eb47583ab1d80eb87623af1a589a83120a81d97ffc7683b31dc0ed47743b71dd8ef07803bf1db0ee477bfff1df0f047863c21e20f2078c3c91e38f1479c3cf1e60f287a03cd1e90f447a83cb1e98f587b43d51a909c43200affff8f647b83d71ee8f7c7b03e11f18f6c7bc3e01f10f947c83e6fff8f9c7d03ea1f48fac7da3ee1f60fbc7e03f11f98fd47e43f71fc0fe87f63f61fc8ff47f83f41a989c83220b0200fffc80c3ff1ff1000804404202900c80e409205902081840e2097ffc81a40f208104482641c20a906882841d20d907c83c421210108884a42e213108c8484281a889c031e0aefff90c085442921590b086642d23510bc8ca46723411a48dbfff23591b88d846623811bc8e447123991d48f247423c11d88fa47b23b91e88fe47c24011f89044341ab89d832a0b4240920fffe484243122491448b24392389184852481234911fff249123c92249324a925092c49824c925c93849b250127493c49f25212689424a6251928894a4321aa09cc3240b1fff929c9504ab25512b09524b025712c895e4ad25992c49684b725afffc9704b625c92e89764bd25f12f097e4c026093109864c226313149944c726493209964351ad09e43300b7266933bffe4cc26813649a24cf269134c9a84d726a93589b04db26d7ffc9b84e027113849be4e426e93949c64e626f13a09ce4f127493a89d84ee27693bc9ec4391ac09dc32c0b527a7ffc9e44fc27993d49f64fe28013f49fe5012819408a0dfff2829410a0e50b2851430a2250d287143ca2a50928c944ca8e51028d1450a8c5162a41524a3643a1ac89e032e0b6fff9530a9454b2a79538a9a5502a99550aac5512a9155caabfff2ad1564ab055b2ae1574abc5622b09580abe5632b2959cad25662b215a0ad656a2b615b4a384381ad89e83320b8fff95bcadc5702b895d4ae657c2b915dcae85762bc95e0af657dfff9604af45802bf1608afe5862c19610b0a5882c39628b1258d2c59630b1c58f2c81644a3e43c1ae89f03360ba2c9fffcb2a5962cb9648b2859b2cc1668b3259e2ce9680b385a52cf9684b4c5a2fff96c4b485a72d4168cb525aa2d596b8b5e5b22da96ccb5a5b42d616d89ee41619a89502e60922dc7ffcb6e5b92dd16c0b7a5bc2dd9700b7e5c12e116f8b865c4fff9720b8c5c52e39724b9a5ce2e59740b9e5d12e51750bac5dd2e9175cbbe5de2ee174ca3a43e1af09f43380bbfff9780bc45e52f0978cbda5e42f317a0bd85ef2f717acbe1fff2f897d8be85fa2fe18a8c4e62831698a4c5662e31618c0c5e63131918d4c7063431997c8a3c43b1ae09ec3340b9fff98dcc7463631e18e4c8063b31f1904c7a63f3211914c8c6433221927ffe647324192cc9464c3269938c9e6503289948ca665532c9960ca865632b97e4a304371ab09d43280b3fff9968cb665d32f1970cc4660330997ccc666433399a4cd0665fff9998cd466c33819b4cd666f33719dcce667133919d4cf467933a19d8cf067c33d97eca4643d1b08a0033e0be2fffffccfa68134019f8d0a68233f9a10d066883431a1cd1dfff34497f4d1468c3459a3cd1a6913491a40d2669434b1a5cd3069a34a9a74d3269b34f1808a4243f1af89f833a0bcfff9100d3869f3509a80d4a6a23531a8cd4e6a43551aa0d5ffff2211aa4d626ae3581ac8d6a6b335a1ae0d6c6b735e9b04d7c6c03619afcd886c23631804a404411b009fc33c0bdfff9b14d8e6c83649b2cd9a6cc3671b3cda66d23681b6cdaa6dafff9b44dba6d836e1b80dbe6de3841c28e1c7093859c34e1e7113861c40e24714371980ca444451b20a0c3440c1fff9c4ce3071738c9c68e3c71c38d9c7ce4471d3901c8ce42728fff9c98e547293961c9ce5672e3969cbce6073139a9cdce6473939c1ce8e6c73c37217f8a484431b10a043400bffff9cece7c73d3a01cfce887473a09d20e947453a31d30e93fff3a69d2ce9e7503a71d4cea87553ac1d5ceac7593ad1d6ceb875d3af1d7cec476336b1800a4a4441b18a083420c03b27ffcecc7673b41d94ed276a3b59db4ed87713b71dcceec7743ba9de0ee5fff3bc9e00eee77a3bd9e04f0a77c3c11e0cf087863c41e7cf0e78a36517a4a104271a309943080a3fff9e8cf4079e3d11e94f487a63d09fa8fd27eb3f69fc0fd87f1fff9fbcfe67f43f71fd8fe47f73fa9fe8ff27f83ff1fecffa8014011ff0ffe7ae3789840a5e44e1b68a303560cafffa0010088034032015014809404201d01680d407203d019fff408205502281240ba05102c81840ca07502682040d206d03881f40f208504a7a93729810a6e4561ba8a503660d2fffa0890485e7411a09904e82b41520a505082d41720b1067fff417a0d50605ea41b20c906283441ba0e507483c41c20ed08483d41f20fd0887b03711814a4c4481b38a1834a0c44207ffcf5a7bd420a10d08c847422a12109284a425a135098789fffa13cf5e84e428a1490a885042aa1590a68ea42ca1610b4a9c42da36d0ae7c03739818a524491b40a1c34c0c5fffa170d5685d42f21890be860430a1910cc86547ca18d0cffff43521ad0d086c4349ab10dc86d43821cd0e488246ca1fd100881441a1d51087a7373181ca5444b1b50a243500c7fffa21510c8873d8a22511088a446222d1948cc49323351a6871fffa32cf648ce469233d1a08d146a23551b48d646e23751be8de470238511a7cb3751824a504471b30a143480c3fff9ecd11c88f450a3911c68d847123951ce8eb477a3a1519fff3da224d1208f143a23a51d88ed479a3b91e08f454f23d91e48f847ba3ed1227bc3709828a5844f1b70a343580cbfff9ea112489447e1ba11f48fe47ea3fd200901483a40d205fff3759efd12e90643c2415212908485242d218910486a43921e912488a4511387be378182ca5c44d1b60a2c3540c948afffd22e91648c246523891e48da46923a91f4902485247fff492249525092749524a525692c491244d2088f5473235d25a92e497a4c513a7cc37c9834a604591bc0a5c36c0d529d7ffcbea93244aa4c126893e499a4d5274a8f49b2a35271fff44fa4dcbee93d27824e52769ad4a22ae95769714de2a41280a9d4b125091327c337d9868a724581bb8a5836a0d4fffa4f114094349fa51928e9454a4a52935e9484ed252d29dfff4a9a2892989514a925512829554a7a5712ae9564b1a5812caa9b4d5a5851467cd379186ca7845b1bd0a643700d745218452c9fff4b422ed2cc9674b4a5a92d69ba4b625b52dffff45722952e09722eaa6b92ea9ac4bc26c12fc9b15502a39522a924fc267917a7cf3771874a7e45e1be8a703760dafffa5cd3669764c0a6c93689be4bfa6f55549c04f4aa55573fff4c0260937e9bb4aca7053869c94e62af13b0a9f5512a4d548ac04f3a67113c7aa37d1860a704571bb0a543680d343bfffd2b09c2555a1e53969ca4eea7e95869de5562b615929cd456229930c9d9fffa76d3ee9f654a2b2157aaae551aac555ead9502a5690f478b35c97689f241819b89582ea0944c6fffd3b89e154b2ab5566ab255faaf95b6ac156e2b295affff4c72819414ab554baa85588ad356f2b3158aab0553aa615a0ae84f426111787b937e1864a7645a1bc8a6036e0d6fffa6213069ea453ab353be985552ab39568ada5702db96da99d454fffd322ad14ada81d3d8acf56fab2d5c2ae75732c116e2b224fca6251567c13749820a4e4461b28a103460c24b71bb3ffe8b2456a7413d69ee4f6a7bd3f69fe521a7f14106fdfffa2f91349a04f028394289f04fea7cd3c89d14e326dd5eab40504a62915e7ce3769830a5644a1b48a2034e0c6fffa8092f2a32553261d5a8ad2505ab89700af6575adf56f89d5fffa62d2e8a235062ba560caf7571ac4d684b8b5bf2dbd734b24520a6491627d03779838a5a44c1b58a283520c84c67ffd41a8a845fa7494229ff4e7a7394c6a6250aa9814bffff4c7a2a9130a16519a86542ea0f50027c53c49d34e226d571ab60512267d1807c4380187ca7c45d1be0a6c3740d9fffa1f4bb0a344af2b0946cadd57dabe171eb155d5ae3173c61c45a2909320b41fffa89560aaee5af2c8d736b8e5bfadc1752b1451aa5750f877d35d17649f041719b09542e80934c9fffd4406fe516a875438a2650d2919430a4451ca9254ddfff4caa984daea4551ea8a5436a10500a7c93c69d44e2a6d9738b16513a6851867b63809880a884631c10a843800dffffa9295d4a665781f155f2b25532ac9d754bca5e4af2178ea64fff9f1948eb4351e2ad960eaf25afaeb973ab905c0adc9796b2a537a65d16c7d337a184ca644511b80a3c35c0cdfffa8a145494d578abbd456aed5762bfd5f4bac5dd2ee57709a4534a9c1490b4858bfffd5fabcf5b32ec573eb935c22dd5780b0c517a5410de78c35697309d640a19489202ce086fff9aecf3679a3cc9e60f2e7963ca9e50f267923c89e40f1e7063e91f24f6e7abfff9e34efc76f3b01d44e847333921c55776b1a51ba57d0fc79c35e176c9f441919c095c2ec09558e299d688a2e5967ffd744b4551c2ef57d2be85f3af997caa2cfffa9a15f8b2951dad85616bce5de2ec1742b925c1add17d8b47538a6511667d13799848a624501b78a3835a0cc50f29354d7fff5a52d25852bbf5a32f3184ac24611b089843fff50fa9a9498b4b58eafbd61cbd15e12ecd748b955c32ddd84cb4c525a6951847b83811884a8045f1bf0a743780db4d1a313ffeb00606ad897dac0a58cafa975ac06602b011807fff45830a932cb2658c2fb9610bd05e0aec9746b945c2add980eb6353926a118e7c83829890a864621c08a8037e0de4bd7ffd5fcb095f02f7d7bcbdd5852f6d7b4bd95ec2f5d7acb67fffb0b52f6c0858f2fc5602bd35e22ed574cb975c42de57c4b0f539a66116a7d437a9850a664521b88a4035e0ce58f989580087b5ff2ff57f8bfbfffafe57f0bf75fb2fd57e9fff307b09d650c0943b2fad7b8bcd5df2ebd740b915c12dcd7f4b6453a26891827c237f9878a7a45c1bd8a683720d8fffa9d9620b2d5acac356aeb565aaad516a6b525a8ad4169eb6afffad3947cb2e590ac49606af4572ab5958eab8554aa6981eb5b53d26651707d737b1854a684531b90a443600cffff9f9cfcc7c73ea9f8cfc47e13f01f7cfbc7dd3ee1f6cfb5fff3eb1f28f767ac3ce9e38efe7703b09d48e867343929c59856b6853c269918a7e43819888a824601bf8a7837a0dc4befffd4b8a5b52d2965474a5752b29554a8a5352929454a09a953ba9b3ffea4e51fa8c1442a12501a7d13ca9d64e3a6e1816b1b52c25dd12c7b536a17cca244311a809bc31c0adfffacad83cb5a60e3031834c1960c305d82cc1560a304d824b65fffb0a1660c116012fcd7c8bd55e32edd750b995c52ded840b5d53aa66d1747d937c185ca6c4551ba0a4c3640d1617fffd8788b761d30e5870c3761b30d5868c3361930c58608c8fffb0b9836c10600afc97c6bd45e2aed974eb985c4ade987ab5853da6691727d837b9858a6a4541b98a483620d059ffffd67ab3c59dace9672b3859bacd966ab34599acc9662b6b5ae2d37ffeb2f5902c45604af35722b5558cab75542a6583eb3e52ea5f11367ba36c97e0a2e4361aa89d03260b261f3131897fff624b12188ec46622b111886c42620b10187ffff61db0b183ac0e5ffafc17c2bd25e1aed174ab965c3ade1894b6953ca69d18c7e5382188ca844611c00a7c37c0ddfffaa29512a88543aa1950aa84541aa09502a8053fa9f94fbfff53e29b54bca4f52028c5444a1350227d53cc9d74e426e589ab6c545a6a91927e83839898a8a4641c18a883820e0
open Friedland.Binary.PivotSteps
def mask := geometric 3150 3300
def z0 : State := (groupRows 3150 44 (row 14 15 15 P) 75 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 3150 mask 182 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 3150 mask 182 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 3150 mask 192 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 3150 mask 192 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 3150 mask 205 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 3150 mask 205 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 3150 mask 221 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 3150 mask 221 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 3150 mask 240 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 3150 mask 240 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 3150 mask 266 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 3150 mask 266 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 3150 mask 301 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 3150 mask 301 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 3150 mask 355 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 3150 mask 355 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 3150 mask 449 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 3150 mask 449 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 3150 mask 676 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 3150 mask 676 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 3150 mask 213 z10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 15 15 75 P 3300 ops=true :=
  PivotSteps.verify_of_pass 14 15 15 75 P 3300 ops (by decide) (by decide)
    (PivotSteps.append 3150 mask 182 3118 z0 z1 step0 (PivotSteps.append 3150 mask 192 2926 z1 z2 step1 (PivotSteps.append 3150 mask 205 2721 z2 z3 step2 (PivotSteps.append 3150 mask 221 2500 z3 z4 step3 (PivotSteps.append 3150 mask 240 2260 z4 z5 step4 (PivotSteps.append 3150 mask 266 1994 z5 z6 step5 (PivotSteps.append 3150 mask 301 1693 z6 z7 step6 (PivotSteps.append 3150 mask 355 1338 z7 z8 step7 (PivotSteps.append 3150 mask 449 889 z8 z9 step8 (PivotSteps.append 3150 mask 676 213 z9 z10 step9 lastStep))))))))))
end Friedland.Binary.Ex3150

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness5600 : BoundedSquare 14 20 :=
  LiftTwo.bounded 14 20 Ex5600.P 5818 Ex5600.ops (by decide) (by decide) Ex5600.check

theorem witness3375 : BoundedSquare 15 15 :=
  LiftTwo.bounded 15 15 Ex3375.P 3536 Ex3375.ops (by decide) (by decide) Ex3375.check

theorem witness3150 : BoundedSquare 14 15 :=
  LiftTwo.bounded 14 15 Ex3150.P 3300 Ex3150.ops (by decide) (by decide) Ex3150.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H2_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness5600
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3375
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness3150
