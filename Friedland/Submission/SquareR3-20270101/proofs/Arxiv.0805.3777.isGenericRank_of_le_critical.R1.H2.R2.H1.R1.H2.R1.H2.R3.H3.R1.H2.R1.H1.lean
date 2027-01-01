import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1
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

namespace Friedland.Binary.Ex1000
def P : Array Point := #[(865,395,777),(912,431,42),(266,989,524),(498,415,941),(803,850,311),(992,489,367),(598,914,930),(224,517,143),(289,144,774),(98,634,819),(257,1011,932),(546,1007,723),(830,617,924),(151,318,102),(748,76,921),(871,701,339),(484,574,104),(363,445,324),(626,656,935),(210,990,566),(489,454,887),(534,267,64),(825,941,562),(938,15,96),(737,861,409),(728,845,804),(685,641,2),(627,506,848),(889,342,250),(748,334,721),(892,65,196),(940,582,228),(245,823,991),(146,823,557),(459,94,83),(1018,328,897)]
def ops : ℕ := 0x1002004003005fff00700600c00800a00900b00e00d00f01101201001301601401801a017015019fff01c01b01f01e01d022020025021fff02802702602902b02302c02a02d03202e02f030033031034ffffff03703603503903803a03b03cfff06703e03d03f04106406806506606906afff06b06d06f06c07006e040fff07107307407807207707b07507efff07607907c07f07a07d08408208008508108708308608908a08b08f04208c095fff08d09108e092094093090fff09809b09609709a09909c09f09d09e0a00a30a20a10a50a60aa0ab0460ac0a4fff0c80c90ca0cb0cc0ce0cd0d10cf0d2fff0d50d00d30d40d60d90d70d80db0da0de0dc0e20e00a7043ffffff0dd0df0e10e30e50e70e80e90e6fff0e4fff0ea0ed0eb0ef0f10f30ee0f00f50f20f70f40f90fb0b10480f80fafff0f60ff0fc0fe1001040fd102fff10110310510610810a11010e12d12c12e12f13110f1321120ae047fff13404a13313513613013713a13c04dfff13913d13b13e13813f14614414014214114314814714910b0a804414514a14b15314f14c14d14efff151fff15415215515715a15b15615815e15915f15c15d1601611621140b004cfff16316416516916816a16c16f16bfff17316d17417617219119319419019219619519719819a1791150b204e17afff19b19919d19e19c19f1a01a4fff1a21a31701a71a81a51a11a91aa1ac1a61ab1ad1ae1b01751110ad0491b21af1b6fff1b51b11b31b71b81b91c21ba1bb1c01bc1bffff1bd1c11be1c51c31c41c61ca1b41500ec088024fff1071c91c81c71cb1f71cf1cc1cdfff1091d21d61ce1d41d81d71d91f51f61dc1f41f81fa1d016e10c0b50511fb1f91fffff1fc1fd1fe201205202203fff20420020720820c20920b20620a20e20d20f2101da1771130af04bfff2111d117d21321421221521a217178fff2161d321821d21e22021b21c21922122621f2231e117f11b0b7053fff22222422722522922b22822d22afff22c22e2322332312352c823623023b2382c72592341db17e11a0b6052fff23723d24523c23a23e24025825afff24723f25b25c25d26025e26325f26426226526d2461e21861220be05a267fff26626826c26e26926f2d22d326afff27027127227627327827727a2793342d027c2441dd17c1160b40501ea28b27bfff27d2bc28a2be27e280fff1e028128c2842d133f2d92c628d2c13212bf2942481de1801190b8054118fff28327428228628e2a02bd2c0fff11c28828f2cb32a2952d433e3203853382db29f24e1eb1871230bf05bfff2912da2ca2c52dc2ce2e532439829e2c42defff2e42e63433352c93253842962f02972391d517110d0a90452cf2d82a2fff2d52e72f130430330229afff2a52e82f42ea2e02d62cc2c22dd32b3062a424a1e318211e0ba056fff1e62852e22df33633a39a3993a2fff1e42a92ef30d35d34939b38f3863a33392f928724f1ef18b1270c305ffff2982f22fa32f32e38e3ae3ad3a5fff3262ec2923423303a439c3923873b03442f62902541f018c1280c4060fff16622f34e34834c2ee322353352fff2f824135e16734a34033732c32339035430e2a82501ec1881240c005cfff2a629b2b82a12aa2ab2b42b32b2fff2ac2a329d29328927f27526b2613883562fb2b52511ed1891250c105dfff24230536c34d36a32d3683673662532edfff2e33582e934533b33132739136b30b2a72431df17b1170b304f2fd2fcfff30830730a30f318317316fff30c3092ff2f52eb2e12d72cd2c33ac35c31a2b62521ee18a1260c205efff3593603623613a63cd3cc3cb3cafff34b3693413553af3a939f39538b3d135f3192b92551f118d1290c5061301fff3c72fe2993c43c33c23c13c031cfff3d029c3003b23a839e39438a3c63633122ae24c1e81841200bc0582b7fff3e53e431b3ce3e13e03df3defff2b03d23c83103b43aa3a039638c3e236d31d2ba2561f218e12a0c6062fff31434f37635737437337237137031efff36e36435a35034633c3323283b33773132af24b1e718311f0bb057fff38238138037f37e37d37c37b37afff37836f36535b35134733d3333293e638331f2bb2571f318f12b0c70632f73be3bd3bcfff3ba3b93b83b73b63e3fff3cf3c52f33b13a739d3933893bb3753112ad2491e518111d0b9055fff3dc3db3da3d93d83d73d63d53d43e7fff3d33c93bf3b53ab3a139738d3dd3793152b124d1e91851210bd059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 10 10 36 P 1075 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1000
namespace Friedland.Binary.Ex1089
def P : Array Point := #[(433,789,1553),(456,862,83),(133,1978,1048),(249,830,1881),(402,1700,622),(496,977,734),(299,1827,1860),(112,1034,286),(145,287,1548),(49,1267,1638),(129,2022,1864),(273,2013,1445),(415,1233,1848),(76,636,203),(374,152,1841),(436,1401,677),(242,1147,207),(182,890,648),(313,1312,1870),(105,1980,1132),(245,907,1773),(267,534,128),(413,1882,1124),(469,29,192),(369,1721,817),(364,1690,1608),(343,1281,3),(314,1011,1696),(445,683,500),(374,667,1442),(446,129,392),(470,1163,455),(123,1646,1982),(73,1645,1113),(230,187,165),(509,656,1793),(261,2044,1911),(251,224,618)]
def ops : ℕ := 0x1000fff00300200400500800600900a00e00f00700b00d00c010013fff01401701101201501b01601c019018fff01e02101f02302201d02002401a02802502702602902c03002b02a02dfff03202e02f03103403503703603803903afff03b03c03d04903e04203f04404004104304c04504704604804b04a04e04f04dfff05005c05205107a05605805a07b079fff07c07f07e07d08008208308408908108508a08608708f053fff08c08808b08e08d091092094093095fff09009609709909809a09c09b09e0a00a109d0ae09f0a30a20a40a505bfff0a70a90a60a80ab0aa0b10af0b20b5fff0b30b40b60b70b00b90bc0b80ba0bf0c10c00bd0be0c60c20c40bb0590c70c9fff0c30c50ca0d10f30cb0f20f5fff0f70f60f40f80fc0ad0fb0f90fa0fd0fe1001020ff1061011030d505e104105fff1070cc10910810b10a10d10f10c0d2110fff11211110e11411311511611711911c11b11f11a1180c8055ffffff11d11e120121122126123127124129fff128fff12a12c12b13012d12e13113513312f1341321361390d406013713afff13814014313c13b13f14414516bfff14114b14a17116c16f16d14c17016e1721741751e517614d0d305dfff1730d617717a17917817b17d17f1800d9fff17e18117c18218318518618718418c18a18918f18818b1420cd05419218d18e190191194195198193fff196fff19719919a19b19d19f19c1a01a11a41a31a21a51aa1a61a714e0d7061fff1a91ac1a81b11ab1b61ad1af1b01aefff14f1b31b41b51b21b81b71ba1bb1bc1b91bd1bf1c61c71c31520da063150fff1c41e41e61e71c81e91e81eb1ecfff1ea1ed1461f01ef1ee1f21f11f31f41f61f71fa1f81f51c91530e706e1fe1fb1f9fff1fc2061fd2012021ff269204208205203200209fff20a20b2e220e20726821027e20c19e1250ac033fff0cf0ce1c120d20f211212214215218fff0dc1c521321a21621721b21922021c21d21f22321e2221ca1510d805f22122526cfff22422626d26b26a2e42e1227fff22822a22922c22d22b22f26e23125d2e32f82732331cf1560dd064fff2321be14723623523c23423f24123d148fff2401c022e24224726125f35b25226026426527023e1cb1550e1068fff23923a25e2622372632d926626f277fff23827927427127527627827a2e528227b2812d628a2481cc1580df066fff27f28027c28928328c24a28d2862dbfff24329228b28428f2d728e2eb35c2953c82912e629424c1da1600e806f297fff2962982a12f729f2a22fa3662fb299fff2b62aa2a02b52a33672b735a2d82df3702f92ba2491ce1570de0651d92e72eafff2a72da2ed2ef2902f02ecfff1d02ee2f22dc30d37d37136535f3023013603182ac24b1d11590e0067161fff2b82852f52f636136a35d3d43d3fff15a29d29b2a52a42f12872a83033043d53752fc2ad2531db1620e9070fff3053063072bd30f30831635134f3df30e372350fff31031137b3873de3d63c93ea37c31b2ae23b1c21490d00572e03002c1fff2fd31231c33133032f32e2b1fff31932131f3143092fe2f32e82dd3e93543332bc24e1d215c0e306afff1d529a30b3243733773ec3eb3f53f4fff1d32a631d33939c3813ed3e13d73ca3f637632529c2541df1660ed074fff2af36838636b3803e24023e04003fffff36c3562ab38239d3f73ee3e33d83cc40438833a2c22591e01670ee075fff13d23038d38c38b31a326393392391fff32324439f13e38937e37436935e3523cb39433c2c02551dc1630ea071fff2be2b22d22b92c32c42ce2cd2cc2cbfff2c52bb2b42a929e29328827d2722673cd3963272cf2561dd1640eb072fff2453323ae3553ac3533aa3a93a83a7258317fff30c39831338337836d3623573f83ad3382bf2461cd1540db062329328fff33533433733d347346345344fff33b33632b32031530a2ff2f42e92de40139e3492d02571de1650ec073fff3993a13a33a23f9424423422421420fff38a3ab37f3954033fc3f13e63db3d04283a03482d325a1e11680ef07632dfff41d32a2b041a41941841741641534bfff4272b332c4063fb3f03e53da3cf41c3a43402c72501d715e0e506c2d1fff43e43d34a42543a439438437436fff2c942941e33e4083fd3f23e73dc3d143b3af34c2d425b1e21690f0077fff34238e3b93973b73b63b53b43b33b234dfff3b03a539a38f38437936e3633584073ba3412c824f1d615d0e406bfff3c63c53c43c33c23c13c03bf3be3bdfff3bb3b13a639b39038537a36f36435943f3c734e2d525c1e316a0f1078322413412411fff40f40e40d40c40b40a43cfff42641b31e4053fa3ef3e43d93ce4103b833f2c624d1d415b0e2069fff43443343243143042f42e42d42c42b440fff42a41f4144093fe3f33e83dd3d24353bc3432ca2511d815f0e606d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 11 11 38 P 1166 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1089
namespace Friedland.Binary.Ex1296
def P : Array Point := #[(69,2332,3472),(411,3129,259),(131,483,2030),(390,1842,1935),(334,1555,3231),(108,385,1999),(15,3660,3424),(200,1773,2489),(391,3143,9),(357,1825,1091),(370,3285,938),(303,3872,419),(462,1301,126),(12,105,2661),(278,38,3847),(452,1562,2812),(111,3970,1729),(372,119,2162),(114,3129,1794),(481,2031,2265),(120,1416,946),(347,897,3117),(236,3901,1187),(475,89,1705),(429,3754,2280),(473,2631,410),(96,2578,4066),(371,3523,1215),(62,3044,1363),(459,2956,3987),(365,2052,3836),(496,1729,2080),(425,3729,2746),(98,1243,1164),(301,3988,3615),(256,3467,3854),(259,1612,2413),(437,142,1968),(125,3047,3267),(207,1698,2723),(89,1504,2248),(452,2880,3178)]
def ops : ℕ := 0xfff001002003004005006007008ffffff00afff00900c00e01000f00b00d01101201301601501701401c01801bfff01901d01f02402101e02002302601a022025fff02702e02902b03002803302c02d02a02f03103203403503603803a039fff03b03c04103703d03f03e040042045043048fff04d04404a04904b05404604c05005504e05705905604f05a05805f05bfff05c06205d06106006406306d091068066fff06e09209009409309509609906c09809c09709a09d09b09f09e0a00a106b0a4fff0a50a60a20a30a80aa0ac0a70a90ad0ab0ae0af0b1fff0b00b40b50b20b70b80b60b30bd0b90bb0be0bc0ba0c305efff0c10c50bf0c00c20c40c60c70c80c90ca0ccfff0ce0cf0cb0d00d10d20d30d50d40d90d60cd0d80da0db0de0dc0df070fff0e40e60e80e50ea0e70eb0ed0e90ee0f1fff0f30f60f00f20fd0f40fc0f90fe12012112212312712512812b1240f7071fff12612c0ec12912d12f12a12e130131132fff1331361350ef13413713913a14613e13b13c13f13813d1401411420ff072102fff14414314814514914a14714c14d14b101fff14f14e15015115315215415615515715915815a15f15d15c1630fb074fff15e15b16216016416b16116516916a16dfff17416c16e16f17716617517617c17817917a17d17b17e17f181186100073fff18018718218318418918818f18e18c18d191fff1921941b01b11b31b41b21b71b61b81bc1c11b51bd1b91c219010306ffff1be1c41bf1c31c01cc1c81c91c51ca1d0fff1cb1cd1cf1db1ce1d11d41d61d81d71dc1d91d51da1dd1e01e2198104078fff1e51e41e31e61961e11e81e71ec1ed24cfff1931ee1ef1f02041f224220520820620920720b20c240241212199108076244fff24824324724624924e24a24d24524ffff25224b25025325425625125725925825525b25a25c25d25e20a19b10907918bfff06725f262263266260261268264265fff26b26706926d16826926a27026c26f26e2722742752772712101a610b07dfff21c2791f127627a27827327b27c27d27ffff1f328021128227e28128d28628328829428428528929528a22d19d10608429610d299fff29729c29a29d29829b29e29ffff2a02a22a32a10dd2a42a62ae2b02ab2d02d12d22d42d32b122b19c10c07cfff2d52d72d92d62da2d82db2dc2de2dd2e1fff2df2e32e22e42e02e52e62e72eb2e82e92ea2ec2f12f42ad20d1a411808628cfff2ef2ed2ee28e2f02f22f62f72f32f52f92b92b22fa2fbfff2ff2f82fc2fd3033003022fe30430128f1f41720e0052306fff30530930730830b30d30e30f31030afff31231131530c31940831831a4093fc3f031b40132531c2af2131a5114085fff31d31e3312ac32432632b3603f43f23fd3132b3fff33433031f32a3f132940b3163f53ff3fe32033e2b722119710707732f219fff2bb2b836332736136f36e379378214fff2c42a832833c34936433336236d36540040337133f2b521d195105075fff33d3373413693423f734034340a36640d220fff34632c37237037c3f941440240441140540f36c3322ba22819a10a07a344fff375fff2b43453813582c537a37b386fff34a2b62a734838737d38538837e373367fff4203cc3552c621e1a8115089fff29217032e32238a38d4163d03894214151a92bd347336391fff38b4233a840c42c3f34194383a93212911e91710e105134bfff39911639739639339439539239d390fff34d3ce0f83b439e39c39838438037436845c4243b63542c82161ae119088fff3aa3ba3b541b2224274443cf4464454803cdfff2233b045d37f3af42d41d43948d4814824493b734f2bf22919f10f07ffff3a038c31441040e3a141841749a49948c3593b83b93bb46143cfff42547448e49148549d4313a53172871f51670d7047fff0e22012001ff1fe1fd1fc1fb1fa1f91f811e22a22621720efff1f61ea1de1d21c61ba49843e3ac3232932021730e305341c3d146539f44bfff4a945e3ab4a64a54a43a2fff3d241a4483ae4bc43047849c4904844a84603d834c2bc22c19e10e07e3a33bd3d3fff4634624c04f045f4bd4ed4ecfff3a43d43bc46443f4c34334ab49f4934874f14793dc35a2c92181aa11a08a3562cafff3f84db3f64c14d843b4be4d54d4fff2a94f234e32d43a4c24224aa49e4924284864753d535d2cd2251ad11d08d338fff42642e4b74b64b54b442f4b24b14b047afff4f53394d64404c54294ad4a14954894b94343d93502be22e1a011008044108e4d12904cf4ce4cd4ccfff4ca4c94c8fff07b4ee4474d728b4bf4b34a749b48f4834cb4763da3572c721f1a7117087fff3dd43544c46f43246d46c46b46a46946847dfff4673b144d44343742b41f4134073fb4dd4713e13512c12311a1111081fff23e23d22422f23a239238237236235234fff23022721b20f2031f71eb1df1d31c71bb4f347b3df35b2cb23b1ab11b08b33bfff3c93c83c73c63ad3c43c33c23c13c035e3de3d6fff3be3b23a639a38e38237636a4d943d3c53352a52151850f5065fff44a4e94704e74da4e54e44e34e24e14e0477fff4ef44f4df4d34c74bb4af4a349748b4eb4733db3532c32331a31130834f7fff5012c04ff4fe4fd4fc4fb4fa4f94f82cefff4f64e64de4d24c64ba4ae4a249648a50246e3e23522c22321a211208245bfff45945845745645545445345245145047e472466fff44e44243642a41e4124063fa4ea45a3ca33a2aa21a18a0fa06a50350e50dfff50b50a509508507506505504fff5004f44e84dc4d04c44b84ac4a049448850c47c3e035c2cc23c1ac11c08cfff3ee3ed3ec3eb3ea3e93e83e73e63e53e4fff3e33d73cb3bf3b33a739b38f38337736b50f47f3ef35f2cf23f1af11f08f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 12 12 42 P 1384 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1296
namespace Friedland.Binary.Ex1331
def P : Array Point := #[(664,1942,309),(809,1334,99),(149,1682,1098),(193,749,1194),(119,1864,1040),(440,77,177),(889,857,144),(493,186,1129),(870,122,1694),(1159,254,1941),(458,1292,1285),(1194,1941,127),(1182,1200,813),(102,2000,453),(96,1141,1759),(273,594,859),(296,1108,242),(1170,632,1148),(1672,1397,371),(212,1192,1170),(1309,385,763),(200,1122,1459),(129,1156,123),(1268,422,1017),(1394,1089,876),(1592,644,954),(1200,1892,929),(741,614,509),(1627,369,1432),(1598,500,168),(1177,615,1076),(1014,1793,704),(1494,920,590),(1248,2008,150),(242,1049,857),(338,1551,701),(312,1912,1002),(864,81,1971),(1369,159,1566),(1143,1174,1617),(1793,1676,643),(697,1424,718),(1218,1018,1188)]
def ops : ℕ := 0x1ffffff004002000005003009006008fff00e00700a00b00c00d01000f01301401601101201a01801501901701d01e01ffff02201b02002301c021024026025fff02702802902a02b02c02d02e02f03103003203303403903e03503a03703b03803cfff03603f04103d043042044048046fff04704e04504b04f05105004d05207905907d07b07c07a07e07f080081083053fff08208408508608808708c08908b08efff08a08d08f09109209009309509409609709d09809a09909b09e09c0a209f054fff0a00a30a10a40a80a50a60a90aa0a70ab0ac0adfff0b20b00b40af0b30b50ae0b10b60b80b70ba0bb0bc0bd0be0bf055fff0c40c70c00c10c90c60c80ca0cd0cc0cb0d20f20cefff0f30f40f50f60ff0f80f90fc0f70fa0fe0fb1011001030c304a104fff1060fd10510710210910e10810cfff10d10a11010b10f11111211311411511611a11b11711811911d11e11c0d1058120fff11f12312112212512812612412bfff12c12712a12912d13112e12f13313013613913713413813a13c1401350d405b13ffff13d14514214314616b17016e171fff16c16d16f17317217417717517917617b17817e17a17c17d1801821410d305a183184185fff17f18618818918b18718afff18118c18d18e18f19019119219419319519619719819b19919f19a1440d505c1a0fff19c1a419e1a31a61a71a81a21a51a9fff1aa1ae1ad1ac1af1b01b21b51b61b31b81b91b11ba1bb1bd1c014b0d605d1c3fff1bc1e41bf1e61be1c51e51e71f1fff1e81e91ec1ea1eb1ee1ef1ed1f01f21f31f41f51f61f71f91fa1c61470d705efff14d1f81fc19d1fd1fb1ff20020320214afff2071fe2012041a120520a20920b20620820c20e20d2102121c41550dc06320f14c215fff21121321621421721821a21914efff21d21e21c21f22121b22022222322722822922622a2251c914f0d805ffff25d22c22e22f26023c25f25e261263262264fff26526626726826a45a26926c26e26d27026b26f27123d1ca1510db062272274fff27327627727544427927844127bfff27a27e27d27c28146227f44c44528348f28428228028a2411c81500df066285fff28828c23128628928d28b28e290fff29429123329329529228729729b28f29844229629929f29a23f1c71570de06529cfff29e2a12a22a42a02a344346344d2a8fff2ac2a52a72ad2aa45745944e44a2b545b2d62ae2ab2b62431ce1580e00672affff2b12b92d92b72da2ba4ba3532d8fff3ca2db2d72e234f2dc3502e13514bc4e04653df2e42e529d2241ab1320b90402e6fff35a2e32e74bf2ec35835c4c54c72ee2ddfff2e83723c84644c62f34c84bb4d046e3cb3632ed2bd23e1cb1520d90602322ef2f82f2fff2f135b35d35e366365fff2403712f72fa2fb3022f92f03603554d24663e93672fc2c02421d01600e706efff36b1d930537023637f37e37d37c37bfff1cd38123435237330337836d3623574db46f3d53833042c12481cf1540dd064368fff3d43c93de4d33d64464bd4d14dc3d33ccfff3cd4703d74d54dd4d44c944f4be4553d83863062be2451cc1530da061fff384387307376252374388391392393fff24739430d39638938037536935f3544e64713ea39c31b2bc2551d11630ea071467458fff46b46d4e74de4ea4df4f24fcfff45145c4784724f14e84e34d84ca4c24e94763eb39f3092c22441d21560e1068fff1d34ee2462b84fd4f34f44fe5135121dcfff2bb2354ff4f54eb4e24d74cc4c151747a3e039d3302c52491d415a0e206938b2ce38efff38c3f43f83f73f63f5420fff2bf3a738f3953ff3f93ec3e13d93ce4ed47c42238a30e2c424b1d61590e406b36afff3a439e3e43e33e23fa4013ee4023b0fff42336e3994033fd3ed3e73dc3d15144914003a23102c324a1d715b0e506cfff24c15d2fe2fd30831831133132f32efff15e33724d31231630b3002f52ea2df4f648e4243793392c824f1da1610e806f23730ffff31431331d32732631a324323fff33a33623931931530a2ff2f42e92de4f94794213a83282cb2531e01670ee075259fff51a5012c652251651551f51e51dfff2c95192385004f84ef4e44d94ce4c35204604293a033b2d225b1e21690f00772d44fa4cd52ffff51b52152b525529528fff5235182b05024f74ec4e14d64cb4c052a45042d3a93252cd2541db1620e9070fff4342cc33c3ef40442543943842c42bfff42e4262b23204053fc3f13e63db3d052c47b4363aa3412cf2561dd1640eb072fff50550f50e50d50c50b50a50950850753152651cfff5044fb4f04e54da4cf4c45104903f23a532c2b323a1c11480cf056fff48140722b31c47d48748648548448334225043f497fff48247746c46145644b50648c40839a3212a92301b713e0c504cfff41e41d32a41b41a41941841741641543742f42afff31e4093fe3f33e83dd3d251149241f3a13292b423b1c21490d00574934a2428fff33249e49d49c49b49a499333fff43a49548847f47446945e4534485244a04303ab33d2c724e1d515c0e306a414413412fff41040f40e40d40c40b40a43d43242741cfff4063fb3f03e53da3cf50348a41139731f2a622d1b413b0c2049fff34d32b33533433e348347346345344fff33f33832d32231730c3012f62eb2e052d49843b3ac3492d02571de1650ec073fff3bb3ba3403ad3b73b63b53b43b33b234bfff3ae3a339838d38237736c36135652748d4353b93432ca2511d815f0e606dfff3c63af3c43b83c23c13c03bf3be3bdfff3bc3b13a639b39038537a36f3643595324a34403c734e2d525c1e316a0f10784ae4ad4334abfff4a94a84a74a64a54a4fff43149f49448947e47346845d45244752e4aa43c3c334a2d12581df1660ed0744b94b8fff4b64b54b44b34b24b14b04affff4ac4a149648b48047546a45f4544495304b743e3c534c2d325a1e11680ef076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 11 11 43 P 1418 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1331
namespace Friedland.Binary.Ex1584
def P : Array Point := #[(1171,134,1757),(989,2368,61),(423,1895,3332),(1007,3374,1137),(1339,3321,657),(71,2133,2008),(672,312,1024),(1951,3903,3054),(2041,1480,183),(861,3524,569),(1236,1455,1564),(863,1162,3387),(1383,1075,1872),(358,2810,1242),(1356,1486,545),(936,3146,3523),(2012,981,3971),(901,2513,1537),(91,2388,17),(483,549,799),(1928,3726,1241),(1099,1500,3163),(1840,984,1288),(1366,2249,1846),(893,1926,267),(1338,2395,1330),(1729,2056,641),(1725,919,3973),(846,977,152),(66,2035,1234),(1676,2485,2695),(148,2186,3786),(1752,332,614),(788,2324,3874),(767,3740,2463),(307,463,3948),(1589,3167,396),(905,682,4023),(1654,783,3882),(715,1775,3976),(849,1826,1006),(1395,1126,588),(1265,2138,731),(1772,490,1094),(934,1240,676),(1353,2658,3863),(1682,714,3185),(361,1967,3166)]
def ops : ℕ := 0x100200500300800600400700900b00afff00e00c00f01000d01301101201601401701b01c01501801d01901a01f021022fff02001e02402802302502602a02702902b02c02dfff03002f02e03103203603303703403503803b03c03904003a03d03e04203ffff04104504304404604704804c04904a050fff04b04e04d05704f05105305505205405605905b05805a05c05f09009205d060061095091fff09309a09709409909809609b09c09efff0a009d0a20a10a509f0a40a30a70a80a60aa0ac0ae0ad0ab0b00a90b20b10630b3fff0af0b40b50b60b80ba0b70bb0b90bd0bf0bc0befff0c30c00c60c10c20c70c40c50c90c80cc0d00ca0cb0cd0ce0cf0d40620d30d1fff0d60d70d20d50d90db0da0d80dcfff0df0dd0de0e00e50e10e40e20e30e90e70e80eb0e60ec0ed0ef0ea0f00f10f20650f50f3fff120123122121124126128125127129fff12c12d12b12f13412e13012a13213113313513613713813913c13b13a0f606613f13efff13d14014314214514414114714614afff14814b14914d15214f15014c14e15415315515715115a15c15815b15d0fc06cfff15915616315f15e162160161164165166168fff16a16716916b16e16f17016c16d17517117217617c17317a17417d1770ff064fff17818317917b17f1801841811861b21821851b0fff18c1b41b11b61b51b31bb1b71b81b91ba1bc1bd1be1c11c21bf1870f7067fff1c41c51c01c61c31c81c71ca1c91cc1cd1cb1d0fff1d11d51cf1d21ce1d61d71d31da1d91d81db1dc1de1df1dd1e318f1000701d41e01e2fff1e41e71e11e51e61e81f01f3fff1e91ed1ea1eb1ef1ec1ee1f11f41f21f61f51f91f81fb1fd1f71fa1ff188101068fff1fc2012022002032042051fe20820720620920d210fff20a20b20c20f21421221121721521621f22021321c24521b18b0f406bfff240218241242246247248244243221249fff25124b24a24c25024d24e25424f25325625825725525225925b25a228191108071fff25d26225c25f26125e263267260264265fff26626826c26927226e26a26f26d26b27027127427327527927627a21d18d0fd06d277278fff27b27f27c28527d27e286282284283280289fff28728828128a28b28e28d29328f28c2922902912972942191890f8069fff29629529829c29b29a2992a029f2a129dfff2d12a32a22d32a52d52d02d22d62d82d92d72d42da2df2dc2db2a62221900fb06ffff2e02de2dd2e22e52e12e32e72e42e82e6fff2ed2e92ea2ec2ef2eb2ee2f12f02f22f32f42f92f52f62fb2f72af2361981020862f8fff1922fe2fa2fc2fd2a82ff3023003011a6fff3082ac30330430630530b30730e30930a30c30d31030f3152b82291991090722b03162b2311fff31231431831931331731b2ad2b1fff31a31f32032231c31e32632132332731d3243283253292b3223193103073fff32b32d32a32c33132f33233533033c3f0333360fff3563613653663633623673f136936c36836b36e36d33e2ae21e18e0fe06e37136ffff37337237437a37737837937b408fff37d38338037e3853843f23814093fc3f338c3f44814023903372c42341a4114084386fff07938738b38a3893f539239c484480fff07839139339d37f3973f63cc39f39e3f83f73f93fd3ff38d3342ba22a19a0f907a3403fa33ffff3ce3fb3fe40140440340042c354fff33640540640740c40f40a40b40d41140e41241042e3d13412b922e19e10e07e414fff2c641637533b41541741848e48d48cfff2be41334a41b42241c41a4a74823a948342042448f42f3a33572c72371a711608741ffff42742641d42142542342842a42943242b430fff43339642d43443141e43543743643943843a43c3d23422b4224194104074fff43f43b43d43e44444545044644745145e452fff45348544c44049b45c4a44585ac4b04985244b345f3a133d2bc22c19c10a07c2abfff4484903b44544945a04604923a85dcfff3aa3a42a74494634554b149949a5ad49c5a146149d45d3cd3442b62261961060763b6442fff4884624864914a64a94b24a54be4763b5fff49e4bc4b54bd4b84ac4a04954895c44c44d54643cf3452b522519510507539b2a93993983a23a5395fff3ab3ad3c13aefff3a73d02a43b73ac3a039438837c3703645af4a84bf46b3af3462bb22b19b10b07b348fff3b14c84434413b94654d74874d4510fff34b4933bf3b84664c054044a52851c5125a35304ec4783c03582c82381a8118088fff3c34565483434b44b65a45b051e5c55c738f34cfff5134a14b75d04c53c251f5b15a55d44cb4e34673c43472b7227197107077fff3c645951845749f3b051454f54e511558fff3b357e3cb45b4d654c54146852951d5175dd5594e247a3d835a2ca23a1aa11a08a520338fff4b93c74c15bd5bc5bb5235b95b83c8fff4aa3394c24c95c85d25c64c35ae5a25ba52a4ca46a3da34e2c12311a110c081474fff4ad4d04cf4ce4cd4cc4ef4d84d9504fff46c4f04e04db4d24c64ba4ab4a249648a5c957c5054753d53552c52351a5115085550fff3bd4e44f254d5d15e05d35de5e16003bafff5844e84dc5535e45d85cc5c05b45a85df5604f44703d43502c02301a0110080fff46e11153c5064ae419538537536535534117fff57d4e144f55b55754347752b52751b60153f4ed4693d93492bd22d19d10d07d54bfff4d15f03dd53b5d55ec5eb5ea5e95e8508fff5806023bb55a5e25d65ca5be5b25a65ee5424ee4723de3512c22321a211208253344bfff56c52f4da46d52c567566565564fff4715834e744d55c55454453d53152551960456850b47b3dc35b2cb23b1ab11b08b3d74e9549608fff61e5ed61c60361a6196183d3fff55f6075475ef5e35d75cb5bf5b35a761f56b4f346f3df34f2bf22f19f10f07ffff4f557f61461361261161060f60e60d60cfff61b56360b56f5f35e75db5cf5c35b75ab61758550747f3db35f2cf23f1af11f08f57bfff5555615774e64e557457357257157050a4f6582fff56a55e55254653a52e5225166065764ea45a3c933a2aa21a18a0fa06a3effff3e13e03eb3ea3c53e83e73e63e53e4fff3e23d63ca3bc3b23a639a38e38237636a62057850c47c3ec35c2cc23c1ac11c08c62f4f1fff62c62b62a605628627626625624fff6216156094dd5f15e55d95cd5c15b55a961d57950d47d3ed35d2cd23d1ad11d08d587fff59159058f58e34d58c58b58a589588fff35258657a56d56255654a53e53252651a62d59250e47e3ee35e2ce23e1ae11e08efff5025015004ff4fe4fd4fc4fb4fa4f94f850ffff4f74eb4df4d34c74bb4af4a349748b6235935034733e33532c32331a311308359f59e59d59c59b59afff598597596595594fff58d58157556955d55154553952d5215156295995094793e93592c92391a91190895fffff5fd5fc5fb5fa5f95f85f75f65f55f462e62261660afff5f25e65da5ce5c25b65aa5fe56e4de44e3be32e29e20e17e0ee05e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 12 12 48 P 1679 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1584
namespace Friedland.Binary.Ex1728
def P : Array Point := #[(3459,1578,3105),(3647,1723,166),(1061,3955,2095),(1991,1659,3762),(3211,3400,1243),(3965,1953,1467),(2390,3653,3720),(895,2068,571),(1155,573,3096),(389,2533,3275),(1027,4044,3727),(2182,4026,2889),(3319,2466,3696),(602,1271,405),(2990,303,3682),(3484,2802,1353),(1934,2293,413),(1450,1779,1296),(2503,2624,3740),(838,3960,2264),(1954,1814,3545),(2136,1067,256),(3298,3763,2248),(3752,58,383),(2948,3442,1634),(2910,3379,3216),(2737,2562,5),(2507,2022,3392),(3554,1365,1000),(2992,1333,2883),(3566,258,783),(3757,2325,909),(978,3291,3964),(584,3290,2225),(1835,374,330),(4069,1311,3585),(2081,4088,3821),(2005,447,1235),(2258,1193,2895),(512,2243,1363),(3337,3778,2214),(833,3948,3275),(2471,2242,2407),(1179,1823,376),(2443,3269,1577),(1299,2358,992),(1190,754,776),(3365,765,136),(2510,4020,2690),(1066,1952,283),(368,2781,3104)]
def ops : ℕ := 0x1ffffff00200300000400700bfff00600800c00e00500900a00d01101001200f01501601301801401c01e01701b01f01901d01a022fff02002302502702102602402802afff02902b02f02c02d03003102e03303203403503703603803c03903b03a04003f046fff03e04103d04204704504904304804a04bfff04e04f04c04d05005205105405505305805605705905b05e05c05d05a06209209005f091094095096fff09309709a09b09d09c0980990a1fff09f09e0a20a00a40a30a50a60a90a70a80aa0ac0ad0af0ab0ae0b00b20b10610b80b6fff0b90b50b30b70bd0bf0ba0b40be0bc0c3fff0bb0c00c10c20c40c70c50c80cc0ca0cd0cb0c90d20c60d10ce0cf0d00d90630d30d5fff0d60df0d70da0db0d80dc0dd0e0fff0e30de0e40e10e20e60e50e70e80e90eb0ec0ed0ef0f10ee0ea0f31210f21200f0060122fff12512412312712b12612c12912812efff12d12a13012f13113413313513613813713913213b13a13c13f13e14013d1410f7067144142145fff14314614714a14e14b14914c152fff14815414d15014f15115715315515615815d15f15915c15e1601661621610f5065fff16716916816316c16b16a16d16e16f173fff17117417517217617017817b17718117917a17c17d17e17f1821871831801840f4064fff15a1b01b11b21b31b41b51b81b61b91b7ffffff1ba1bb1bc1bd1be15b1c01c31bf1c41c61c21c5fff1c11c71cb1c81ca1860f6066fff1c91cc1cd1ce1d21cf1d11d01d31d71d4fff1d51d61d81da1d91de1db1dc1df1dd1e41e01e21e11e61e31e51e71e81eb1850fc06c1e9fff1ed1ea1ee1f11ec1ef1f21f51f31f6fff1f01f91f71fa1fb1f82001fe1fc1fd1ff20920320220120420520720821118f0ff06ffff20620b20c20e20d20f20a24121c243210213fff24421421524024224824624724524924c24a24b24d25224e24f251220190100070256fff25325925425525025825725a25d25b25c25e25ffff26026426126226326726526826d26626f26926b26a26e27021a18a0fa06afff26c27127227427b27527827327627a277fff28227c27d27e28527f27928128328c28028a28828628728b28928d29221218c0fd06dfff28e29628f29329029729429829129929529cfff29a29b29f29d29e2a72a02a22a12a32d02d22d12d32d52d42d62af2161911010712d72d82dbfff2da2dd2df2d92de2e12e02e32e42e22dcfff2e82e52e62e92eb2e72ea2ed2ef2ee2f12ec2f02f22f42a42181880f8068fff2f72f52a52f32f62fa2f82fb2fc2f92fdfff2a62ff3022fe30030130430530330830b30630a30930c30f30730d2b021d18d102072fff30e31031231131331a31531631731831bfff31c31e31d31932132332031f32232432532632732c32a32832b3292ac21e18e0fe06e32d330fff19233f33233433133336636333cfff33633536136036216536836536c36736936a36d36437036e36f33d2ad21f193103073371373fff36b21737237437637537937837a37d221377fff37c37f37b37e3803813833853863843873823883893382a82191890f9069fff2ae33938b38d38c38f38a39038e391392340fff3932a939439539639939c39a3973983a139b39d39e3a039f3412aa2231951050753a53a9fff3a23a33ad3a63a73a83ab3ac3b03aafff3b13ae3b23af3b33b43b63b83b53ba3b93b73bc3bb3be3bd33e2b2225196106076fff3c12223bf3c33c03c43c23c53ca3c83c6226fff3cc3ce3f03d03d13f33f13f63f23f53f83f43f73f93fc3cd3452b32281981080783fa3fd3fb4023fe4004014033fffff404405fff40940640b40740840c40a40d40e41340f4104114124144163d43422b1224194104074fff41741541c41b41941a41e41841d41f420fff42542142342442242642742942a42842b42d42c43042f4313d53462b6229199109079343fff42e43243643843543943743c43b43dfff43a43e33a44144043f44544344444244744644c44a4814483d23542b52341a411408444944e450fff43344b45145248244d491453454456455457458459fff45a45c45e46045d46148045f4624343a43142841f41640d4044fff2b93cf48348448548648748848d489490fff2b43d348c48a48f49248e49349549449849949b49a49c4753e43552c52351a511508546849649dfff49e49f4a14a24a04a44a64a5474fff4a74a94ad4ab4a84aa4ae4b14ac4b44b04b54b24b34633d63442ba22a19a10a07afff4b63c73374b74bd5114b94ba4d55294b8348fff4c03c94bc4be4bf4c24c15104c45144c34c85124cb46a3d834a2b822e19e10e07efff4c93494ca4c54d751551d4c652152a4cdfff34e4da4d44db52c4d651351c51e52051651f52d5344d94693d934c2bc22c19c10c07cfff4d84ed4e051a52651b46c52752253652efff46452b4cc5174f054052354154d6315a46305385284ec46e3e83582c42381a81180884d0fff4dd4dc5375435355bb5a35395b95424cefff4ef53e4de52f53a5455c45335445a05585c554c4e246b3da34b2bb22b19b10b07b3e554b546fff53b54e5595b05af55d5a15acfff3db55154f55755b5df5a75c75bc55c5a66545b25624e346d3dc34d2bd22d19d10d07d2c8fff4f24e453255055255e5a263263d63cfff2be4d24ee5535b45c655f6565a863f6336575e055a4f44773e73572c72371a7117087fff5645d15d05655d65d35be64b64a64964857c5ad5b8fff5665b35c86606555dc6405d464c6005704e545b3cb33b2ab21b18b0fb06b53f54a4f5fff54756356958057f57e57d5884e8fff56857256c56055454853c5305245186625ca5824f84703dd3502c02301a0110080fff3e04cf5565735d25d866466366e66166cfff3de4fc56a58c6045ec66565864d6416346705d75744d14783eb35b2cb23b1ab11b08bfff4e65dd5e85cb5e265967c66d67a679678fff5cc5c04e15e45e366f66665a64e64263567e5eb56e4fb47c3ec35c2cc23c1ac11c08cfff32e44f5f05ef5ee5675f85f75ae5f55f4fff57146560232f5ea5de5d55c95ba5b15a563e5f658a4f94763e63562c62361a6116086fff4f64e950c4f14fa4fd508507506505504fff4fe4f34eb4df4d34c74bb4af4a349748b6365fa5755094793e93592c92391a9119089fff4665816145bf6125bd61060f60e60d60c47b589fff6015fc5e95e55d95cd5c15b55a96716135874f74673d73472b7227197107077577576fff58458358658d598597596595594fff58b58557956d56155554953d53152551967b60359a50a47a3ea35a2ca23a1aa11a08afff5fd6066086076726a16a069f69e69d69cfff5ed6115e15f967d67566965d6516456396a560559950d47d3ed35d2cd23d1ad11d08d57bfff6995784e769669569469369269169059cfff6a44ea57a68067466865c6506446386986095905004723e23522c22321a211208250bfff6bd6bc59b6a26b96b86b76b66b56b4fff5026a669a58e68267666a65e65264663a6ba61559d50e47e3ee35e2ce23e1ae11e08efff5925f16205fb61e61d61c61b61a61961859efff61660a5fe5f25e65da5ce5c25b65aa6816215915014713e13512c12311a1111081fff62e62d62c62b62a629628627626625624fff62261760b5ff5f35e75db5cf5c35b75ab6be62f59f50f47f3ef35f2cf23f1af11f08f56f68e68d68cfff68a6896886876866856846bbfff6a369756b67f67366765b64f64363768b61f58f4ff46f3df34f2bf22f19f10f07ffff6b26b16b06af6ae6ad6ac6ab6aa6a96a86bffff6a769b68f68367766b65f65364763b6b36235935034733e33532c32331a3113083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 12 12 51 P 1833 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1728
namespace Friedland.Binary.Ex1800
def P : Array Point := #[(141,2495,11333),(154,27685,19849),(74,2843,16723),(238,11267,12876),(107,612,31912),(9,3400,27769),(114,21372,7367),(206,11455,2803),(128,10791,30064),(156,17770,13751),(215,23936,6533),(115,32018,5585),(57,14219,25695),(105,22095,25976),(176,18436,17155),(51,17814,22081),(109,9778,9119),(132,24592,7205),(210,13460,31413),(202,15483,16899),(37,24653,10063),(194,9808,19238),(182,21141,15447),(102,26902,20250),(218,25469,29337),(26,23956,30725),(228,12034,28098),(36,8654,4916),(177,11164,26279),(18,18092,13038),(42,13602,20486),(168,13960,15290),(73,30648,20234),(169,5102,10520),(191,28669,27671),(179,31894,31698),(163,24063,23948),(248,22097,6725),(172,9122,499),(249,24742,717),(103,30270,13578),(234,17975,4454),(112,4941,9510),(235,311,31448),(224,28497,1584),(186,1294,24897),(166,10088,3950),(2,30833,20575),(133,28909,1918),(243,1264,16870)]
def ops : ℕ := 0x100400200300700500600800b00900a00c00f00e013010011fff01201501901601400d01f01701a01802001e01b01c01d02102202302602502402afff02802702902b02d02c03002f02e031fff03503203303403803603903a03e03b03704003c03d03f043042041045049044046fff04704a04b04804d04c04e05205004f051054053058fff05c05505705a05f05b05e05606106006205d06406305906606506a06806c06706b06d06906efff07407207306f07107907507007607707d07efff07807a07b07f07c08008208308108808508908708b08c08d08a09008e08f092fff09609109309409909809e09a09d0970a509c09f09b0a10a70a60aefff0a00a80e70a30e10e30e40e20e50e60ea0e80e90ec0ed0eb0ee0a20ef0f20f00f3fff0f40f10f90f50f60f70f80fd0fa0fcfff0fb0fe1010ff10010210410310510610710810a11010d10910c10e11310b1120a4fff10f08411411111611511711811911a11b11c12011d0aa11f11e121122126fff12712312412512812912a12d12b12f12c13612e131130086132fff13413813913313513713d13f13a14313b13c14213e145fff14414614014714114c14814914a14d14b14e15014f1511551521531560ab15715afff15415815915b15e15c15d16015f163165161fff16916616716216416a17116816b16d16f16c17216e17b17017317517717917d0af0b4fff17c17817e17f18017a181183182188186184185fff1870b118b18918a18c18f18d1961901c21c41951c71971c61c31c51c81ce1990a91c91cb0b71d01cafff1cd1cc1d21d41cf1d11d31d51d7fff0b51d81d91d61da1dc1db1e11de1df1dd1e01e31e71e21e51e41e81e61e91980b61eb1ed1ea1ee1f21f7fff1ef1ec1f01f41f61f31f51f11f8fff1fa1f91fb1fe1fd1ff2031fc20220020520120920720420620820a20c1a50b820b20dfff21020f20e211213218212214215216217219fff21b21e21a21c21f21d22022322222522122822422722922622a22b22c22d1920b9fff22e22f23023123223423323723523623923a23e238fff23b23d23c24124224024423f24524624324924724824a24c24d24e24b24f19a0bbfff19b19c25025125325225425925a25825525b25f25cfff19d19e26025e26125d26226326926426526626726e26a26826b26c2a326d19f0bafff2a42702712a62722a82a52a72a92ab2ad2af2aa2b3fff2ac2b02b22ae2b42b72b92b52b62bb2bd2b82bc2ba2be2bf2c12c22c52731a10be2c3fff0ac2c72c42c82c62c92ca2cc2cd2d02cb2d22d12d30bcfff2ce2d42d62d72d52d82d92dd2db2da2e02df2e12dc2e32e72e22761a20bdfff2ea2e41a62e82e62e52eb2ee2e92ec2f12ef2f02f2fff2f32f51912f42f62f72f92fb2f82fa2fe2fd2ff3033013043023083062791a00bf305fff30030730a30c30930d30e30f317310312313316311fff31831531931431b32031d31e31c31f32132332632532232e3243272771a90c0fff32a32832b32c32f33133332d33933433533a33c38433efff33b33d38738638538838938a38b39438d47639038e38f38c3933572781a30c233ffff39639839539739b39e39a39d39939c3a239f3a3fff3a43583a53a63a83a93aa3ac3ab3a73ad3af3a03913ae3b23b63b535927b1b30d2fff0b027a3b33b13b43b73b83be3bb3b93ba3bd3bc3c40c1fff27d3c03c13c23c53c33d03c63c73c83ca3d13cf3d23d33d43d535a27c1a80c33d60c4fff3d83da3d73d93db3de3dc3e03e13df3e23e60c7fff3e73e53e33e43e83e93ea3ef3ed3eb3f04654683ee3f23f83f535b2871ac0c5fff3303f33f73f13f43f63fa3f93fd3fe4863fc466474400fff4693ff40133240342046746a47546d47847746c46e47049240635c2821a40c9fff3cd3cc3cb4023c940940440740540840b40c41a40dfff40e41c40f41d41140a3fb3ec3dd3ce3bf3b03a139246f47d47b41b35d2801b50d4fff41436336847e41041847947c48347f46b484485636fff35e41f34248741e42142548848e43c48a48947a48b49449649742336027f1aa0d3fff36736636b42943943b41348d49549849a49949b4a1fff35f36142443833749349c49d4a34a94a24a54a84a44ab4a64aa42b3782941b60d527efff4b24ac4b14b34b04b44b94b54b74b84c04c14bafff4bf2834bb4c94c24c44c64c54c84cf4c74ce5554d155b4ed4de43f3752961b70d6fff41542a3404d03624ee4d35465565594a756463756543afff3643444d643e4dd4df5475836634fb54b63862763a5574ec42c36e2851ad0c843dfff4404ca4e74d74e24e04e34f14c34ef4e44d54fefff42e4454fd4ff4f04e14d24cb4bc4ad49e48c48047162958251b4563762951b40d7fff42d4412815005664e556756856965850362b628654442fff28442f5015945494fc58466566455856a63962a65758550a4493692881a70c6fff4b62894434e855a5865875915fb649648647646645298fff44654a4f359255c51e54d65666665b56b63d62e64c5894f644436a28a1ae0cb297377fff4224274e656c66a573574667673675682672fff2865a034343344750c5755af67a66b65564d63e62f6835fd51a45837b29a1b80d828dfff28e43044848f54e59654c5c35955985485bf5be299fff5c143245a25650d5b25a359958b57656d55d54f6815c652044e36d28c1ab0cafff37a4da4f44d84e950b5024f2506505519521538537fff36c51d5115074f74ea4d44cc4bd4ae49f4904814726845fa53a45937c29b1ba0d9fff50f53951f59a53b6856795975936766a26746a0688fff51c5a15135044f55795b068a67b66c65c64e63f63069f5fe53d45737e29d1bc0dbfff5081b944a42655e58a5a75885a55a45df5a25c25dcfff44b60050e4281745c45b35a659b58c57756e55f5506a35e053f45b37929c1bb0dafff52652552452352253052f52e52d52c52b52a52952853cfff5275105094f84eb4dc4cd4be4af4a049148247365d5ff53144f36f2911b00cd450532fff0cc57d57c57b57a5a857860d60c5a960a609fff0cf6015145dd4125c55b65aa59c58d57e56f56055168961053e45d37d29f1be0dd5c7540fff45f5e46a16e36e25e25e16df6de6dd6dc6dbfff44c5fc5b160b5c06a453468667766865964a63b62c6e05de54145c37f29e1bd0dc28bfff4534165c96a86a76a65c86b36b26b16b06af6aefff28f6e543560e4516a95b468b67c66d65e64f6406316b56025444603802a11c00dffff37044d5e56b66c66c56c45e36c26c16c06bf6be6bd461fff6e13455e66b46a55b568767866965a64b63c62d6c360f5364553722931b20d15b74db5abfff69a699698697696695694693692691690604fff6e65b96c76b86aa4d968c67d66e65f65064163269b6135334523712901af0ce45e542fff60562260362061f61e61d61c61b61a619618fff6116065155e74175ca5b85ac59d58e57f5705615526e46245434623812a01bf0defff34635435335235134134f34e34d34c34b34a349348382374365fff34733632931a30b2fc2ed2de2cf2c02b16c85e851243135026f18e0adfff4f95bb5ba5d75d65d55d45d35d25d15d05cf5ce5cd6216126075165e9fff5cb5bc5ad59e58f5805715625536b75d84fa419338257176095614fff6156f56f46f36f26f16f06ef6ee6ed6ec6eb6ea625fff6e75d96c96ba6ab69c68d67e66f6606516426336f66165354543732921b10d0fff5da5f75f65f55f45f35f25f15f05ef5ee5ed5ec5eb623617608fff5ea5db5cc5bd5ae59f5905815725635546b95f95184343562751940b3fff4637057047037027017006ff6fe6fd6fc6fb6fa6f9fff6f86e94376cb6bc6ad69e68f6806716626536446357076265454643832a21c10e06dafff6d86d76d66d56d46d36d26d16d06cf6ce6cd6cc7066f76e8fff6ca6bb6ac69d68e67f6706616526436346d95f85174363552741930b2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 15 15 50 P 1899 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex1800
namespace Friedland.Binary.Ex2025
def P : Array Point := #[(433,12624,24837),(456,13782,1327),(133,31637,16754),(249,13269,30089),(402,27193,9939),(496,15618,11733),(299,29218,29758),(112,16538,4564),(145,4580,24767),(49,20263,26195),(129,32351,29811),(273,32204,23108),(415,19724,29563),(76,10163,3237),(374,2417,29454),(436,22413,10820),(242,18344,3300),(182,14227,10362),(313,20986,29918),(105,31674,18106),(245,14507,28355),(267,8536,2041),(413,30097,17980),(469,461,3057),(369,27529,13069),(364,27029,25725),(343,20489,38),(314,16174,27134),(445,10917,7993),(374,10657,23057),(446,2064,6261),(470,18597,7265),(123,26325,31705),(73,26319,17793),(230,2989,2637),(509,10488,28675),(261,32702,30568),(251,3574,9878),(283,9539,23153),(64,17939,10904),(418,30221,17705),(105,31584,26196),(309,17932,19256),(148,14582,3003),(306,26147,12613),(163,18863,7934),(149,6026,6206),(421,6119,1081),(314,32156,21518),(134,15615,2264),(46,22241,24826),(67,28731,4901),(473,1267,27606),(42,29432,22916),(473,27177,17715)]
def ops : ℕ := 0x700100400200300000500600800900cfff00a00e00bfff00f00d01201001601401101301901801701501d01f01a01b01c01e022fff02002302102402702802502902602b02d02c02e030fff02a02f03203103303503803403903703603a03b03c04104303d03f04404203e045048fff04004604904c04b04704a04e05304d05405205005105504f05c057fff05605805b05905a05d06205e06005f06306106a06506906406b06d06606c068fff06e06707006f07107207307707407507a076fff07907b07807d07e07f07c08108408208008508608708808908a08b08c08d08e090092fff09508f09109409609909a09709809e09309b09f09cfff0a00a209d0a30a10a40a60a50a70a90a80e10b50aa0ab0e30e20e60e40e50ec0e80ac0e70ea0e9fff0eb0ed0ee0ef0f20f10f00f50f80f30f70f6fff0f90f40fa0fb0fc1030fe0ff1011020fd10010810b10910410610510710a10d0afffffff10c10e11111011211311511411611911710f118ffffff11a11c11b11d11e11f12212312012112712412912612b12512812c12a12e12d0ad13312f130132fff13113813513613713413913b13c13d13e13afff13f14014214114314c14414514714614a14d14814b14e14914f1501531510ae152154fff0b615515715815b15915615c15a15d15e16015f0b4fff16116216616e16316716916816c16b16d16a16f1711701721761751741730b717817bfff17f17a17717d17c18218317e186179180184fff18118718518c1881c518f18a1c31c21ca1c41c61c71cd1c91d01c81cc1ce1cb1950b81d1fff1cf1d31d41d51d71d21d61d81d91da1dc1db1ddfff1de1e01e21e41e31e61ea1e11df1e51e71eb1e81f11e91ed1ec1ee1ef1f01f41970ba1f21f31fafff1f71f51f61f91fb1f81fd1fc1ff1fe200201fff20420220320520620820a20720e20920b20d20f20c21121021221321721418b0bbfff21621521821921a21b21c21d21e21f220221223224fff22222622522722922c22822b22a22f22e23022d2312322352332372392342381890b9ffffff23623a24223f23c23b23d23e240249241243244fff24824a24c24724624dfff24f24b24e25025125225425325625725525a25825918d0bcfff25b26025c25f25d25e26126226326726926426826afff26c26b26e26f26d2a42a32a62a52702a82a92a72ad2ab2aa2ae2af2b32ac27719c0c52b0fff2b12b52b42b22ba2b82b72be2b92bb2c02b62bcfff2bd2bf2c22c12c32c62c42c72c82c92ca2c52cb2cc2cd2ce2cf2d02d12d22781990bdfff2d42d52d32d62d72d92dc2d82da2dd2df2db2de2e02e3fff2e12e22e52e42e62e82e92ec2e72ea2ed2eb2ef2f02ee2f12f22f42f32761960be18efff2f52f72f62f82f92fa2fc2fb2fe2fd3033052ff301198304fff30030630730a30230b30930c30d30f31030e3113083133123162711930b2fff31531431731931a31b31831e31d31f31c322320321fff32a32332c32432532732832b32d32932e32f33033333133233733433533627919a0bffff33c33a33833933b33e33f34034134334534234434633dfff34838634734e34934a34b34c38835938c38438538938b38a38d38735727c19f0c039038e391fff39238f39339439639539839939739a3a039c39b39dfff39e3a53a33a13a43a23a63a83aa39f3ab3a73a93ac3af3b434d2721910b0fff3ad3ae27e3b13b23b03b83b33b93b53bd3b73ba3bffff27a3bb3be3bc3c03c13c23b63c43c33c53c63c93cf3ca3cb3c73c83cd35027d19b0c3fff3cc34f3ce3d23d33d03d13d43d63d53d83d73d93dafff3583db3dc3df3de3dd3e03e13e23e33e43e53e63e93e73e83ea3eb3ef35a27f19d0c13ed3ecfff1a23f13ee3f23f63f43f53f03f33f73f83f9fff3fc3fa3fb4003fe1653fd4014023ff40440340540940840a40b40c40e35b27b1a00c6353355fff40d19041041241540f41141341441741b41635e19e35cfff41c41e41a42041d42342242141f42542742642442a4774293512731920b1ffffff28342b42d42e42c43342f430431438466432465281fff43cfff46843b46a46943446c46746d46e47446f46b4714784764393602821a10c735f362fff47047247a47547d48047947b47e47c48147f361fff36348448348748648948548a48b48848c48f49248d49349548e43d3662851a70c8fff4361a449843f49449043a49649949749a49f49b49d1a8fff44249c4a149e4a24a34a44a64a54a74a84ab4ad4ac4a94aa4b343e3682801aa0c94ae4b14b04b24b44b94b74bc4b5fff4b64ba4b84bb654fff4bd4c04bf4c14c34c44c54c24c84c74c64c94cb5474cc4d24ca4ce4493772871b50d4fff41844a4cf4d04d54d64d44d14d34d75484da4db4ddfff4d84d94354de4194e04df4e14e54e34e44e24e65494e74e95594ed4433672861a50c4288fff4ec4ee4f04ef4f14f24fb4f455754a5745764fefff4fc4ff2745004fd54654b55354c54d56554f55555a54e5565825194403692891b30d25504ea558fff40655b55c55e55d56256856456b56656a56744155f50a56956dfff56c57357557757857b5837087176275844e8407326245164083fff1a935d50156e57150457957a57d57c727586587735fff1a636450250658858058558958a59559158b58c70971863659350b4563752941b60d544c5055a15a0fff59462951a59259663862a72674570a458fff5a250c5a54f35a45a76285af65573672971a70c7446375a351f44736a28a1ac0cbfff58f35228b5985a85a65aa5b05b162b62e63a664656296fff5b33545995b65c25b75a962d5bf65763c63f6307396635c050d44836b28d1ad0ccfff59a44b50f59b5b25b45b85975be5b55c35c15ce5cdfff45051b5d05d15d25c55bd5ad59f59058157256355470b6395d45034573762951b40d3fff51c62c6585c666567244d66667371b765719737762fff44f63b5285c75cf63d66865966774773a72871c70d7666755d55204593792971b70d64f7fff50751e5c46455cc6476466776826816746a069f4f5fff51d5da5086765d669168367966a65b6486406317486a45d752944e36d28c1ab0ca3785df5dbfff64f64e5dc64c64b64a64965a65e6a165dfff36c5eb5fa5d36ae6a369068467b66c65f6506416327636cc5de51045b37a2991b80d7298fff52251159e5c867d66966d72b767738746772771fff28e4f95255e06976b55e17696a674b73c72d71e70f7756d35e352445d37c29b1ba0d9fff5ed6936945ef69969275a6857497577567557547535fb67c686fff5dd6956a97737686af74a73b72c71d70e7586cd5ec5124373562751940b35ae5bc52afff5b95e95e46016005ff5fe5fd5fc60a609515fff6035f25e75d85c95ba5ab59c58d57e56f56055177868861052f45236e2901af0cefff3714f65cb5f069669b787777776784774782781780fff36f52c5e560b6ce6b277976475b74c73d72a71f71078669a5f14f845a37f29e1bd0dcfff5136a26b068a6a876a79678379479379279179078ffff66e68c50e6aa6d078577a76b75c74d73e72e7207117986b360d52d46138029f1be0ddfff2654286b96b86b75e26c46786c26c16c06bf6be6bdfff5ee4446d12666b46a569868767a66b65c64d63e62f7596c360e52b45c37b29a1b90d8fff52651654252152e53053e53d53c53b53a539538537fff5315235185094fa4eb4dc4cd4be4af4a049148247372f6c65f353f45e37d29c1bb0dafff4456026e668b6e46896e26e16e06df6de6dd6dc6db46060cfff6cf6c86b16ab69c68d67e66f6606516426337886e56085274463652841a30c25f55f4fff60560460761161f61e61d61c61b61a619618fff60f6065f75e85d95ca5bb5ac59d58e57f5705615527956d262154045f37e29d1bc0dbfff6c96d56d76d67897c47c37c27c17c07bf7be7bd7bcfff6b66e36a76c579778c77d76e75f7507417327237147c86d46205434623812a01bf0de5f9fff7b95f65147b67b57b47b37b27b17b07af7ae7ad623fff7c75175f879a78b77c76d75e74f7407317227137b86d86145334543732921b10d0541fff7e67e56227c57e27e17e07df7de7dd7dc7db7dafff5357c97ba61279c78d77e76f7607517427337247157e36e76245444633822a11c00dffff6166ba6f56c76f36f26f16f06ef6ee6ed6ec6eb6ea625fff6e86d96ca6bb6ac69d68e67f67066165264363479b6f66155344533722911b00cffff7067057047037027017006ff6fe6fd6fc6fb6fa6f9fff6f76e96da6cb6bc6ad69e68f6806716626536446357e77076265454643832a21c10e05ea7ab7aa7a9fff7a77a67a57a47a37a27a17a079f79e7e4fff7c67b75e679978a77b76c75d74e73f7307217127a86f461353245137028f1ae0cdfff7d87d77d67d57d47d37d27d17d07cf7ce7cd7cc7cb7e8fff7ca7bb7ac79d78e77f7707617527437347257167d96f86175364553742931b20d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 15 15 55 P 2141 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2025
namespace Friedland.Binary.Ex2048
def P : Array Point := #[(183,25092,55038),(150,11967,14305),(43,12721,11101),(172,44673,6016),(181,49660,65454),(39,52848,46306),(73,47478,60436),(197,834,28927),(120,56740,47254),(253,41627,7576),(8,33876,11053),(246,32199,48441),(217,29112,44686),(78,32753,62458),(255,5579,45039),(195,16641,55264),(157,10336,44644),(84,62930,20012),(20,35527,42532),(94,43304,58569),(9,60597,14007),(81,22213,58641),(191,4562,20368),(25,16121,43590),(153,52368,10023),(210,55556,65011),(126,56344,18622),(69,36849,48680),(71,60599,12982),(24,37774,32403),(201,10111,42784),(37,21251,31428),(51,43935,39606),(250,51346,8609),(122,33125,16999),(131,50136,14794),(137,52188,15900),(22,41352,8954),(67,20539,42201),(139,42513,15100),(101,13537,52087),(79,26446,4361),(121,23760,54502),(84,16419,50757),(48,48701,37642),(212,28481,22374),(224,58062,16315),(232,24335,2213),(15,57084,29549),(180,20485,28755),(115,51565,50070),(23,2456,5341),(254,21495,46626),(105,53172,24659)]
def ops : ℕ := 0x200300100500400600700000800900d00a00bfff00c01000f01201501300e01101401701901801b01601a01e02101d01f01c023020022fff02502e02402702602802c02902a02d02b02f033030031032fff03403503703d03603803903a03b03f03c03e04104004304204504604904404a04704804d04cfff04e04b04f05005305605705105205405505a05905e05805dfff05f05c06006105b06306406206506706a06606806906b06d06c06e06ffff07207307107007507407707607907807a07b07e07c07dfff07f08008108208308508908708408c08808a08b09308608d08f08e090094092091095096fff09c09909709809d09b09a09f0a00a40a10a30a20a50a6fff0a80aa0a90a70af0ad0ac0ba0ab0b00ae0b20b10b40b80b30b70b50b90bb0bf0bd0b6fff0bc0c00be0c20c10c50c40c71000c81031010cb102fff10410610510710b10c10910810e10a11410d10f1101111121131161181191151170d011b11c11f11dfff11a12112012311e12212412512612712812afff12d12b12e12c12913012f13413113713313213513613c13813913b13d13a1400ca13e13ffff14214114514414714314614814914a14b15014cfff15514d14f15115315715215815415915615a15c15b15e15d16315f1611601641620c3165fff16616916a16816716c16b16d16e17116f170172174175fff17717317917617a17817b18117e17c17f17d18018818518218318618a1841890c6fff18718b18c18d18e19018f19619419119219319719519afff19f19819919c19b1a019d1a31a41a11a21a71a61aa1a51a81af1ac1ad1a91ab1b10d1ffffff1b01b51b31b71b41ae1b61b91bd1ba1bb1be1b81b2ffffff1bf1bc1c01c41c52001c22011c12021c320420620320520720920a20c20e1c70d3fff0d514e20820b20f20d21021121421621221321a2172150cdfff21821b21921c21d21e22121f2271c622322022422222822922522622e22d1c90d20c922a22bfff22f22c23223123323a23023423523723b236239fff23d0cc24223823c24124324023e24623f24724924c24824424b24a24d2451d30d8fff24e24f25125325025225625725425525825925a25b25c25d260fff25e26126225f26426326526826626e26726926a26c26f26b27127026d1ca0d4272273fff2762751c827827427927a27727e27b27f27c27dfff1d228028128228928a28328428629328528828728b28c28d2902912922942961cd0d6fff29529829729929c29a29b29d2a02a12a22a42a52a32a62a7fff2aa2a82ac2a92ab2ad2b02af2b12b22ae2b32b72b42b82b52b62b92bb2bc1d10d71cb2befff2c12ba2bd2c22c02c32bf2c42c62c72d22ca2c9fff2c81d52cb3012cc3002d030630230530430330730830a30e31030930f3112d11d40e031230bfff31431531831731631b31331e320322321323324fff32532632832933032a32732b32f33132e33333233433533633933833b3372d31d00d934033ffff33e34333a34234434634934134534834734f34afff34b34e35235335135835435535035635735a35935e35b36036135f3643622d41d90e31d6fff3633652d636736b36836636e36936a36f372371373fff1d737437537637837a2c537037737938038138738237e38438338838538e2d71e00e12d938bfff2de38f38a391389394390392401386400403402fff2d54072cd40540639340440a40940c40841141241740d4134104144153972e01e40e4fff41941841d41c41a42241642142642342042a428425427fff42942c42443342d43043443143543243943643743c50143843a4404413982e21de0e51e3fff39644343d44244850044444944744550344c4465021e1fff39544d44a45245045145345445545845745a51250445645c5114613992e11e70e9fff3a246046246346446546d4675063a450746846650851046a39afff46947046c39b47150947250551352047351551451950a5184743a12d81d80db0e7fff45d4793a347645947847747a475480481483482484fff4850de3a048648748c48d47d46e45e44e43e42e41e40e52350e5264903a52e41e50e61e931ffff31948849248949349748a49150b49851651750cfff1e63aa3a649449549c49649951b51a51c52152251e5295245275284a031a2e31e20f2fff3a952c3a74a252b4a14a852a52552e530563534560562fff3b03b14a44a34a54a653353253153653553753853e56453a5655694a73b22e91db0f028ffff53b53954154253c54054454654754354854556754afff54e54954c55255355528e56162155155755055456860255662255e4a93b42e51f00f4fff39f4ad55a4aa55955c56c57056a5825a1703566600610fff3ab4b357156b55849d57259256e5746266016126137026036615754c23ae2f01f20f32f357cfff3b357357957657757857b58558171357a701580fff58e2db5905913b65865835846625a054b6297227146097046115934e93c02f61f40f6fff48e4b04ac3b54ae4b24b14b74b64c54b44c44b54c14c03b84c6fff4c34b84ab49a48b47b46b45b44b43b42b41b40b7246205a24c93b72da1da0da3c2fff3c34b94cc61458757e5886165957217237527516043d03b9594fff4d05a46064ba5a56176077405b072071070075061d5964ca3c42ce1ce0cefff2e665d4bb4be55b6593ba6236566246546536526516502f4fff4c74d13bb6406605a36696646556446306286186087536805a64cd3c52e71ea0ea37f3befff0eb37b3ca3c93c83c73c63d23d73d43ce3c13e0fff0e23d13cb3bc3a839c38c37c36c35c34c33c32c31c30c7416705b44e03e12f11f10f1fff3d360d4d34c858961962d6416435b16666586726a16a0fff3e44e44ce5a75b369060561566765764562562761b60b7126745b24d23d52f71f60f7fff47e4bd47c4d44d84d94e64f74f64d54f44da4e24f14f0fff4e54db4cb4bf4af49b48f47f46f45f44f43f42f41f40f7546715e04f23bf2f21f30f54e3fff6314f362b59964963264764663564863364264d696fff4e14d65c06b06a769168167366365a64a63462a61a60a7116d05b54f83e72f81f80f8fff5a83ac5a95aa63a63963763863663d7346b17327317305975e1fff64b5b73af67765b6756656926996827257157057336a25c34d73da2df1df0dffff2ea6a558a4de58b6d158c6d76d27357447427727717705abfff4df5c15b66a629f6866766b67567467367267167067736d35e34e83e32e81e80e8fff5ae66a1cc3cc63b6685ac66d7a67557a47437a27a17a01f73e86d4fff5e46a459a6847746947577457377277177077a56b45c44cf3cf2cf1cf0cffff5b967d2eb67b67a6796786876c66856c46836b26c16c02f5fff6d95c26b76a869768867c66b65c64c63c62c61c60c7476c25e24e73e22ed1eb0edfff4eb6b35b85bb66c6b96b57677667657647637627617605c7fff6d56a35ba7a349f6b87766937587487387287187087686c35c64ea3e52ec1ec0ecfff5c568a3ec68b68d6897787a77c67757c47c37c27c17c03d9fff6da6aa6ba7aa59b69877776a75a74a73a72a71a70a7c76c75e74ee3ea2ee1ee0ee3de3eefff3d83db3e93eb3f83f73e63f53f43f33f23f13f0fff3ed3d63cd3bd3ad39d38d37d36d35d34d33d32d31d30d7a86d65e54f53f62fd1f50fd6ab5e96c5fff6bb77a6c8788787786785784783782781780fff6a96d87c86bc7a959868c7797697597497397297197097896c95e64f93f92f91f90f9fff5c86ad6ac6ca6ea6e96cb6e76e66e56e46e36e26e16e0fff5e86db6cd6bd6ae69568e67e66e65e64e63e62e61e60e7c56eb5ca4fb3fb2fb1fb0fb69afff69d69c69b78a7997987977967957947937927917906ce6e86de7ce6be7aefff78e77e76e75e74e73e72e71e70e79a69e59e49e39e29e19e09efff6ee6fd6cc6fb6ec6f96f86f76f66f56f46f36f26f16f0fff6ed6df6cf6bf6af69f68f67f66f65f64f63f62f61f60f7ca6fa5ea4fa3fa2fa1fa0fafff5be3fd59c5eb5fa5f95f85f75f65f55f45f35f25f15f0fff5ee3df5ce5bf5af59f58f57f56f55f54f53f52f51f50f79e6fe5fe4fe3fe2fe1fe0fefff7be1fd4bc5bc7ba7b97b87b77b67b57b47b37b27b17b0fff1ed5c97c94ed7ab79b78b77b76b75b74b73b72b71b70b7bb6ff5ff4fd3ff2ff1ff0ff4ff7fe5fbfff7fb7fa7f97f87f77f67f57f47f37f27f17f0fff4ec5cb7cb7bc7ac79c78c77c76c75c74c73c72c71c70c7fc6fc5fc4fc3fc2fc1fc0fc5cf5defff5cc5db5da5d95d85d75d65d55d45d35d25d15d05fd5ecfff5cd5bd5ad59d58d57d56d55d54d53d52d51d50d7cc6dc5dc4dc3dc2dc1dc0dc5df7defff7dc7db7da7d97d87d77d67d57d47d37d27d17d07fd5edfff7cd7bd7ad79d78d77d76d75d74d73d72d71d70d7dd6dd5dd4dd3dd2dd1dd0ddfff7ee7ed7ec7eb7ea7e97e87e77e67e57e47e37e27e17e07fffff7df7cf7bf7af79f78f77f76f75f74f73f72f71f70f7ef6ef5ef4ef3ef2ef1ef0ef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 16 16 54 P 2157 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex2048
namespace Friedland.Binary.Ex648
def P : Array Point := #[(54,133,198),(7,100,113),(102,374,289),(2,331,410),(66,347,183),(182,92,491),(209,14,151),(173,452,434),(19,188,5),(28,218,179),(109,405,386),(25,445,201),(132,298,154),(69,367,35),(118,221,132),(148,165,290),(1,371,363),(222,24,334),(49,470,318),(231,318,247),(159,386,325),(98,411,161),(242,415,496),(73,199,335),(90,246,70),(136,222,37),(45,153,479)]
def ops : ℕ := 0x3000001002006007005004009fff00a00e00c00d00b00f01001201301401501901601701d01c01b01ffff01e024021020025027fff02802b02d02a02e05703605205b05305405105805603105505efff05a05c05d05f060061064fff06306506606806706a06d06906f06c07106e072075032fff07007607707f07908108707a0a2fff07e0880a30a50f70aa0a70a40ab0a90ad0f30ac07803bfff0a60af0b00ae0b60b20b40b3fff0b50b70f80b90b80bb0fc0bc0bd0be0c70f61000c108902f0c0fff0bf0c50f40d00c60c80f5fff0cd0c91240fa0cf0f90fd1440fb0ff1010fe1020cb080030fff10310410510710810610910cfff11010a10b11110d11711419710f11211310e1190ca08c037118fff11d11a11b123120125122fff12112714511c12812914912624014719512a12c0d108a038fff0c215f14814c14d15219619efff0d215615119919819a19f19b2491a01a814e12e0d308b039fff11e1551a123b1a219d2382371a71e91a924afff1161aa2411ab23c1e61b912d11f0ce07b026fff03401802903f03304003a043fff04203d03502c02301a01100824d1e71b415913b0e2082048fff1621b016325f1a61b224425b167fff1b11af1b31a324b24223925d1b81ba1571320e509004715efff1ec15a1ad1f21ac1f91f816cfff1bb1721bd1b51bc1c21e82681fa1bf15b1330e60910441c10d61effff1c61fb1f120b20afff1c321d0d41be2021fd1f01eb25c20f1cc16013c0e90830491c5fff1cb24e27a1ce1dd277201fff1c71d026425e20424c24323a2672101df1681370ea08e04a170fff0ec16d17516b13d169171fff0e413517416e16515c15014a2651fe1de18d1410eb09304efff1361f51f41a422820c22621cfff13a2201cf20e2051fc1f31ea2452291e119013f0ee09404c179fff15317617e17d12b17b17a18cfff13017716f16415d15414b26621e1cd1811380e109604518b178189188187186fff18418318efff17c17316a16115814f1462762251c41851340e3092041fff22719227b28326027828027ffff27917f26926120324f24623d28122a1e21911400ef09504d207fff25825725625525425325228427c22126b262fff25024723e2592061b61661150c4073022fff27426a27227127026f26e26d28527efff26c26325a25124823f27521f1d31821310d708403e1cafff21921821720d215214213fff22b2231c82112081ff1f61ed2822161e018f13e0ed07c04bfff08509f09e09d09c09b09a099fff09808f08607d07406b06205928621a1e31931420f10a004ffff23523423323223123022f22efff22d22421b2122092001f71ee2872361e51941430f20a10500e00dffff0dd0dc0db0da0d90d80f00e7fff0d50cc0c30ba0b10a82732221d118012f0de08d03c1dcfff1da1d91d81d71d61d51d41e4fff1d21c91c01b71ae1a519c27d22c1db18a1390e8097046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 9 9 27 P 701 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex648
namespace Friedland.Binary.Ex729
def P : Array Point := #[(433,198,389),(456,216,21),(133,495,262),(249,208,471),(402,425,156),(496,245,184),(299,457,465),(112,259,72),(145,72,387),(49,317,410),(129,506,466),(273,504,362),(415,309,462),(76,159,51),(374,38,461),(436,351,170),(242,287,52),(182,223,162),(313,328,468),(105,495,283),(245,227,444),(267,134,32),(413,471,281),(469,8,48),(369,431,205),(364,423,402),(343,321,1),(314,253,424),(445,171,125),(374,167,361)]
def ops : ℕ := 0x1000002fff003004005008007fff00900600a00c00b01100dfff00e01301201701000f01401801601501a01c01b01d01901efff02702101f022023024029025028fff02c02a02d02602b02e02f03003103403305103205205403605503905605905705a05c053ffffff05805e06005d06106205b05f06306406906506606e06f06703cfff06a06807006b06d07206c073fff07407607707507907807a07c07d07b07f08008307e08108403f087fff08208a0a608d0a20a40a8fff0a50a70a30a90ab0ac0ad0ae0aa0af0b00b10b20b30b60880370b40b90b5fff0b80b70bc0ba0be0bd0bf0bb0c00c7fff0c30c10c60c40c80ca0c911a0cb0c2071020fff0850cf0d10d00db0f40cc0d8fff0900f30d30d50f50de0f60f80f70fc0fa0fe0f90fd0d40890380ff0fb100fff101103105102168106fff10410810710910a10c10b10e11010f1111151160dc08b03afff10d0c50d211211311811411d0dafff11711c11b1201231191211221441251471561240dd08c03bfff11e126129fff12b12c12e148fff14d15016b17415916d17d17a146fff19819517112a0d9091040fff14512f14a14b14914e15f1a7fff14c15114f15415315815215a15515b15715c15e12d0ec09b04a15dfff0d6161163160162164169165fff16716616e17b16a1971cb17616f1771ae17211f0df08e03d13d17f1a9fff17319e16c178237fff1271ac1aa1b919a1751ce23a1e62491f81b018c13b0ea0990480e1fff17c18317e1b31a319f1fbfff0e21a01b21b724029a1a11bc1b52521c41d018f13e0ed09c04bfff1a51a21ef1bb2011e71f02641a81841abfff1991961e81bd1e91ad19b1f21ba1791280d70860351fa1ed1ccfff1ea1f921e1f321c1c2fff21d21320a2041fd1f41eb28824c2251d41881320e6095044fff1371b11ff1fc21628a20f2a3fff1331a41c51bf1c71d11ee20020524d2021b418e13f0ee09d04cfff1302381c32432942931f1291fff19c24e1b625729d29b1f628929223c2061be1911400ef09e04dfff0cd17026023b25e1f721425bfff2081802030ce25324a24123925f25c20b1d51851340e3092041fff1c01c81e21cd1e01df1d61ddfff1d21cf1ca1c11b81af1a619d28b2442111d71861350e4093042fff18121f27225527024b26e26d190209fff20d20c25824f24523d29c2712241d31821310e008f03e217215fff22122023122322622efff2272222192102071fe1f51ec2a426522f1de18d13c0eb09a049fff2462672692682a62c02bf2befff24226f25425d2a52a029728e2c42662301e31921410f009f04e21bfff2bb2181c62b82b72b62b5233fff2c31c921a2a829f29628d2ba26a22a1d918a1390e80970461e1fff2d62d52322c12d22d12d0fff1db2c52bc2282aa2a129828f2d32732341e41931420f10a004ffff22c26127b256279278277276235fff27426b26225925024723e2a927c22b1da1891380e7096045fff28628528428328228128027ffff27d27526c26325a25124823f2d72872361e51941430f20a10502122b32b22b1fff2af2ae2ad2ac2d4fff2c22b920e2a729e29528c2b027a2291d81871360e5094043fff2ce2cd2cc2cb2ca2c92c82c72d8fff2c62bd2b42ab2a22992902cf27e22d1dc18b13a0e9098047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 9 9 30 P 790 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex729
namespace Friedland.Binary.Ex800
def P : Array Point := #[(35,583,868),(206,783,65),(66,121,508),(195,461,484),(167,389,808),(54,97,500),(8,915,856),(100,444,623),(196,786,3),(179,457,273),(185,822,235),(152,968,105),(231,326,32),(6,27,666),(139,10,962),(226,391,703),(56,993,433),(186,30,541),(57,783,449),(241,508,567),(60,354,237),(174,225,780),(118,976,297),(238,23,427),(215,939,570),(237,658,103),(48,645,1017),(186,881,304),(31,761,341),(230,739,997),(183,513,959)]
def ops : ℕ := 0xfff005002001003006004fff00a0070080090d500b00c26500d01100f01600e010012013014fff01701501a01901801b01c01e020fff01f01d02302102402202502802602b02902a02c02e02d034032036fff03303503703803903a03c03efff03b03d04004204304506404104704605004806506706607c049ffffff05106a06906806c06b06e06ffff07006d072076fff07307107507407907707807d07b07a08104afff07e0800840830860df07f085088fff08708908a08209008d09608c08e09109909809709a09c09d05a09b09f0a4fff0a709e0a00a20a10a6fff0a90aa0ab0ac08f0a50c80cb0ad0ae0af0b50c90b40cd0b004bfff0cc0b10ca0cf0d00ce0d40d20d3fff0dd0d70d80d60dc0d90de0e10da0e20e00e60e40e80e70be05c0e9fff0eb0ec0ea0fa1930fe0fc0fb0fd102101106100fff1110ff11210410910a10512c12d0ed09403012ffff12e1321301311a713a133192fff13413713813613913b13e14114013c14314619113d1080b204dfff14214714414514b25b14814a14d14e14cfff19415215e14f15415019016015f1611b815710e0b304f16310ffff114164195162172166196122fff11516519819716819b19a19c19919e1a01a516a1180b8054fff19d1a21a619f1a11a81a41af1ab124fff1aa1a91ac1ba1b01ad1a32581ae1b11b61bb16911b0b70531b2fff1b9fff04c1bc1b31751bd1befff1b504e16c1c21c31c520c1fe1f4fff1c923a1cc1741160c005dfff1580921c61c01cd1ce1c72591d60c116f1771c41d1fff1d01d81da1f625a25c1d71bf15b0e309302f1cbfff1f51561d91fb1dc1db1dd208fff1de1f71591ca1f81f92011ff1fa25d25e2001ec16d11c0c6062fff1e120220411020525f28c20326220dfff11320922620e20a26e20b26f21e26320f1e017c11a0b6052fff2131df1b41e22222722642662121ea21622a220227267fff22b2692bc26c2682191b71510ee08b027fff0f80f70f60f50f40f30f20f10f012510b11710d103fff0ef0e50db0d12c628021c1c115c0f909503123c22826d215fff23e28a28421d29e214fff22927128f2212be2762c82bf2a52a023d1e517d11d0b905521722d23ffff2a12a22c92da29f302fff21824022c2a32852df27b2cb2c13042a423b1e316e1260c205e1ed176fff1c82f31ee2b22dc2812ddfff17e3061e428d2822de2782ca2c02ee2b42411f11791290c50611d2fff2702792d52d42d32d22772d02b6fff3091d32f02862e12732cd2c32d727c2441e618011e0ba05628712a2eb15a2e92e82e72e6fff2e4fff11930328b2ef1552db2d12c72bd2e52b32451eb1731230bf05bfff24627d2902ad27a2ab2aa2a92a82b9fff2a722329128927f27526b2612f52af24b1e718311f0bb057fff17a18d17817f18a189188187186fff18117b17116715d15314913f1353072b72491ef18b1270c305f1d5fff23723623523421f2322312301f2248242fff22e22421a2102061fc2f12832331cf16b1070a303ffff28e2ff2ae2fd2f22fb2fa2f92f82b5fff3052932f72ed2e32d92cf2c53012b12471e91851210bd05930bfff31318231131030f30e30d30c18efff30a2fc2f62ec2e22d82ce2c43142ac24c1e81841200bc05829dfff29b29a2992982972962952942ba2b02a6fff29228827e27426a26030029c2381d417010c0a804431531e31dfff31b31a319318317316fff3123082fe2f42ea2e02d62cc2c231c2b824a1f018c1280c4060fff25625525425325225125024f24efff24d24323922f22521b2112071fd31f2bb2571f318f12b0c7063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 8 10 10 31 P 866 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex800
namespace Friedland.Binary.Ex900
def P : Array Point := #[(433,395,777),(456,431,42),(133,989,524),(249,415,941),(402,850,311),(496,489,367),(299,914,930),(112,517,143),(145,144,774),(49,634,819),(129,1011,932),(273,1007,723),(415,617,924),(76,318,102),(374,76,921),(436,701,339),(242,574,104),(182,445,324),(313,656,935),(105,990,566),(245,454,887),(267,267,64),(413,941,562),(469,15,96),(369,861,409),(364,845,804),(343,641,2),(314,506,848),(445,342,250),(374,334,721),(446,65,196),(470,582,228),(123,823,991),(73,823,557)]
def ops : ℕ := 0x2003001005fff00400600700900d00afff00800e00f00b01000c011012015fff01401301601e01701801c01b01a01d02201f023020019026027028025021fff02a02f02b02d02e029030fff03202c03103303703603803503403a03903b03c03d03e04604004203f041fff04806404706706606506b068069070fff06c07106a06d06e06f07207407507607b07907d073043ffffff07807707a07e07f080081082083fff084fff08508607c08908a08708b08c08d08e09008f09109304d092094fff09509809609709d09f09a099fff09b0a109e09c0a00a40aa0a30a20ac0c80c90a60cb0ca0ab04afff0cc0ae0cd0cf0d10ce0d00d20d40b1fff0d50d30d60d90d70dc0db0d80e10da0dd0e00e20df0e30a70440de0e40ea0e70e50eb0e60e8fff0e9fff0ef0ee0f00ed0f20f40f30f50f60f10f90f70f81010fa0fb0b004cfff0fc0ff0fd0fe10410810510610bfff10910e10711010f12d12f13012c12e1321311331341361150b204e112fff13713513913a13813b13c140fff13e13f10014314414113d14514614814214714914a14c1110ad04914e14b152fff15114d14f15315415515e15615715c15815bfff15915d15a16115f1601621661500ec088024fff0a816516416316719316b168169fff0a516e17216a17017417317519119217819019419616c10a0b505119719519bfff19819919a19d1a119e19ffff1a019c1a31a41a81a51a71a21a61aa1a91ab1ac1761130af04bfff1ad16d10c1af1b01ae1b11b61b3114fff1b216f1b41b91ba1bc1b71b81b51bd1c21bb1bf17d11b0b7053fff1be1c01c31c11c51c71c41c91c6fff1c81ca1ce1cf1cd1d12641d21cc1d71d42631f51d017711a0b6052fff1d31d91e11d81d61da1dc1f41f6fff1e31db1f71f81f91fc1fa1ff1fb2001fe2012091e217e1220be05a203fff20220420820a20520b26e26f206fff20c20d20e21220f2142132162152d026c2181e01791160b4050186227217fff21925822625a21a21cfff17c21d22822026d2db27526222925d2bd25b2301e417a1190b8054118fff21f21021e22222a23c25925cfff11c22422b2672c62312702da2bc3212d427723b1ea1871230bf05bfff22d27626626127826a2812c033423a26027afff2802822df2d12652c132023228c2331d517110d0a904526b27423efff27128328d2a029f29e236fff24128429028627c27226825e2792c72a22401e617f11e0ba056fff18222127e27b2d22d633633533efff18024528b2a92f92e533732b32233f2d52952231eb18b1270c305ffff23428e2962cb2ca32a34a349341fff2c228822e2de2cc34033832e32334c2e029222c1f018c1280c4060fff1021cb2ea2e42e828a2be2ef2eefff2941dd2fa1032e62dc2d32c82bf32c2f02aa2441ec1881240c005cfff24223725423d24624725024f24efff24823f23922f22521b2112071fd3242f22972511ed1891250c105dfff1de2a13082e93062c93043033021ef289fff27f2f42852e12d72cd2c332d3072a72431df17b1170b304f299298fff2a42a32a62ab2b42b32b2fff2a82a529b29128727d27326925f3482f82b62521ee18a1260c205efff2f52fc2fe2fd342369368367366fff2e73052dd2f134b34533b33132736d2fb2b52551f118d1290c506129dfff36329a23536035f35e35d35c2b8fff36c23829c34e34433a3303263622ff2ae24a1e81841200bc058253fff3813802b736a37d37c37b37afff24c36e3642ac35034633c33232837e3092b92561f218e12a0c6062fff2b02eb3122f331030f30e30d30c2bafff30a3002f62ec2e22d82ce2c434f3132af24b1e718311f0bb057fff31e31d31c31b31a319318317316fff31430b3012f72ed2e32d92cf2c538231f2bb2571f318f12b0c706329335a359358fff35635535435335237ffff36b36128f34d34333932f3253573112ad2491e518111d0b9055fff378377376375374373372371370383fff36f36535b35134733d3333293793152b124d1e91851210bd059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 9 10 10 34 P 969 ops=true := by
  rw [← of_fast]
  decide +kernel
end Friedland.Binary.Ex900

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness1728 : BoundedSquare 12 12 :=
  LiftTwo.bounded 12 12 Ex1728.P 1833 Ex1728.ops (by decide) (by decide) Ex1728.check

theorem witness1800 : BoundedSquare 8 15 :=
  LiftTwo.bounded 8 15 Ex1800.P 1899 Ex1800.ops (by decide) (by decide) Ex1800.check

theorem witness1000 : BoundedSquare 10 10 :=
  LiftTwo.bounded 10 10 Ex1000.P 1075 Ex1000.ops (by decide) (by decide) Ex1000.check

theorem witness2048 : BoundedSquare 8 16 :=
  LiftTwo.bounded 8 16 Ex2048.P 2157 Ex2048.ops (by decide) (by decide) Ex2048.check

theorem witness648 : BoundedSquare 8 9 :=
  LiftTwo.bounded 8 9 Ex648.P 701 Ex648.ops (by decide) (by decide) Ex648.check

theorem witness800 : BoundedSquare 8 10 :=
  LiftTwo.bounded 8 10 Ex800.P 866 Ex800.ops (by decide) (by decide) Ex800.check

theorem witness900 : BoundedSquare 9 10 :=
  LiftTwo.bounded 9 10 Ex900.P 969 Ex900.ops (by decide) (by decide) Ex900.check

theorem witness1296 : BoundedSquare 9 12 :=
  LiftTwo.bounded 9 12 Ex1296.P 1384 Ex1296.ops (by decide) (by decide) Ex1296.check

theorem witness1331 : BoundedSquare 11 11 :=
  LiftTwo.bounded 11 11 Ex1331.P 1418 Ex1331.ops (by decide) (by decide) Ex1331.check

theorem witness729 : BoundedSquare 9 9 :=
  LiftTwo.bounded 9 9 Ex729.P 790 Ex729.ops (by decide) (by decide) Ex729.check

theorem witness1089 : BoundedSquare 9 11 :=
  LiftTwo.bounded 9 11 Ex1089.P 1166 Ex1089.ops (by decide) (by decide) Ex1089.check

theorem witness2025 : BoundedSquare 9 15 :=
  LiftTwo.bounded 9 15 Ex2025.P 2141 Ex2025.ops (by decide) (by decide) Ex2025.check

theorem witness1584 : BoundedSquare 11 12 :=
  LiftTwo.bounded 11 12 Ex1584.P 1679 Ex1584.ops (by decide) (by decide) Ex1584.check


end ResearchVerification.Friedland.SquareH2.Smaller

open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness648
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness800
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1800
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2048
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness729
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness900
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1089
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1296
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness2025
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1000
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1331
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1584
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness1728

